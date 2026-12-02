import Mathlib

open MeasureTheory
open scoped NNReal

namespace OMA.S_arxiv_2412_20094

abbrev Coordinates (I : Type*) := I → ℝ

/-- The weak coordinate derivatives of an H¹ scalar field on an open set.
The test functions have compact support inside the open set, whereas the
fields themselves have no imposed boundary trace. -/
def HasH1Gradient {I : Type*} [Fintype I] [DecidableEq I]
    (U : Set (Coordinates I)) (f : Coordinates I → ℝ)
    (g : Coordinates I → Coordinates I) : Prop :=
  MemLp f 2 (volume.restrict U) ∧
  MemLp g 2 (volume.restrict U) ∧
  ∀ i (φ : Coordinates I → ℝ), ContDiff ℝ 1 φ →
    HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * (fderiv ℝ φ x) (Pi.single i 1)) =
        -(∫ x in U, g x i * φ x)

abbrev Horizontal (m : ℕ) := Coordinates (Fin m)
abbrev Vertical (d : ℕ) := Coordinates (Fin d)
abbrev Thin (m d : ℕ) := Coordinates (Fin m ⊕ Fin d)

/-- Equation (5.3) in horizontal and vertical coordinates. -/
def thinDomain (m d : ℕ) (U : Set (Horizontal m))
    (slices : Horizontal m → Set (Vertical d)) (δ : ℝ) : Set (Thin m d) :=
  {p | (p ∘ Sum.inl) ∈ U ∧ ∃ y ∈ slices (p ∘ Sum.inl), p ∘ Sum.inr = δ • y}

/-- The density of the limiting measure is the volume of the unscaled slice. -/
noncomputable def limitMeasure (m d : ℕ) (U : Set (Horizontal m))
    (slices : Horizontal m → Set (Vertical d)) : Measure (Horizontal m) :=
  (volume.restrict U).withDensity (fun x => volume (slices x))

noncomputable def thinMeasure (m d : ℕ) (U : Set (Horizontal m))
    (slices : Horizontal m → Set (Vertical d)) (δ : ℝ) : Measure (Thin m d) :=
  ENNReal.ofReal ((δ ^ d)⁻¹) • volume.restrict (thinDomain m d U slices δ)

/-- The connecting map (5.6) extends the horizontal fields constantly
through each slice and adds zero transverse rotation. -/
def extendData {m d : ℕ} (f : Horizontal m → Horizontal m × ℝ) :
    Thin m d → Thin m d × ℝ :=
  fun p => (Sum.elim (f (p ∘ Sum.inl)).1 0, (f (p ∘ Sum.inl)).2)

/-- A rotation, a displacement, and their weak derivatives. -/
structure PlateField (I : Type*) where
  rotation : Coordinates I → Coordinates I
  displacement : Coordinates I → ℝ
  rotationDeriv : Coordinates I → I → I → ℝ
  displacementGrad : Coordinates I → Coordinates I

def IsH1Field {I : Type*} [Fintype I] [DecidableEq I]
    (U : Set (Coordinates I)) (u : PlateField I) : Prop :=
  HasH1Gradient U u.displacement u.displacementGrad ∧
  ∀ i, HasH1Gradient U (fun x => u.rotation x i) (fun x => u.rotationDeriv x i)

def dot {I : Type*} [Fintype I] (a b : Coordinates I) : ℝ :=
  ∑ i, a i * b i

noncomputable def symmetricPart {I : Type*} (D : I → I → ℝ) (i j : I) : ℝ :=
  (D i j + D j i) / 2

/-- The free-boundary bilinear form with independently specified shear and
divergence coefficients so that it can also express the limiting form. -/
noncomputable def plateForm {I : Type*} [Fintype I]
    (μ : Measure (Coordinates I)) (sym div shear mass : ℝ)
    (u v : PlateField I) : ℝ :=
  ∫ x, sym * (∑ i, ∑ j, symmetricPart (u.rotationDeriv x) i j *
      symmetricPart (v.rotationDeriv x) i j) +
    div * (∑ i, u.rotationDeriv x i i) * (∑ i, v.rotationDeriv x i i) +
    shear * dot (u.displacementGrad x - u.rotation x) (v.displacementGrad x - v.rotation x) +
    mass * dot (u.rotation x) (v.rotation x) + u.displacement x * v.displacement x ∂μ

/-- The weak resolvent equation with the mass-weighted forcing term. -/
def SolvesPlate {I : Type*} [Fintype I] [DecidableEq I]
    (U : Set (Coordinates I)) (μ : Measure (Coordinates I))
    (sym div shear mass : ℝ) (admissible : PlateField I → Prop)
    (f : Coordinates I → Coordinates I × ℝ) (u : PlateField I) : Prop :=
  IsH1Field U u ∧ admissible u ∧
  ∀ v, IsH1Field U v → admissible v →
    plateForm μ sym div shear mass u v =
      ∫ x, mass * dot (f x).1 (v.rotation x) + (f x).2 * v.displacement x ∂μ

/-- The unweighted component norm of the forcing or solution pair,
with the geometric weight included in the measure. -/
noncomputable def pairL2Norm {I : Type*} [Fintype I]
    (μ : Measure (Coordinates I)) (f : Coordinates I → Coordinates I × ℝ) : ℝ :=
  Real.sqrt (∫ x, dot (f x).1 (f x).1 + (f x).2 ^ 2 ∂μ)

/-- A smooth boundary is locally straightened to one side of a coordinate
hyperplane by a smooth change of coordinates. -/
def SmoothBoundary {m : ℕ} (U : Set (Horizontal (m + 1))) : Prop :=
  ∀ x ∈ frontier U, ∃ (V W : Set (Horizontal (m + 1)))
    (chart inverse : Horizontal (m + 1) → Horizontal (m + 1)),
    IsOpen V ∧ IsOpen W ∧ x ∈ V ∧
    Set.BijOn chart V W ∧ Set.InvOn inverse chart V W ∧
    ContDiffOn ℝ ⊤ chart V ∧ ContDiffOn ℝ ⊤ inverse W ∧
    chart '' (U ∩ V) = W ∩ {y | 0 < y 0}

/-- A global bi-Lipschitz map as in (5.2), fixing horizontal coordinates. -/
def HasSliceCharts (m d : ℕ) (U : Set (Horizontal m))
    (slices : Horizontal m → Set (Vertical d)) : Prop :=
  let unitBall := {y : Vertical d | (∑ i, y i ^ 2) < 1}
  ∃ (L : Horizontal m × Vertical d → Vertical d) (a b : NNReal),
    let domain := U ×ˢ unitBall
    let map := fun p : Horizontal m × Vertical d => (p.1, L p)
    Set.BijOn map domain {p | p.1 ∈ U ∧ p.2 ∈ slices p.1} ∧
    LipschitzOnWith a map domain ∧
    ∀ p ∈ domain, ∀ q ∈ domain, nndist p q ≤ b * nndist (map p) (map q)

/-- The transverse rotation space in Theorem 5.1 has zero slice average. -/
def HasZeroTransverseMean {m d : ℕ} (U : Set (Horizontal m))
    (slices : Horizontal m → Set (Vertical d)) (δ : ℝ)
    (u : PlateField (Fin m ⊕ Fin d)) : Prop :=
  ∀ᵐ x ∂(volume.restrict U), ∀ j : Fin d,
    (∫ y in (fun v : Vertical d => δ • v) '' slices x,
      u.rotation (Sum.elim x y) (Sum.inr j)) = 0

/-- Buoso and Ferraresso's conjecture following (6.2), using the
variational forms for the full and limiting systems in Section 6.
Source: https://arxiv.org/abs/2412.20094 -/
theorem main :
    ∀ (m d : ℕ) (U : Set (Horizontal (m + 1)))
      (slices : Horizontal (m + 1) → Set (Vertical d))
      (E k t σ : ℝ),
      0 < d → IsOpen U → U.Nonempty → Bornology.IsBounded U → SmoothBoundary U →
      HasSliceCharts (m + 1) d U slices →
      0 < E → 0 < k → 0 < t → -(1 / ((m : ℝ) + d)) < σ → σ < 1 →
      let μ₀ := limitMeasure (m + 1) d U slices
      let stiffness := E / (12 * (1 - σ ^ 2))
      let shear := E * k / (2 * (1 - σ) * t ^ 2)
      let mass := t ^ 2 / 12
      ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
        ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
          ∀ f : Horizontal (m + 1) → Horizontal (m + 1) × ℝ,
            MemLp f 2 μ₀ →
            let μδ := thinMeasure (m + 1) d U slices δ
            ∃ (u₀ : PlateField (Fin (m + 1))) (uδ : PlateField (Fin (m + 1) ⊕ Fin d)),
              SolvesPlate U μ₀ (stiffness * (1 - σ))
                (stiffness * ((1 - σ) * σ / ((1 - σ) + d * σ))) shear mass
                (fun _ => True) f u₀ ∧
              SolvesPlate (thinDomain (m + 1) d U slices δ) μδ (stiffness * (1 - σ))
                (stiffness * σ) shear mass (HasZeroTransverseMean U slices δ)
                (extendData f) uδ ∧
              pairL2Norm μδ
                  (fun x => (uδ.rotation x, uδ.displacement x) -
                    extendData (fun y => (u₀.rotation y, u₀.displacement y)) x) ≤
                C * Real.sqrt δ * pairL2Norm μ₀ f := by
  sorry

end OMA.S_arxiv_2412_20094
