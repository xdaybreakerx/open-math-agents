import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2

/-! Dyadic Kummer representatives for the registered Tate–Shafarevich group.

The geometric halving formula, the description of two-torsion by the roots of the two-division
polynomial, and the degree-one cochain lemmas are extracted from @carterleffen's merged proof
of weakBSD.R1.H2.R1.H1, commit 57f5526b6ae4efbed7691b5cae50b60a0ac022fc.
The explicit principal cycle and specialization of halving are from @Jerry1-cell's #123105,
commit c4475fe2e7bdf6c93232a84a498b855e03526f9b, which adapts that proof to this reduction.
Both sources are in lefttosolve2/open-math-agents under Apache 2.0.

We bound the geometric two-torsion by four, bound the next layer in terms of the first one
and the previous layer, and iterate halving of the principal term of a representative.
The resulting continuous cocycle takes values in geometric 2^e-torsion. -/

/-- The base change of an elliptic curve is elliptic. Mathlib states this for `W.map f`;
`W.baseChange A` is `W.map (algebraMap R A)` by definition. -/
local instance WeierstrassCurve.isElliptic_baseChange_of_isElliptic {R : Type*} {A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] (W : WeierstrassCurve R) [W.IsElliptic] :
    (W.baseChange A).IsElliptic :=
  inferInstanceAs (W.map (algebraMap R A)).IsElliptic

namespace BSDResearch
noncomputable section
open WeierstrassCurve NumberField
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

omit [NumberField K] in
private theorem coordinate_locallyConstant (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) := continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

omit [NumberField K] in
theorem geometricOrbit_locallyConstant (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦ Affine.Point.map (W' := E) σ.toAlgHom P) := by
  cases P with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(coordinate_locallyConstant x).eventually_eq σ,(coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

end
end BSDResearch

namespace BSDResearch.TwoDescent

open WeierstrassCurve IsDedekindDomain
open scoped Classical WithZero

noncomputable section

/- ### Halving -/

section Halving

variable {Ω : Type*} [Field Ω]

/-- The two-division polynomial `4X³ + b₂X² + 2b₄X + b₆` equals `4(X-e₁)(X-e₂)(X-e₃)`. -/
structure TwoDivRoots (W : Affine Ω) (e₁ e₂ e₃ : Ω) : Prop where
  b₂ : W.b₂ = -4 * (e₁ + e₂ + e₃)
  b₄ : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃)
  b₆ : W.b₆ = -4 * (e₁ * e₂ * e₃)

variable {W : Affine Ω} {e₁ e₂ e₃ : Ω}

theorem four_ne_zero_of_two (h2 : (2 : Ω) ≠ 0) : (4 : Ω) ≠ 0 := by
  have : (4 : Ω) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

theorem TwoDivRoots.equation_iff (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0) (x y : Ω) :
    W.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * ((x - e₁) * (x - e₂) * (x - e₃)) := by
  have hb2 := he.b₂
  have hb4 := he.b₄
  have hb6 := he.b₆
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hb2 hb4 hb6
  rw [Affine.equation_iff]
  constructor
  · intro h
    linear_combination 4 * h + x ^ 2 * hb2 + 2 * x * hb4 + hb6
  · intro h
    apply mul_left_cancel₀ (four_ne_zero_of_two h2)
    linear_combination h - x ^ 2 * hb2 - 2 * x * hb4 - hb6

theorem TwoDivRoots.Δ_eq (he : TwoDivRoots W e₁ e₂ e₃) :
    W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have h8 := W.b_relation
  rw [WeierstrassCurve.Δ, he.b₂, he.b₄, he.b₆] at *
  linear_combination (-4 * (e₁ + e₂ + e₃) ^ 2) * h8

/-- The `x`-coordinate of the half determined by the three square roots. -/
def halfX (x s₁ s₂ s₃ : Ω) : Ω := x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃

/-- The `y`-coordinate of the half determined by the three square roots. -/
def halfY (W : Affine Ω) (x s₁ s₂ s₃ : Ω) : Ω :=
  (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * halfX x s₁ s₂ s₃ + W.a₃) / 2

/-- **Explicit halving.** If `x - eᵢ = sᵢ²` and the signs are normalized by
`2y + a₁x + a₃ = 2s₁s₂s₃`, then `(halfX, halfY)` is a point whose double is `(x, y)`. -/
theorem exists_half [W.IsElliptic] (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) {x y : Ω} (h : W.Nonsingular x y)
    {s₁ s₂ s₃ : Ω} (hs₁ : s₁ ^ 2 = x - e₁) (hs₂ : s₂ ^ 2 = x - e₂) (hs₃ : s₃ ^ 2 = x - e₃)
    (hy : 2 * y + W.a₁ * x + W.a₃ = 2 * (s₁ * s₂ * s₃)) :
    ∃ hQ : W.Nonsingular (halfX x s₁ s₂ s₃) (halfY W x s₁ s₂ s₃),
      2 • Affine.Point.some _ _ hQ = Affine.Point.some x y h := by
  obtain rfl : e₁ = x - s₁ ^ 2 := by rw [hs₁]; ring
  obtain rfl : e₂ = x - s₂ ^ 2 := by rw [hs₂]; ring
  obtain rfl : e₃ = x - s₃ ^ 2 := by rw [hs₃]; ring
  have h4 := four_ne_zero_of_two h2
  obtain ⟨α, hα⟩ : ∃ α, W.a₁ = 2 * α := ⟨W.a₁ / 2, by field_simp⟩
  obtain ⟨β, hβ⟩ : ∃ β, W.a₃ = 2 * β := ⟨W.a₃ / 2, by field_simp⟩
  have hb2 := he.b₂
  have hb4 := he.b₄
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hb2 hb4
  rw [hα] at hb2
  rw [hα, hβ] at hb4
  have ha2 : W.a₂ = -(x - s₁ ^ 2 + (x - s₂ ^ 2) + (x - s₃ ^ 2)) - α ^ 2 :=
    mul_left_cancel₀ h4 (by linear_combination hb2)
  have ha4 : W.a₄ = (x - s₁ ^ 2) * (x - s₂ ^ 2) + (x - s₁ ^ 2) * (x - s₃ ^ 2) +
      (x - s₂ ^ 2) * (x - s₃ ^ 2) - 2 * α * β :=
    mul_left_cancel₀ h2 (by linear_combination hb4)
  have hyv : y = s₁ * s₂ * s₃ - α * x - β := by
    rw [hα, hβ] at hy
    exact mul_left_cancel₀ h2 (by linear_combination hy)
  set xQ := halfX x s₁ s₂ s₃ with hxQ
  have hYQ : halfY W x s₁ s₂ s₃ = (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - α * xQ - β := by
    rw [halfY, hα, hβ, ← hxQ]
    field_simp
    ring
  set yQ := halfY W x s₁ s₂ s₃ with hyQ
  have hsum : ∀ {a b : Ω}, a ^ 2 ≠ b ^ 2 → a + b ≠ 0 := by
    intro a b hab h0
    apply hab
    rw [eq_neg_of_add_eq_zero_left h0]
    ring
  have hP : (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (hsum fun hh ↦ h12 ?_) (hsum fun hh ↦ h13 ?_))
      (hsum fun hh ↦ h23 ?_) <;> rw [hh]
  have hEq : W.Equation xQ yQ := by
    rw [he.equation_iff h2, hYQ, hα, hβ, hxQ, halfX]
    ring
  have hQ : W.Nonsingular xQ yQ :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hEq
  have hD : yQ - W.negY xQ yQ = 2 * ((s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃)) := by
    rw [Affine.negY, hYQ, hα, hβ]
    ring
  have hne : yQ ≠ W.negY xQ yQ := fun hh ↦ by
    have h0 : yQ - W.negY xQ yQ = 0 := sub_eq_zero.mpr hh
    rw [hD] at h0
    exact mul_ne_zero h2 hP h0
  have hL : W.slope xQ xQ yQ yQ = s₁ + s₂ + s₃ - α := by
    rw [Affine.slope_of_Y_ne rfl hne, div_eq_iff (sub_ne_zero.mpr hne), hD, ha2, ha4, hYQ, hα,
      hxQ, halfX]
    ring
  refine ⟨hQ, ?_⟩
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne]
  simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hL]
  constructor
  · rw [ha2, hα, hxQ, halfX]
    ring
  · rw [ha2, hYQ, hyv, hα, hβ, hxQ, halfX]
    ring

/-- The points killed by two are the origin and the three points over the `eᵢ`. -/
theorem two_torsion_cases (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0) (P : W.Point)
    (hP : 2 • P = 0) :
    P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧ (x = e₁ ∨ x = e₂ ∨ x = e₃) ∧
      2 * y + W.a₁ * x + W.a₃ = 0 := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    have hneg : Affine.Point.some x y h = -Affine.Point.some x y h := by
      rw [two_nsmul] at hP
      exact eq_neg_of_add_eq_zero_left hP
    rw [Affine.Point.neg_some] at hneg
    have hy : y = W.negY x y := (Affine.Point.some.inj hneg).2
    have hz : 2 * y + W.a₁ * x + W.a₃ = 0 := by
      rw [Affine.negY] at hy
      linear_combination hy
    have heq := (he.equation_iff h2 x y).mp ((Affine.nonsingular_iff x y).mp h).1
    rw [hz] at heq
    have h0 : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by
      have heq' : 4 * ((x - e₁) * (x - e₂) * (x - e₃)) = 0 := by
        rw [← heq]
        ring
      exact (mul_eq_zero.mp heq').resolve_left (four_ne_zero_of_two h2)
    refine ⟨x, y, h, rfl, ?_, hz⟩
    rcases mul_eq_zero.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact Or.inl (sub_eq_zero.mp h0)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h0))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h0))

end Halving
end
end BSDResearch.TwoDescent

namespace BSDResearch
open WeierstrassCurve NumberField TwoDescent
open scoped Classical
noncomputable section

theorem exists_vieta {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (c₂ c₁ c₀ : Ω) :
    ∃ e₁ e₂ e₃ : Ω, c₂ = -(e₁ + e₂ + e₃) ∧ c₁ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ ∧
      c₀ = -(e₁ * e₂ * e₃) := by
  obtain ⟨e₁, h₁⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀)
    (by rw [Polynomial.degree_cubic one_ne_zero]; norm_num)
  obtain ⟨e₂, h₂⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 2 + Polynomial.C (c₂ + e₁) * Polynomial.X +
      Polynomial.C (c₁ + e₁ * c₂ + e₁ ^ 2))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at h₁ h₂
  refine ⟨e₁, e₂, -c₂ - e₁ - e₂, by ring, ?_, ?_⟩
  · linear_combination h₂
  · linear_combination h₁ - e₁ * h₂

theorem two_torsion_eq_of_x {A : Type*} [Field A] {W : Affine A} {x y y' : A} (h2 : (2 : A) ≠ 0)
    {h : W.Nonsingular x y} {h' : W.Nonsingular x y'} (hy : 2 * y + W.a₁ * x + W.a₃ = 0)
    (hy' : 2 * y' + W.a₁ * x + W.a₃ = 0) :
    Affine.Point.some x y h = Affine.Point.some x y' h' := by
  have hyy : y = y' := mul_left_cancel₀ h2 (by linear_combination hy - hy')
  subst hyy
  rfl

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

section Roots

variable {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B]

omit [NumberField K] in
theorem bc_b₂ : (E⁄A).b₂ = algebraMap K A E.b₂ := E.map_b₂ _

omit [NumberField K] in
theorem bc_b₄ : (E⁄A).b₄ = algebraMap K A E.b₄ := E.map_b₄ _

omit [NumberField K] in
theorem bc_b₆ : (E⁄A).b₆ = algebraMap K A E.b₆ := E.map_b₆ _

omit [NumberField K] in
theorem bc_Δ : (E⁄A).Δ = algebraMap K A E.Δ := E.map_Δ _

theorem two_ne_zero_of_algebra (K : Type*) [Field K] [NumberField K] {A : Type*} [Field A]
    [Algebra K A] : (2 : A) ≠ 0 := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  exact two_ne_zero

omit [NumberField K] in
theorem exists_twoDivRoots [IsAlgClosed A] (h2 : (2 : A) ≠ 0) :
    ∃ e₁ e₂ e₃ : A, TwoDivRoots (E⁄A) e₁ e₂ e₃ := by
  obtain ⟨e₁, e₂, e₃, h₂, h₁, h₀⟩ := exists_vieta ((E⁄A).b₂ / 4) ((E⁄A).b₄ / 2) ((E⁄A).b₆ / 4)
  have h4 := four_ne_zero_of_two h2
  rw [div_eq_iff h4] at h₂ h₀
  rw [div_eq_iff h2] at h₁
  exact ⟨e₁, e₂, e₃, by linear_combination h₂, by linear_combination h₁, by linear_combination h₀⟩

end Roots

/-- On a curve over an algebraically closed field of characteristic different from two whose
two-division polynomial has the three distinct roots `e₁ e₂ e₃`, every point is a double: take
square roots of the three `x - eᵢ`, fix the sign of one of them, and apply `exists_half`. -/
theorem exists_two_nsmul_eq {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {W : Affine Ω} [W.IsElliptic]
    {e₁ e₂ e₃ : Ω} (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0) (h12 : e₁ ≠ e₂)
    (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (P : W.Point) : ∃ Q : W.Point, 2 • Q = P := by
  cases P with
  | zero => exact ⟨0, smul_zero 2⟩
  | some x y h =>
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₁) two_pos
    obtain ⟨s₂, hs₂⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₂) two_pos
    obtain ⟨s₃, hs₃⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₃) two_pos
    have heq := (he.equation_iff h2 x y).mp ((Affine.nonsingular_iff x y).mp h).1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = (2 * (s₁ * s₂ * s₃)) ^ 2 := by
      rw [heq, ← hs₁, ← hs₂, ← hs₃]
      ring
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hy | hy
    · obtain ⟨hQ, hQ2⟩ := exists_half he h2 h12 h13 h23 h hs₁ hs₂ hs₃ hy
      exact ⟨_, hQ2⟩
    · have hs₁' : (-s₁) ^ 2 = x - e₁ := by rw [neg_sq, hs₁]
      obtain ⟨hQ, hQ2⟩ := exists_half he h2 h12 h13 h23 h hs₁' hs₂ hs₃ (by rw [hy]; ring)
      exact ⟨_, hQ2⟩

end
end BSDResearch

section

open CategoryTheory Limits

namespace BSDResearch.ShaBridge

universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

open TopRep ContRepresentation ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

/-- The inhomogeneous cocycle `σ ↦ F(1)(σ)` attached to a degree-one cycle. -/
noncomputable def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

theorem continuous_inhom (z : cocycles X 1) : Continuous (inhom X z) :=
  (((homogeneousCochains X).iCycles 1 z).1 1).continuous

theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact (sub_eq_zero.mp h2.symm)

/-- `inhom z` is a crossed homomorphism. -/
theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel

theorem inhom_sub (z z' : cocycles X 1) (σ : G) :
    inhom X (z - z') σ = inhom X z σ - inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z - z')).1 1 σ = _
  rw [map_sub]
  rfl

theorem inhom_zero (σ : G) : inhom X (0 : cocycles X 1) σ = 0 := by
  show ((homogeneousCochains X).iCycles 1 0).1 1 σ = _
  rw [map_zero]
  rfl

theorem inhom_nsmul (n : ℕ) (z : cocycles X 1) (σ : G) :
    inhom X (n • z) σ = n • inhom X z σ := by
  show ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ = _
  rw [map_nsmul]
  rfl

/-- A cycle whose class vanishes has a principal inhomogeneous cocycle. -/
theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

end Rep
end BSDResearch.ShaBridge
end

namespace BSDResearch.ShaBridge
open WeierstrassCurve CategoryTheory ContinuousCohomology
universe u
noncomputable section

variable {K : Type u} [Field K] (E : Affine K)

/-- Degree-one cycles of the registry Galois representation, with universes pinned to those of
`WeierstrassCurve.Affine.tateShafarevich`. -/
abbrev Z1 : Type u := ContinuousCohomology.cocycles.{0, u, u} (Affine.galoisRepresentation E) 1

/-- The projection from cycles to `H¹`. -/
abbrev cls (z : Z1 E) : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E) :=
  ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1 z

/-- The explicit cocycle of a cycle. -/
abbrev coc (z : Z1 E) : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)) :=
  inhom.{0, u, u} (Affine.galoisRepresentation E) z

theorem cls_sub (z z' : Z1 E) : cls E (z - z') = cls E z - cls E z' :=
  map_sub (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) z z'

theorem cls_zero : cls E 0 = 0 :=
  map_zero (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1))

theorem cls_nsmul (n : ℕ) (z : Z1 E) : cls E (n • z) = n • cls E z :=
  map_nsmul (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) n z

theorem π_surjective (x : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E)) :
    ∃ z : Z1 E, cls E z = x :=
  π_one_surjective.{0, u, u} (Affine.galoisRepresentation E) x

end
end BSDResearch.ShaBridge

namespace BSDFiniteCocycleCode

open WeierstrassCurve BSDResearch BSDResearch.ShaBridge BSDResearch.TwoDescent
open CategoryTheory ContinuousCohomology TopRep ContRepresentation
open scoped Classical

variable (E : Affine ℚ)

theorem principal_cycle (Q : E.galoisRepresentation) :
    ∃ t : Z1 E, cls E t = 0 ∧ ∀ g, coc E t g = E.galoisRepresentation.ρ g Q - Q := by
  let X := E.galoisRepresentation
  have hloc : IsLocallyConstant (fun g : Field.absoluteGaloisGroup ℚ ↦ X.ρ g Q) :=
    geometricOrbit_locallyConstant (E := E) Q
  let f : C(Field.absoluteGaloisGroup ℚ, X) :=
    ⟨fun g ↦ X.ρ g Q, hloc.continuous⟩
  have hf : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    change X.ρ g (X.ρ (g⁻¹ * x) Q) = X.ρ x Q
    have hm : X.ρ g (X.ρ (g⁻¹ * x) Q) = X.ρ (g * (g⁻¹ * x)) Q := by
      rw [map_mul X.ρ g (g⁻¹ * x)]
      rfl
    simpa using hm
  let b : (homogeneousCochains X).X 0 := ⟨f, hf⟩
  refine ⟨(homogeneousCochains X).toCycles 0 1 b, homologyπ_toCycles _ 0 b, fun g ↦ ?_⟩
  change ((homogeneousCochains X).iCycles 1 ((homogeneousCochains X).toCycles 0 1 b)).1 1 g = _
  rw [iCycles_toCycles (homogeneousCochains X) 0 b]
  refine (d₀_apply X b 1 g).trans ?_
  change X.ρ g Q - X.ρ 1 Q = X.ρ g Q - Q
  simp

variable [E.IsElliptic]

theorem half (P : E.galoisRepresentation) : ∃ Q : E.galoisRepresentation, 2 • Q = P := by
  have h2 := two_ne_zero_of_algebra ℚ (A := AlgebraicClosure ℚ)
  obtain ⟨e₁, e₂, e₃, he⟩ := exists_twoDivRoots E (A := AlgebraicClosure ℚ) h2
  have hΔ : (E⁄(AlgebraicClosure ℚ)).Δ ≠ 0 := by
    rw [bc_Δ]
    exact (map_ne_zero _).mpr E.isUnit_Δ.ne_zero
  apply exists_two_nsmul_eq he h2 _ _ _ P
  all_goals rintro rfl; apply hΔ; rw [he.Δ_eq]; ring

end BSDFiniteCocycleCode

namespace TorsionGrowth
variable {A : Type*} [AddCommGroup A]

def layer (A : Type*) [AddCommGroup A] (p n : ℕ) : AddSubgroup A where
  carrier := {x | (p^n : ℕ) • x = 0}
  zero_mem' := smul_zero _
  add_mem' hx hy := by simpa [smul_add, hx, hy] using congrArg₂ (· + ·) hx hy
  neg_mem' hx := by simpa only [Set.mem_ofPred_eq, smul_neg, neg_eq_zero] using hx

def topMap (p n : ℕ) : layer A p (n+1) →+ A where
  toFun x := (p^n : ℕ) • (x : A)
  map_zero' := smul_zero _
  map_add' _ _ := smul_add _ _ _

def seeds (A : Type*) [AddCommGroup A] (p n : ℕ) : AddSubgroup A :=
  (topMap (A:=A) p n).range

theorem kernel_equiv (p n : ℕ) : Nonempty ((topMap (A:=A) p n).ker ≃ layer A p n) := by
  refine ⟨{ toFun := fun x => ⟨x.val.val, x.property⟩
            invFun := fun x => ⟨⟨x.val, ?_⟩, x.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }⟩
  change (p^(n+1) : ℕ) • x.val = 0
  rw [pow_succ', mul_smul, show (p^n : ℕ) • x.val = 0 from x.property, smul_zero]

theorem card_step (p n : ℕ) :
    Nat.card (layer A p (n+1)) = Nat.card (seeds A p n) * Nat.card (layer A p n) := by
  let f := topMap (A:=A) p n
  calc
    _ = Nat.card ((layer A p (n+1)) ⧸ f.ker) * Nat.card f.ker :=
      f.ker.card_eq_card_quotient_mul_card_addSubgroup
    _ = _ := congrArg₂ (· * ·)
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv)
      (Nat.card_congr (kernel_equiv p n).some)

theorem seeds_le_first (p n : ℕ) : seeds A p n ≤ layer A p 1 := by
  rintro y ⟨x, rfl⟩
  change (p^1 : ℕ) • ((p^n : ℕ) • (x : A)) = 0
  rw [pow_one, smul_smul, ← pow_succ']
  exact x.property

theorem seeds_decreasing (p n : ℕ) : seeds A p (n+1) ≤ seeds A p n := by
  rintro y ⟨x, rfl⟩
  have hx := x.property
  change (p^(n+1+1) : ℕ) • (x : A) = 0 at hx
  refine ⟨⟨p • (x : A), ?_⟩, ?_⟩
  · change (p^(n+1) : ℕ) • (p • (x : A)) = 0
    rwa [smul_smul, ← pow_succ]
  · change (p^n : ℕ) • (p • (x : A)) = (p^(n+1) : ℕ) • (x : A)
    rw [smul_smul, pow_succ]

theorem finite_seeds (p n : ℕ) [Finite (layer A p 1)] : Finite (seeds A p n) :=
  Finite.of_injective (AddSubgroup.inclusion (seeds_le_first p n))
    (AddSubgroup.inclusion_injective _)

theorem finite_layer (p n : ℕ) [Finite (layer A p 1)] : Finite (layer A p n) := by
  induction n with
  | zero =>
    have h : Subsingleton (layer A p 0) := ⟨fun x y => Subtype.ext (by
      have h₁ : (p^0 : ℕ) • (x:A) = 0 := x.property
      have h₂ : (p^0 : ℕ) • (y:A) = 0 := y.property
      simpa only [pow_zero, one_smul] using h₁.trans h₂.symm)⟩
    exact Finite.of_subsingleton
  | succ n ih =>
    let := ih
    let := finite_seeds (A:=A) p n
    apply Nat.finite_of_card_ne_zero
    rw [card_step]
    exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'


end TorsionGrowth

namespace TorsionGrowth
open WeierstrassCurve BSDResearch BSDResearch.ShaBridge BSDResearch.TwoDescent
open CategoryTheory ContinuousCohomology TopRep ContRepresentation
open scoped Classical

variable (E : Affine ℚ) [E.IsElliptic]

private theorem geometric_first :
    Finite (layer E.galoisRepresentation 2 1) ∧ Nat.card (layer E.galoisRepresentation 2 1) ≤ 4 := by
  let W : Affine (AlgebraicClosure ℚ) := E⁄(AlgebraicClosure ℚ)
  have h2 := two_ne_zero_of_algebra ℚ (A := AlgebraicClosure ℚ)
  obtain ⟨a,b,c,he⟩ := exists_twoDivRoots E (A := AlgebraicClosure ℚ) h2
  let T := {P : W.Point | (2 : ℕ) • P = 0}
  let S (e : AlgebraicClosure ℚ) := {P : W.Point | ∃ y h, P = Affine.Point.some e y h ∧
      2 * y + W.a₁ * e + W.a₃ = 0}
  have single (e) : (S e).Subsingleton := by
    rintro _ ⟨y, h, rfl, hy⟩ _ ⟨y', h', rfl, hy'⟩
    exact two_torsion_eq_of_x h2 hy hy'
  have sub : T ⊆ {0} ∪ ((S a ∪ S b) ∪ S c) := by
    intro P hP
    rcases two_torsion_cases he h2 P hP with rfl | ⟨x,y,h,rfl,hx | hx | hx,hy⟩
    · exact Or.inl rfl
    · subst hx; exact Or.inr (Or.inl (Or.inl ⟨y,h,rfl,hy⟩))
    · subst hx; exact Or.inr (Or.inl (Or.inr ⟨y,h,rfl,hy⟩))
    · subst hx; exact Or.inr (Or.inr ⟨y,h,rfl,hy⟩)
  have fin := (Set.finite_singleton (0 : W.Point)).union
    (((single a).finite.union (single b).finite).union (single c).finite)
  have hc (e) : (S e).ncard ≤ 1 := (Set.ncard_le_one (single e).finite).mpr (single e)
  have H : T.ncard ≤ 4 := by
    have h := (Set.ncard_le_ncard sub fin).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_singleton] at h
    have h₁ := Set.ncard_union_le (S a ∪ S b) (S c)
    have h₂ := Set.ncard_union_le (S a) (S b)
    have h₃ := hc a
    have h₄ := hc b
    have h₅ := hc c
    omega
  change Finite {P : W.Point // (2^1 : ℕ) • P = 0} ∧ Nat.card {P : W.Point // (2^1 : ℕ) • P = 0} ≤ 4
  rw [pow_one]
  exact ⟨(fin.subset sub).to_subtype, (Nat.card_coe_set_eq T).trans_le H⟩

private theorem geometric_layer (e : ℕ) :
    Finite (layer E.galoisRepresentation 2 e) ∧
    Nat.card (layer E.galoisRepresentation 2 e) ≤ 2^(2*e) := by
  let := (geometric_first E).1
  refine ⟨finite_layer 2 e,?_⟩
  induction e with
  | zero =>
    have hsub : Subsingleton (layer E.galoisRepresentation 2 0) := ⟨fun x y => Subtype.ext (by
      have h₁ : (2^0 : ℕ) • x.val = 0 := x.property
      have h₂ : (2^0 : ℕ) • y.val = 0 := y.property
      simpa using h₁.trans h₂.symm)⟩
    simpa only [Nat.mul_zero,pow_zero] using (Nat.card_eq_one_iff_unique.mpr ⟨hsub,inferInstance⟩).le
  | succ e ih =>
    have bound := Nat.card_le_card_of_injective
      (AddSubgroup.inclusion (seeds_le_first (A:=E.galoisRepresentation) 2 e))
      (AddSubgroup.inclusion_injective _)
    rw [card_step,Nat.mul_succ,pow_add]
    simpa [Nat.mul_comm] using Nat.mul_le_mul (bound.trans (geometric_first E).2) ih

private theorem divide_pow (e : ℕ) (P : E.galoisRepresentation) :
    ∃ Q : E.galoisRepresentation, (2^e : ℕ) • Q = P := by
  induction e generalizing P with
  | zero => exact ⟨P, by simp⟩
  | succ e ih =>
    obtain ⟨T,hT⟩ := BSDFiniteCocycleCode.half E P
    obtain ⟨Q,hQ⟩ := ih T
    exact ⟨Q,by rw [pow_succ',mul_smul,hQ,hT]⟩

/-- The exact Kummer-normalization hypothesis in PR #129518, in all dyadic degrees. -/
theorem dyadic_kummer_image : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2.H2 := by
  intro E _ e x hx
  obtain ⟨z,hz⟩ := π_surjective E x.val
  have hx' : (2^e : ℕ) • x.val = 0 := congrArg Subtype.val hx
  have hh : cls E ((2^e : ℕ) • z) = 0 := by rw [cls_nsmul,hz,hx']
  obtain ⟨P,hP⟩ := inhom_of_π_eq_zero _ hh
  obtain ⟨Q,hQ⟩ := divide_pow E e P
  obtain ⟨t,ht,hval⟩ := BSDFiniteCocycleCode.principal_cycle E Q
  let w := z - t
  have norm (g) : (2^e : ℕ) • inhom E.galoisRepresentation w g = 0 := by
    have hp : (2^e : ℕ) • inhom E.galoisRepresentation z g = E.galoisRepresentation.ρ g P - P :=
      (inhom_nsmul (2^e) z g).symm.trans (hP g)
    have ht' : inhom E.galoisRepresentation t g = E.galoisRepresentation.ρ g Q - Q := hval g
    change (2^e : ℕ) • inhom _ (z-t) g = 0
    rw [inhom_sub,nsmul_sub,hp,ht',nsmul_sub,← map_nsmul,hQ,sub_self]
  refine ⟨w,by change cls E (z-t) = _; rw [cls_sub,hz,ht,sub_zero],?_⟩
  let f := inhom E.galoisRepresentation w
  change (Set.range f).Finite ∧ Nat.card (Set.range f) ≤ 2^(2*e)
  let target := layer E.galoisRepresentation 2 e
  let := (geometric_layer E e).1
  let i (y : Set.range f) : target := ⟨y.val, by obtain ⟨g,hg⟩ := y.property; rw [← hg]; exact norm g⟩
  have inj : Function.Injective i := fun a b h => Subtype.ext (congrArg (fun y : target => y.val) h)
  let := Finite.of_injective i inj
  exact ⟨Set.toFinite _,(Nat.card_le_card_of_injective i inj).trans (geometric_layer E e).2⟩

end TorsionGrowth


theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2.H2 := TorsionGrowth.dyadic_kummer_image
