import BSDGoodReductionPoints
import BSDResidueFieldNorm
import BSDUnramifiedPadic

/-! Lift the quadratic norm of a reduced elliptic curve to local points. -/

namespace BSDUnramifiedPointNorm

open WeierstrassCurve Affine BSDQuadraticNorm BSDUnramifiedPadic BSDGoodReductionPoints
open scoped Padic Classical

variable {p : ℕ} [Fact p.Prime]

local notation "I" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "res" => (PadicInt.toZMod : I →+* ZMod p)

variable (u : ℤ_[p]) [Fact (∀ x : ZMod p, x^2 ≠ PadicInt.toZMod u)]

noncomputable def extensionNorm (W : Affine K) : (W⁄(Extension u)).Point →+ W.Point :=
  pointNorm W (conjugation (algebraMap I K u)) (conjugation_sq _)
    (conjugation_generates _ two_ne_zero)

noncomputable def residueNorm (W : Affine (ZMod p)) (h₂ : (2 : ZMod p) ≠ 0) : (W⁄(Residue u)).Point →+ W.Point :=
  pointNorm W (conjugation (res u)) (conjugation_sq _) (conjugation_generates _ h₂)

private theorem residue_two_ne_zero (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
  exact hp (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left (Fact.out : p.Prime).ne_one)

private theorem residueNorm_surjective (W : Affine (ZMod p)) [W.IsElliptic]
    (hsize : 64 ≤ p) (h₂ : (2 : ZMod p) ≠ 0) : Function.Surjective (residueNorm u W h₂) := by
  let : Fintype (Residue u) := Fintype.ofFinite _
  apply BSDResidueFieldNorm.pointNorm_surjective_of_quadratic W (conjugation (res u))
    (conjugation_sq _) (conjugation_ne_one _ h₂) (conjugation_generates _ h₂)
    (QuadraticAlgebra.finrank_eq_two _ _) _ h₂
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using hsize

private theorem norm_lifts_mod_reduction (W : Affine I) [(W.map res).IsElliptic]
    (hsize : 64 ≤ p) (P : (W.map res).Point) :
    ∃ Q : ((W.map (algebraMap I K))⁄(Extension u)).Point,
      reducePoint W (extensionNorm u (W.map (algebraMap I K)) Q) = P := by
  let V := W.map (algebraMap I K)
  let Vbar := W.map res
  let U := W.map (algebraMap I (Integers u))
  let j := embedding u
  let g := reduction u
  let σ := conjugation (algebraMap I K u)
  let τ := conjugation (res u)
  let δ := conjugation u
  have h₂ := residue_two_ne_zero (by omega : p ≠ 2)
  have hj : U.map j = V⁄(Extension u) := by ext <;> rfl
  have hg : U.map g = Vbar⁄(Residue u) := by
    apply WeierstrassCurve.ext <;> exact reduction_base u _
  have hδ : U.map δ.toRingHom = U := by
    apply WeierstrassCurve.ext <;> exact δ.commutes _
  have hbar := residueNorm_surjective u Vbar hsize h₂
  cases P with
  | zero => exact ⟨0, by rw [map_zero]; rfl⟩
  | some x y hP =>
    let P : Vbar.Point := .some x y hP
    obtain ⟨Z, hZ⟩ := hbar P
    have hsumBar : Point.map (W' := Vbar) (Algebra.ofId (ZMod p) (Residue u)) P =
        Z + Point.map (W' := Vbar) τ.toAlgHom Z := by
      rw [← hZ]
      exact baseChange_pointNorm Vbar τ (conjugation_sq _) (conjugation_generates _ h₂) Z
    cases Z with
    | zero =>
      change Point.map (W' := Vbar) (Algebra.ofId (ZMod p) (Residue u)) P = 0 +
        Point.map (W' := Vbar) τ.toAlgHom 0 at hsumBar
      simp only [map_zero, add_zero] at hsumBar
      exact False.elim (Point.some_ne_zero hP ((Point.map_injective _) (hsumBar.trans (map_zero _).symm)))
    | some x₀ y₀ hZ' =>
      obtain ⟨a, b, ha, hb, hab⟩ := exists_affine_lift u U (hg.symm ▸ hZ')
      let c := δ a
      let d := δ b
      have hcd : U.Equation c d := hδ ▸ hab.map δ.toRingHom
      have haK : (V⁄(Extension u)).Nonsingular (j a) (j b) := by
        have hΔ : (V⁄(Extension u)).Δ ≠ 0 := by
          intro hy
          have hW : W.Δ = 0 := FaithfulSMul.algebraMap_injective I K
            ((algebraMap K (Extension u)).injective (by
              simpa only [V, WeierstrassCurve.baseChange, map_Δ, map_zero] using hy))
          exact Vbar.isUnit_Δ.ne_zero (by simp [Vbar, map_Δ, hW])
        apply equation_iff_nonsingular_of_Δ_ne_zero hΔ |>.mp
        exact hj ▸ hab.map j
      let Q : (V⁄(Extension u)).Point := .some (j a) (j b) haK
      have hcK : (V⁄(Extension u)).Nonsingular (j c) (j d) := by
        rw [show j c = σ (j a) from embedding_conjugation u a,
          show j d = σ (j b) from embedding_conjugation u b]
        exact (V.baseChange_nonsingular (f := σ.toAlgHom) σ.injective _ _).mpr haK
      have haBar : (Vbar⁄(Residue u)).Nonsingular (g a) (g b) := by rwa [ha, hb]
      have hcBar : (Vbar⁄(Residue u)).Nonsingular (g c) (g d) := by
        rw [show g c = τ (g a) from reduction_conjugation u a,
          show g d = τ (g b) from reduction_conjugation u b]
        exact (Vbar.baseChange_nonsingular (f := τ.toAlgHom) τ.injective _ _).mpr haBar
      have heBar : (Point.some x₀ y₀ hZ' : (Vbar⁄(Residue u)).Point) = Point.some (g a) (g b) haBar := by
        rw [Point.some.injEq]
        exact ⟨ha.symm, hb.symm⟩
      have hconjBar : Point.map (W' := Vbar) τ.toAlgHom (Point.some (g a) (g b) haBar) =
          Point.some (g c) (g d) hcBar := by
        rw [Point.map_some, Point.some.injEq]
        exact ⟨(reduction_conjugation u a).symm, (reduction_conjugation u b).symm⟩
      rw [heBar, hconjBar] at hsumBar
      have hnBar : ¬(g a = g c ∧ g b = (Vbar⁄(Residue u)).negY (g c) (g d)) := by
        intro h
        rw [Point.add_of_Y_eq h.1 h.2] at hsumBar
        exact Point.some_ne_zero hP ((Point.map_injective _) (hsumBar.trans (map_zero _).symm))
      have hnK : ¬(j a = j c ∧ j b = (V⁄(Extension u)).negY (j c) (j d)) := by
        rintro ⟨hx, hy⟩
        rw [← hj, map_negY] at hy
        apply hnBar
        exact ⟨congrArg g (embedding_injective u hx), by rw [← hg, map_negY, embedding_injective u hy]⟩
      obtain ⟨a₁, b₁, hxa, hyb, hxbar, hybar⟩ := exists_integral_sum_coordinates U j g
        (reduction_surjective u) hab hcd (hg.symm ▸ hnBar)
      rw [hj] at hxa hyb
      rw [hg] at hxbar hybar
      have hconjK : Point.map (W' := V) σ.toAlgHom Q = Point.some (j c) (j d) hcK := by
        dsimp only [Q]
        rw [Point.map_some, Point.some.injEq]
        exact ⟨(embedding_conjugation u a).symm, (embedding_conjugation u b).symm⟩
      have hsumK : Point.map (W' := V) (Algebra.ofId K (Extension u)) (extensionNorm u V Q) =
          (Point.some (j a) (j b) haK : (V⁄(Extension u)).Point) + Point.some (j c) (j d) hcK := by
        change _ = Q + _
        rw [← hconjK]
        exact baseChange_pointNorm V σ (conjugation_sq _) (conjugation_generates _ two_ne_zero) Q
      dsimp only [P] at hsumBar
      rw [Point.add_some hnBar] at hsumBar
      change Point.some (algebraMap (ZMod p) (Residue u) x) (algebraMap (ZMod p) (Residue u) y) _ = _ at hsumBar
      have hxbar' := (Point.some.inj hsumBar).1.trans hxbar
      have hybar' := (Point.some.inj hsumBar).2.trans hybar
      rw [Point.add_some hnK] at hsumK
      refine ⟨Q, ?_⟩
      change reducePoint W (extensionNorm u V Q) = P
      cases hN : extensionNorm u V Q with
      | zero =>
        rw [hN] at hsumK
        change (0 : (V⁄(Extension u)).Point) = _ at hsumK
        exact False.elim (Point.some_ne_zero _ hsumK.symm)
      | some x₁ y₁ hNxy =>
        rw [hN] at hsumK
        change Point.some (algebraMap K (Extension u) x₁) (algebraMap K (Extension u) y₁) _ = _ at hsumK
        have hxK := (Point.some.inj hsumK).1.trans hxa
        have hyK := (Point.some.inj hsumK).2.trans hyb
        obtain ⟨a₀, ha₀⟩ := exists_base_of_fixed u a₁ (embedding_injective u (by
          rw [embedding_conjugation, ← hxK, σ.commutes]))
        obtain ⟨b₀, hb₀⟩ := exists_base_of_fixed u b₁ (embedding_injective u (by
          rw [embedding_conjugation, ← hyK, σ.commutes]))
        have hx : x₁ = algebraMap I K a₀ := (algebraMap K (Extension u)).injective (by
          rw [hxK, ← ha₀, embedding_base])
        have hy : y₁ = algebraMap I K b₀ := (algebraMap K (Extension u)).injective (by
          rw [hyK, ← hb₀, embedding_base])
        have hx' : x = res a₀ := (algebraMap (ZMod p) (Residue u)).injective (by
          rw [hxbar', ← ha₀, reduction_base])
        have hy' : y = res b₀ := (algebraMap (ZMod p) (Residue u)).injective (by
          rw [hybar', ← hb₀, reduction_base])
        exact reducePoint_of_integral_coordinates W hNxy hP a₀ b₀ hx hy hx' hy'

/-- A nonsplit unit twist at a good prime `p ≥ 64` has a surjective local point norm. -/
theorem extensionNorm_surjective (W : Affine I) [(W.map res).IsElliptic] (hsize : 64 ≤ p) :
    Function.Surjective (extensionNorm u (W.map (algebraMap I K))) := by
  apply pointNorm_surjective_of_base_reduction _ _ _ _ (reductionHom W)
  · intro P
    exact norm_lifts_mod_reduction u W hsize (reducePoint W P)
  · exact (two_nsmul_bijective_on_reduction_kernel W (by omega)).2

/-- Transport surjectivity from the explicit unramified quadratic algebra
to a degree-two field presented using a root of the same unit. -/
theorem pointNorm_surjective_of_squareRoot {S : Type*} [Field S] [Algebra K S]
    [Algebra.IsQuadraticExtension K S] [IsGalois K S] [DecidableEq S]
    (W : Affine I) [(W.map res).IsElliptic] (hsize : 64 ≤ p)
    (r : S) (hr : r^2 = algebraMap K S (algebraMap I K u))
    (τ : S ≃ₐ[K] S) (hτ : τ*τ = 1) (hgen : ∀ γ : S ≃ₐ[K] S, γ = 1 ∨ γ = τ)
    (hneg : τ r = -r) : Function.Surjective (pointNorm (W.map (algebraMap I K)) τ hτ hgen) := by
  let V := W.map (algebraMap I K)
  let e := algEquivOfSquareRoot (algebraMap I K u) r hr
  let σ := conjugation (algebraMap I K u)
  let i := Algebra.ofId K S
  let j := Algebra.ofId K (Extension u)
  have hcomp : e.toAlgHom.comp σ.toAlgHom = τ.toAlgHom.comp e.toAlgHom := by
    apply AlgHom.ext
    intro x
    exact algEquivOfSquareRoot_conjugation (algebraMap I K u) r hr τ hneg x
  intro P
  obtain ⟨Q, hQ⟩ := extensionNorm_surjective u W hsize P
  let Q' := Point.map (W' := V) e.toAlgHom Q
  refine ⟨Q', Point.map_injective (W' := V) i ?_⟩
  calc
    Point.map (W' := V) i (pointNorm V τ hτ hgen Q') = Q' + Point.map (W' := V) τ.toAlgHom Q' :=
      baseChange_pointNorm V τ hτ hgen Q'
    _ = Point.map (W' := V) e.toAlgHom (Q + Point.map (W' := V) σ.toAlgHom Q) := by
      dsimp only [Q']
      rw [map_add, Point.map_map, Point.map_map, hcomp]
    _ = Point.map (W' := V) e.toAlgHom (Point.map (W' := V) j (extensionNorm u V Q)) :=
      congrArg (Point.map (W' := V) e.toAlgHom)
        (baseChange_pointNorm V σ (conjugation_sq _) (conjugation_generates _ two_ne_zero) Q).symm
    _ = Point.map (W' := V) i P := by
      rw [hQ]
      exact Point.map_baseChange (W' := V) e.toAlgHom P

end BSDUnramifiedPointNorm

#print axioms BSDUnramifiedPointNorm.extensionNorm_surjective
#print axioms BSDUnramifiedPointNorm.pointNorm_surjective_of_squareRoot
