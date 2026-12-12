import BSDPairQuadratic

/-! Realize the split conic test as a nondegenerate form on local cohomology. -/
namespace BSDSplitLocalForm
open BSDHilbertForm BSDSplitAdditive BSDMetabolicParity
open BSDLocalKummerCohomology BSDPadicHilbertNorm
open scoped Padic
open BSDSplitCharacter BSDSplitKummerCoordinate
open BSDTwoKummer WeierstrassCurve Affine BSDSplitCubic
open BSDQuadraticCharacters BSDSplitConic BSDContinuousCohomology CategoryTheory TopRep
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] (W : Affine K) [W.IsElliptic]
local notation "Ω" => AlgebraicClosure K
local notation "i" => (algebraMap K Ω)
local notation "G" => (Ω ≃ₐ[K] Ω)
local notation "F" => ZMod 2
local notation "B" => Multiplicative F
variable {a b c : K} (hW : W = model a b c) (hab : a ≠ b)
local notation "V" => (model (i a) (i b) (i c))
variable (hac : a ≠ c) (hbc : b ≠ c)
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (e : K ≃+* ℚ_[p])
noncomputable local instance : Module F (H1 W) := cohomologyModule W

include hp in
theorem trivial_iff (x y : Kˣ) : form e (cl x) (cl y) = 0 ↔
    BSDSplitConic.norm x.val y.val := by
  rw [form_eval,exponent_zero]
  let f := Units.map e.toRingHom.toMonoidHom
  refine (oddSymbol_one_iff hp (f x) (f y)).trans ?_
  change (∃ s t : ℚ_[p], s^2 = e x.val + e y.val * t^2) ↔ _
  constructor
  · rintro ⟨s,t,hst⟩
    exact ⟨e.symm s,e.symm t,by
      apply e.injective
      rw [map_add,map_mul,map_pow,map_pow,e.apply_symm_apply,e.apply_symm_apply,hst]⟩
  · rintro ⟨s,t,hst⟩
    exact ⟨e s,e t,by rw [← map_pow,hst,map_add,map_mul,map_pow]⟩

private def linearize (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [Module F X] [Module F Y] (f : X →+ Y) : X →ₗ[F] Y := f.toZModLinearMap 2

include hW hab hac hbc hp e in
theorem exists_form :
    ∃ q : QuadraticForm F (H1 W), (polarForm q).Nondegenerate ∧
      ∀ (C : cocycles W) (u v : Kˣ), Witness W a C u → Witness W b C v →
        (q (classOf W C) = 0 ↔ test a b c u.val v.val) := by
  let s := Units.mk0 (coeff a b c) (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
  let t := Units.mk0 (coeff b a c) (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc))
  have ht : form e (cl s) (cl t) = 0 := by
    apply (trivial_iff hp e s t).mpr
    change BSDSplitConic.norm (coeff a b c) (coeff b a c)
    simpa only [test,one_mul] using infinity a b c
  let l : H1 W →ₗ[F] Sq K × Sq K := LinearMap.prod
    (linearize (H1 W) (Sq K) (component W hW hab))
    (linearize (H1 W) (Sq K) (component W (hW.trans (model_swap_first_two a b c)) hab.symm))
  let j := LinearEquiv.ofBijective l (show Function.Bijective l from BSDSplitEquiv.bijective W hW hab hp e)
  refine ⟨BSDPairQuadratic.quadratic j (form e) (cl s) (cl t),
    BSDPairQuadratic.nondegenerate _ _ _ _ (BSDHilbertForm.nondegenerate e hp),?_⟩
  intro C u v hu hv
  have hj : j (classOf W C) = (cl u,cl v) :=
    Prod.ext (component_eq W hW hab hu) (component_eq W (hW.trans (model_swap_first_two a b c)) hab.symm hv)
  rw [BSDPairQuadratic.translated _ _ _ _ ht, hj]
  change form e (cl u + cl s) (cl v + cl t) = 0 ↔ _
  rw [← cl_mul, ← cl_mul, trivial_iff hp e]
  rfl

end BSDSplitLocalForm
#print axioms BSDSplitLocalForm.exists_form
