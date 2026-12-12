import BSDAllHilbertForms

/-! A compatible family of forms on the cohomology of every completion. -/
namespace BSDSplitAllPlaces
open BSDAllHilbertForms BSDHilbertForm BSDSplitAdditive BSDMetabolicParity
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
variable {a b c : K} (hW : W = model a b c) (hab : a ≠ b)
local notation "V" => (model (i a) (i b) (i c))
variable (hac : a ≠ c) (hbc : b ≠ c)
noncomputable local instance : Module F (H1 W) := cohomologyModule W

include hW hab hac hbc in
theorem exists_form (h : Perfect K) :
    ∃ q : QuadraticForm F (H1 W), (polarForm q).Nondegenerate ∧
      ∀ (C : cocycles W) (u v : Kˣ), Witness W a C u → Witness W b C v →
        (q (classOf W C) = 0 ↔ test a b c u.val v.val) := by
  obtain ⟨B,hn,hB⟩ := h
  let s := Units.mk0 (coeff a b c) (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
  let t := Units.mk0 (coeff b a c) (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc))
  have ht : B (cl s) (cl t) = 0 := by
    apply (hB s t).mpr
    change BSDSplitConic.norm (coeff a b c) (coeff b a c)
    simpa only [test,one_mul] using infinity a b c
  let j := BSDSplitDescent.equiv W hW hab
  refine ⟨BSDPairQuadratic.quadratic j B (cl s) (cl t),
    BSDPairQuadratic.nondegenerate _ _ _ _ hn,?_⟩
  intro C u v hu hv
  have hj : j (classOf W C) = (cl u,cl v) :=
    Prod.ext (component_eq W hW hab hu) (component_eq W (hW.trans (model_swap_first_two a b c)) hab.symm hv)
  rw [BSDPairQuadratic.translated _ _ _ _ ht, hj]
  change B (cl u + cl s) (cl v + cl t) = 0 ↔ _
  rw [← cl_mul, ← cl_mul, hB]
  rfl

end BSDSplitAllPlaces

namespace BSDSplitAllPlaces
open BSDGoodComparison BSDRamifiedSupport BSDLocalDimensions BSDTwistParity
open BSDTwoKummer BSDLocalKummerCohomology BSDTwoSelmerLocalization BSDTwistedSelmerLocalization
open BSDMetabolicParity BSDTwistRootNumber BSDSplitCharacter BSDSplitConic
open WeierstrassCurve NumberField IsDedekindDomain BSDSplitCubic
open scoped Classical Padic

local notation "F" => ZMod 2
local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective
noncomputable local instance {K : Type*} [Field K] (E : Affine K) : Module F (H1 E) :=
  cohomologyModule E

variable (E : Affine ℚ) [E.IsElliptic] {a b c : ℚ} (hE : E = model a b c)
  (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

include hE in
theorem local_form (v : BSDTwistParity.Place) :
    ∃ q : QuadraticForm F (H1 (localCurve E v)), (polarForm q).Nondegenerate ∧
      (∀ x ∈ originalSubmodule (localCurve E v), q x = 0) ∧
      ∀ (C : cocycles E) (u w : ℚˣ), Witness E a C u → Witness E b C w →
        (q (restriction E v (classOf E C)) = 0 ↔ obstruction a b c hab hac hbc u w v = 1) := by
  let f := completionMap v
  let W := E.map f
  have hW := BSDSplitGlobal.mapped E hE v
  have ha := f.injective.ne hab
  have hb := f.injective.ne hac
  have hc := f.injective.ne hbc
  obtain ⟨q,hq,he⟩ := exists_form W hW ha hb hc (BSDAllHilbertForms.perfect v)
  refine ⟨q,hq,?_,?_⟩
  · intro x hx
    obtain ⟨C,rfl⟩ := classOf_surjective W x
    obtain ⟨u,hu⟩ := exists_witness W hW ha C
    obtain ⟨w,hw⟩ := exists_witness W (hW.trans (model_swap_first_two _ _ _)) ha.symm C
    exact (he C u w hu hw).mpr (BSDSplitRestriction.on_image W hW hu hw ha hb hc hx)
  · intro C u w hu hw
    rw [one_iff]
    exact he _ _ _ (BSDSplitRestriction.restrict f E hu) (BSDSplitRestriction.restrict f E hw)

end BSDSplitAllPlaces
#print axioms BSDSplitAllPlaces.local_form
