import BSDLocalCount

/-! The local Kummer lower bound at each finite place, without a reduction hypothesis. -/
namespace BSDSplitPadic
open BSDSplitReduction BSDSplitDimension BSDLocalKummerNorm BSDLocalDoublingIndex Module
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


section
variable {K : Type*} [Field K] [CharZero K] (W : Affine K) [W.IsElliptic]
variable {a b c : K} (hW : W = model a b c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

include hW hab hac hbc in
theorem lower [FiniteDimensional F (H1 W)] {p : ℕ} [Fact p.Prime] (e : K ≃+* ℚ_[p]) :
    2 ≤ finrank F (originalSubmodule W) ∧ (p = 2 → 3 ≤ finrank F (originalSubmodule W)) := by
  have he : W.map e.toRingHom = model (e a) (e b) (e c) := by
    rw [hW]
    simp [model,WeierstrassCurve.map]
  let L := model (e a) (e b) (e c)
  let : L.IsElliptic := by unfold L; rw [← he]; infer_instance
  let j := (pointEquivOfRingEquiv W e).trans (pointModelCongr he)
  have hcard : (dbl L.Point).range.index = 2^finrank F (originalSubmodule W) := by
    have hv : Nat.card (originalSubmodule W) = 2^finrank F (originalSubmodule W) := by
      rw [Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod]
    exact (card_doubles j).symm.trans
      ((Nat.card_congr (pointQuotientEquivKummerImage W).toEquiv).trans hv)
  have hn : (dbl L.Point).range.index ≠ 0 := by rw [hcard]; positivity
  obtain ⟨h₁,h₂⟩ := BSDLocalCount.lower_bound (e.injective.ne hab) (e.injective.ne hac)
    (e.injective.ne hbc) hn
  rw [hcard] at h₁ h₂
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h₁,?_⟩
  intro hp
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  apply h₂
  subst p
  have he : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p
  rw [he]
  norm_num

end

variable (E : Affine ℚ) [E.IsElliptic] {a b c : ℚ} (hE : E = model a b c)
  (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

include hE hab hac hbc in
theorem large (p : HeightOneSpectrum (𝓞 ℚ)) : Large E (.inr p) := by
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
  let f := completionMap (.inr p)
  let : CharZero (Completion (.inr p)) := charZero_of_injective_ringHom f.injective
  let := finiteDimensional_cohomology E (.inr p)
  obtain ⟨ho,ht⟩ := lower (localCurve E (.inr p)) (BSDSplitGlobal.mapped E hE (.inr p))
    (f.injective.ne hab) (f.injective.ne hac) (f.injective.ne hbc) e
  have hr : Sum.inr p ≠ real := fun h => by cases h
  unfold Large
  rw [weight,if_neg hr,tsub_zero]
  split
  · rename_i h
    have hh := congrArg placeEquiv h
    rw [two,placeEquiv.apply_symm_apply] at hh
    exact ht (congrArg Subtype.val (Option.some.inj hh))
  exact ho

include hE hab hac hbc in
theorem all (v : BSDTwistParity.Place) : Large E v := by
  rcases v with i | p
  · exact BSDSplitReal.large E hE hab hac hbc i
  exact large E hE hab hac hbc p

end BSDSplitPadic
#print axioms BSDSplitPadic.all
