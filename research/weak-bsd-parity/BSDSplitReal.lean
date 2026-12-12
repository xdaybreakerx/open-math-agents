import BSDOutsideSupport

/-! At the real place the smaller of two roots gives a nonzero Kummer class. -/
namespace BSDSplitReal
open BSDSplitKummerCoordinate BSDSplitReduction BSDSplitDimension Module WeierstrassCurve.Affine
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
theorem nonzero (e : K ≃+* ℝ) (h : e b < e a) :
    ∃ P : W.Point, pointKummer W P ≠ 0 := by
  have hp : W.Nonsingular b 0 := equation_iff_nonsingular.mp (by
    rw [hW,model_equation_iff]
    simp)
  refine ⟨.some b 0 hp,?_⟩
  intro he
  have hw : Witness W a 0 1 :=
    ⟨1,by simp,fun g => iff_of_true (map_one g) (Or.inl rfl)⟩
  obtain ⟨t,_,ht⟩ := at_point W hW hw hab hac hbc hp ((map_zero _).trans he.symm)
  rw [coord,if_neg hab.symm, Units.val_one] at ht
  have hx := congrArg e ht
  rw [map_one,map_mul,map_sub,map_pow] at hx
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sq_nonneg (e t))]

include hW hab hac hbc in
theorem lower [FiniteDimensional F (H1 W)] (e : K ≃+* ℝ) :
    1 ≤ finrank F (originalSubmodule W) := by
  obtain ⟨P,hP⟩ : ∃ P : W.Point, pointKummer W P ≠ 0 := by
    rcases lt_or_gt_of_ne (e.injective.ne hab) with h | h
    · exact nonzero W (hW.trans (model_swap_first_two _ _ _)) hab.symm hbc hac e h
    exact nonzero W hW hab hac hbc e h
  let x : originalSubmodule W := ⟨pointKummer W P,P,rfl⟩
  have h : x ≠ 0 := fun h => hP (congrArg Subtype.val h)
  exact finrank_pos_iff.mpr ⟨x,0,h⟩

end

variable (E : Affine ℚ) [E.IsElliptic] {a b c : ℚ} (hE : E = model a b c)
  (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

include hE hab hac hbc in
theorem large (i : InfinitePlace ℚ) : Large E (.inl i) := by
  have hi : i.IsReal := Subsingleton.elim Rat.infinitePlace i ▸ Rat.isReal_infinitePlace
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hi
  let := finiteDimensional_cohomology E (.inl i)
  let f := completionMap (.inl i)
  let : CharZero (Completion (.inl i)) := charZero_of_injective_ringHom f.injective
  have hr : Sum.inl i = real := placeEquiv.injective (by rw [real,placeEquiv.apply_symm_apply]; rfl)
  have ht : Sum.inl i ≠ two := fun h => by cases h
  unfold Large
  rw [weight,if_neg ht,if_pos hr]
  exact lower (localCurve E (.inl i)) (BSDSplitGlobal.mapped E hE (.inl i)) (f.injective.ne hab)
    (f.injective.ne hac) (f.injective.ne hbc) e

end BSDSplitReal
#print axioms BSDSplitReal.large
