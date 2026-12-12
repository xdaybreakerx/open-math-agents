import BSDSplitPadic

/-! Finite Selmer parity for the allowed twists of a split cubic over the rationals. -/
namespace BSDSplitParity
open BSDSplitPadic BSDClassicalFiniteSelmer BSDQuadraticTwist BSDPrimarySelmerExponent BSDInertCorank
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

variable {d : ℕ} (h : SplitOutsideGood E d) (hsf : Squarefree d)

include hE hab hac hbc h hsf in
theorem duality : BSDPrimeComparison.DualityData E d (Nat.cast_ne_zero.mpr hsf.ne_zero) :=
  BSDOutsideSupport.duality E hE hab hac hbc _ h hsf (BSDSplitPadic.all E hE hab hac hbc)

include hE hab hac hbc h hsf in
theorem finite_parity :
    letI : (twist E (d : ℚ)).IsElliptic := twist_isElliptic E (Nat.cast_ne_zero.mpr hsf.ne_zero)
    classicalTwoDimension E % 2 = classicalTwoDimension (twist E (d : ℚ)) % 2 :=
  BSDOutsideSupport.finite_parity E hE hab hac hbc (Nat.cast_ne_zero.mpr hsf.ne_zero)
    h hsf (BSDSplitPadic.all E hE hab hac hbc)

include hE hab hac hbc h hsf in
theorem corrected :
    letI : (twist E (d : ℚ)).IsElliptic := twist_isElliptic E (Nat.cast_ne_zero.mpr hsf.ne_zero)
    (classicalSelmerCorank E + reducedShaTwoLog E) % 2 =
      (classicalSelmerCorank (twist E (d : ℚ)) + reducedShaTwoLog (twist E (d : ℚ))) % 2 := by
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsf.ne_zero
  let := twist_isElliptic E hd
  have he := BSDSplitParity.finite_parity E hE hab hac hbc h hsf
  rw [dimension_eq,dimension_eq,← torsion E hd] at he
  omega

include hE hab hac hbc h hsf in
theorem parity_iff :
    letI : (twist E (d : ℚ)).IsElliptic := twist_isElliptic E (Nat.cast_ne_zero.mpr hsf.ne_zero)
    classicalSelmerCorank E % 2 = classicalSelmerCorank (twist E (d : ℚ)) % 2 ↔
    reducedShaTwoLog E % 2 = reducedShaTwoLog (twist E (d : ℚ)) % 2 := by
  let := twist_isElliptic E (Nat.cast_ne_zero.mpr hsf.ne_zero)
  have := BSDSplitParity.corrected E hE hab hac hbc h hsf
  omega

end BSDSplitParity
#print axioms BSDSplitParity.duality
#print axioms BSDSplitParity.finite_parity
#print axioms BSDSplitParity.corrected
#print axioms BSDSplitParity.parity_iff
