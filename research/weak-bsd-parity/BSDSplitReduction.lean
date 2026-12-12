import BSDSplitFamily

/-! Reduce global duality for a split cubic to local Kummer calculations. -/
namespace BSDSplitReduction
open BSDSplitDimension BSDSplitFamily BSDSplitIsotropic Module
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
variable {d : ℕ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ)) (hd : (d : ℚ) ≠ 0)
variable (h : SplitOutsideGood E d) (hsf : Squarefree d)

local notation "P" => BSDTwistParity.Place
local notation "V" => (fun v : P => H1 (localCurve E v))
local notation "K" => (fun v : P => originalSubmodule (localCurve E v))

def Large (v : P) := weight v ≤ finrank F (K v)

include hE hab hac hbc in
theorem lower (S T : Finset P) (hst : S ⊆ T) (hreal : real ∈ T) (htwo : two ∈ T)
    (hg : GoodOutside E T a b) (hk : ∀ v ∈ T, v ∉ S → Large E v) :
    finrank F (∀ v : S, K v.val) ≤ finrank F (finiteLocalization E S).range := by
  let (v : T) := finiteDimensional_cohomology E v.val
  let (v : S) := finiteDimensional_cohomology E v.val
  choose q hn hi he using BSDSplitAllPlaces.local_form E hE hab hac hbc
  let t := fun v : T => q v.val
  let s := fun v : S => q v.val
  have ht := polar_pi_nondegenerate t (fun v => hn _)
  have hs := polar_pi_nondegenerate s (fun v => hn _)
  have hz := isotropic E hE hab hac hbc T t (fun v => he _)
  have hL : Lagrangian (QuadraticMap.pi t) (finiteLocalization E T).range := by
    apply lagrangian_of_half_dimension _ ht _ hz
    have hu := half_bound _ ht _ hz
    have ha := BSDSplitFamily.lower E hE hab T hg
    have hd := dimension_sum E hE hab T hreal htwo
    omega
  have hK (v : P) (hv : v ∈ T) (hw : v ∉ S) : Lagrangian (q v) (K v) := by
    let := finiteDimensional_cohomology E v
    apply lagrangian_of_half_dimension _ (hn v) _ (hi v)
    have hu := half_bound _ (hn v) _ (hi v)
    have ha : weight v ≤ finrank F (originalSubmodule (localCurve E v)) := hk v hv hw
    have hd := dimension E hE hab v
    omega
  have hp := BSDLocalizationProjection.orthogonal_projection E S T q hst hn hK hL
  have hm : finrank F ((polarForm (QuadraticMap.pi s)).orthogonal (finiteLocalization E S).range) ≤
      finrank F (finiteLocalization E S).range := Submodule.finrank_mono hp
  have hd := (polarForm (QuadraticMap.pi s)).finrank_add_finrank_orthogonal'
    (finiteLocalization E S).range
  rw [hs.ker_eq_bot, inf_bot_eq, finrank_bot,add_zero] at hd
  have hx : ∀ x ∈ Submodule.pi Set.univ (fun v : S => K v.val), QuadraticMap.pi s x = 0 := by
    intro x hx
    rw [QuadraticMap.pi_apply]
    exact Finset.sum_eq_zero (fun v _ => hi _ _ (hx v (Set.mem_univ v)))
  have hu := half_bound _ hs _ hx
  rw [finrank_pi_submodule] at hu
  rw [finrank_pi_fintype]
  omega

include hE hab hac hbc h hsf hr hs in
theorem duality (T : Finset P) (hst : support d ⊆ T) (hreal : real ∈ T) (htwo : two ∈ T)
    (hg : GoodOutside E T a b) (hk : ∀ v ∈ T, v ∉ support d → Large E v) :
    BSDPrimeComparison.DualityData E d hd :=
  duality_of_lower E hE hab hac hbc hr hs hd h hsf
    (lower E hE hab hac hbc _ T hst hreal htwo hg hk)

end BSDSplitReduction
#print axioms BSDSplitReduction.lower
#print axioms BSDSplitReduction.duality
