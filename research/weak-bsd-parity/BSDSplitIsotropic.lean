import BSDSplitLagrangians

/-! Global isotropy without the Poitou–Tate dimension assumption. -/
namespace BSDSplitIsotropic
open BSDSplitLagrangians Module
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
local notation "S" => BSDRamifiedSupport.support d
local notation "loc" => (finiteLocalization E S)
local notation "M" => (fun v : S => H1 (localCurve E (Subtype.val v)))

theorem sign (x : F) (z : ℤ) (hz : IsUnit z) (he : x = 0 ↔ z = 1) : (-1 : ℤ)^x.val = z := by
  rcases Int.units_eq_one_or hz.unit with h|h
  · have hj : z = 1 := congrArg Units.val h
    rw [(he.mpr hj),hj]
    rfl
  · have hj : z = -1 := congrArg Units.val h
    have hn : x ≠ 0 := fun hx => by have := he.mp hx; omega
    fin_cases x
    · exact (hn rfl).elim
    exact hj.symm

include hE in
theorem isotropic (T : Finset BSDTwistParity.Place) (q : ∀ v : T, QuadraticForm F (H1 (localCurve E v.val)))
    (hq : ∀ (v : T) (C : cocycles E) (u w : ℚˣ), Witness E a C u → Witness E b C w →
      (q v (restriction E v.val (classOf E C)) = 0 ↔ obstruction a b c hab hac hbc u w v.val = 1)) :
    ∀ y ∈ (finiteLocalization E T).range, QuadraticMap.pi q y = 0 := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨C,u,w,hC,hu,hw,hprod⟩ := BSDSplitGlobal.coordinates E hE hab hac hbc T x
  let f := obstruction a b c hab hac hbc u w
  have hj (v : T) : (-1 : ℤ) ^ (q v (finiteLocalization E T x v)).val = f v.val := by
    have hc := hq v C u w hu hw
    rw [hC] at hc
    apply sign _ _ _ hc
    unfold obstruction
    exact IsUnit.map _ (Group.isUnit _)
  have he : (-1 : ℤ) ^ (∑ v : T, (q v (finiteLocalization E T x v)).val) = 1 := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact (Finset.prod_congr rfl (fun v _ => hj v)).trans
      ((Finset.prod_coe_sort T f).trans hprod)
  rw [QuadraticMap.pi_apply]
  let n := ∑ v : T, (q v (finiteLocalization E T x v)).val
  have hev : n % 2 = 0 := by
    rw [neg_one_pow_eq_pow_mod_two n] at he
    by_contra hn
    rw [show n % 2 = 1 by omega] at he
    norm_num at he
  have he' : (n : F) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr (Nat.dvd_of_mod_eq_zero hev)
  simpa only [n,Nat.cast_sum,ZMod.natCast_zmod_val] using he'

include hE hab hac hbc h hsf in
theorem forms :
    ∃ q : ∀ v : S, QuadraticForm F (M v),
      (∀ v, (polarForm (q v)).Nondegenerate) ∧
      (∀ v, Lagrangian (q v) (originalSubmodule (localCurve E v.val))) ∧
      (∀ v, Lagrangian (q v) (twistedCondition E hr hs hd v.val)) ∧
      ∀ y ∈ (loc).range, QuadraticMap.pi q y = 0 := by
  choose q hn hx hy hc using local_choice E hE hab hac hbc hr hs hd h hsf
  exact ⟨q,hn,hx,hy,isotropic E hE hab hac hbc S q hc⟩

theorem half_bound {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hn : (polarForm q).Nondegenerate) (T : Submodule F V)
    (hi : ∀ y ∈ T, q y = 0) : finrank F T + finrank F T ≤ finrank F V := by
  have he : T ≤ (polarForm q).orthogonal T := by
    intro x hx y hy
    change QuadraticMap.polar q y x = 0
    rw [QuadraticMap.polar,hi _ (T.add_mem hy hx),hi x hx,hi y hy,sub_zero,sub_zero]
  have hk := Submodule.finrank_mono he
  have ht := (polarForm q).finrank_add_finrank_orthogonal' T
  rw [hn.ker_eq_bot, inf_bot_eq, finrank_bot,add_zero] at ht
  omega

include hE hab hac hbc h hsf hr hs hd in
theorem upper :
    finrank F (loc).range ≤ finrank F (BSDCrossPairing.LocalPoints E d) := by
  let (v : S) : FiniteDimensional F (M v) := finiteDimensional_cohomology E v.val
  obtain ⟨q,hn,hx,_,hi⟩ := forms E hE hab hac hbc hr hs hd h hsf
  have hnd := polar_pi_nondegenerate q hn
  have h₁ := half_bound _ hnd _ hi
  have h₂ := lagrangian_finrank _ hnd (lagrangian_pi q _ hx).2
  rw [finrank_pi_submodule] at h₂
  unfold BSDCrossPairing.LocalPoints
  rw [Module.finrank_pi_fintype]
  omega

include hE hab hac hbc h hsf hr hs in
theorem duality_of_lower
    (hl : finrank F (BSDCrossPairing.LocalPoints E d) ≤ finrank F (loc).range) :
    BSDPrimeComparison.DualityData E d hd := by
  let (v : S) : FiniteDimensional F (M v) := finiteDimensional_cohomology E v.val
  obtain ⟨q,hn,hx,hy,hi⟩ := forms E hE hab hac hbc hr hs hd h hsf
  refine ⟨r,hr,hs,S,q,outside E hr hs hd h,hn,hx,hy,?_⟩
  have hnd := polar_pi_nondegenerate q hn
  apply lagrangian_of_half_dimension _ hnd _ hi
  have h₁ := upper E hE hab hac hbc hr hs hd h hsf
  have h₂ := lagrangian_finrank _ hnd (lagrangian_pi q _ hx).2
  rw [le_antisymm h₁ hl]
  unfold BSDCrossPairing.LocalPoints
  rw [finrank_pi_submodule] at h₂
  simpa only [Module.finrank_pi_fintype] using h₂.symm

end BSDSplitIsotropic
#print axioms BSDSplitIsotropic.forms
#print axioms BSDSplitIsotropic.upper
#print axioms BSDSplitIsotropic.duality_of_lower
