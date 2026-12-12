import BSDTwistHalving
import BSDCrossPairing

/-! Equality of actual two-Selmer groups for twists supported at primes without residue two-torsion. -/
namespace BSDInertSelmer
open WeierstrassCurve BSDQuadraticTwist BSDTwoKummer BSDLocalKummerNorm
open BSDTwistedSelmerLocalization BSDTwistParity BSDLocalKummerCohomology
open BSDTwistHalving BSDTwoSelmerLocalization BSDRamifiedSupport BSDGoodComparison
open NumberField IsDedekindDomain
open scoped Padic Classical

private theorem halves_of_equiv {U V : Type*} [AddCommGroup U] [AddCommGroup V] (e : U ≃+ V)
    (h : ∀ x : V, ∃ y, (2 : ℕ) • y = x) (x : U) : ∃ y, (2 : ℕ) • y = x := by
  obtain ⟨y,hy⟩ := h (e x)
  exact ⟨e.symm y, by rw [← map_nsmul, hy, e.symm_apply_apply]⟩

private theorem kummer_zero {K : Type*} [Field K] [CharZero K]
    (W : Affine K) [W.IsElliptic] (h : ∀ x : W.Point, ∃ y, (2 : ℕ) • y = x) (x : W.Point) :
    pointKummer W x = 0 := by
  rw [← AddMonoidHom.mem_ker, pointKummer_ker]
  exact h x

theorem local_eq {M : Type} [Field M] (f : ℚ →+* M) (A : Affine ℚ) [A.IsElliptic]
    {d : ℚ} {r : AlgebraicClosure ℚ} (hr : r ≠ 0)
    (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) d) (hd : d ≠ 0)
    {p : ℕ} [Fact p.Prime] (e : M ≃+* ℚ_[p]) (W : Affine ℤ_[p])
    (hW : (A.map f).map e.toRingHom = W.map (algebraMap ℤ_[p] ℚ_[p]))
    [(W.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2) (hv : (e (f d)).valuation = 1)
    (hn : NoRoot W) :
    letI : CharZero M := charZero_of_injective_ringHom f.injective
    twistedLocalImage f A hr hs hd = (pointKummer (A.map f)).range := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  let V := A.map f
  have hfd : f d ≠ 0 := (map_ne_zero f).mpr hd
  let := twist_isElliptic V hfd
  let T := twist V (f d)
  have hT : T.map e.toRingHom = twist (W.map (algebraMap ℤ_[p] ℚ_[p])) (e (f d)) := by
    let : Algebra M ℚ_[p] := e.toRingHom.toAlgebra
    exact (twist_baseChange (L := ℚ_[p]) V (f d)).trans (congrArg (fun C => twist C (e (f d))) hW)
  let j := (pointEquivOfRingEquiv V e).trans (BSDSplitCubic.pointModelCongr hW)
  let k := (pointEquivOfRingEquiv T e).trans (BSDSplitCubic.pointModelCongr hT)
  have ho := kummer_zero V (halves_of_equiv j (original_half W hn hp))
  have ht := kummer_zero T (halves_of_equiv k (half W hn hp ((map_ne_zero e).mpr hfd) hv))
  apply le_antisymm
  · rintro _ ⟨P,rfl⟩
    rw [AddMonoidHom.comp_apply, ht P, map_zero]
    exact AddSubgroup.zero_mem _
  · rintro _ ⟨P,rfl⟩
    rw [ho P]
    exact AddSubgroup.zero_mem _


local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective
noncomputable local instance {K : Type*} [Field K] (E : Affine K) : Module (ZMod 2) (H1 E) :=
  cohomologyModule E

def Inert (A : Affine ℚ) (d : ℕ) : Prop :=
  ∀ p : HeightOneSpectrum (𝓞 ℚ),
    let q := Rat.HeightOneSpectrum.primesEquiv p
    letI : Fact q.val.Prime := ⟨q.property⟩
    let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
    q.val ∣ d → ∃ W : Affine ℤ_[q.val],
      (localCurve A (.inr p)).map e.toRingHom = W.map (algebraMap ℤ_[q.val] ℚ_[q.val]) ∧
      (W.map PadicInt.toZMod).IsElliptic ∧ NoRoot W

variable (A : Affine ℚ) [A.IsElliptic] {d : ℕ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ)) (hd : (d : ℚ) ≠ 0)
variable (h : SplitOutsideGood A d) (hsf : Squarefree d) (hn : Inert A d)

include h hsf hn in
theorem all_places (v : BSDTwistParity.Place) :
    twistedCondition A hr hs hd v = originalSubmodule (localCurve A v) := by
  rcases h v with hsq | ⟨p, rfl, hp, hg⟩
  · exact twistedCondition_eq_of_square A hr hs hd v hsq
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  by_cases hdv : q.val ∣ d
  · let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
    obtain ⟨W,hW,hE,hnW⟩ := hn p hdv
    let := hE
    let : NeZero d := ⟨hsf.ne_zero⟩
    have hv : (e (completionMap (.inr p) (d : ℚ))).valuation = 1 := by
      rw [map_natCast, map_natCast, Padic.valuation_natCast, BSDJacobiTwist.prime_val hsf hdv]
      rfl
    exact congrArg (AddSubgroup.toZModSubmodule 2)
      (local_eq (completionMap (.inr p)) A hr hs hd e W hW hp hv hnW)
  · exact unit_condition A hr hs hd p hp hg hdv

include h hsf hn in
theorem subgroup :
    twistedSelmerSubgroup A hr hs hd = selmerSubgroup A := by
  ext x
  rw [mem_twistedSelmer_iff, mem_selmer_iff]
  exact forall_congr' fun v => by rw [all_places A hr hs hd h hsf hn v]

theorem comparison (h : SplitOutsideGood A d) (hsf : Squarefree d) (hn : Inert A d) :
    letI : (twist A (d : ℚ)).IsElliptic := twist_isElliptic A hd
    Nonempty (selmerSubgroup (twist A (d : ℚ)) ≃+ selmerSubgroup A) := by
  let := twist_isElliptic A hd
  let hroot := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ))
    (n := 2) (by decide)
  let r := Classical.choose hroot
  have hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ) := Classical.choose_spec hroot
  have hr : r ≠ 0 := by
    intro he
    exact (map_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mpr hd (by rw [← hs, he]; norm_num)
  rw [← subgroup A hr hs hd h hsf hn]
  exact ⟨selmerEquivTwistedSelmerSubgroup A hr hs hd⟩

include h hsf hn in
theorem dimension :
    BSDClassicalFiniteSelmer.classicalTwoDimension A =
      BSDClassicalFiniteSelmer.classicalTwoDimension (twist A (d : ℚ)) := by
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsf.ne_zero
  let := twist_isElliptic A hd
  obtain ⟨j⟩ := comparison A hd h hsf hn
  let T := twist A (d : ℚ)
  let e (B : Affine ℚ) [B.IsElliptic] :=
    (BSDClassicalFiniteSelmer.stageEquiv B 1).symm.trans
      ((BSDDyadicSelmerLimit.stageEquivGroup B 1).trans (stageEquivSelmerSubgroup B).toEquiv)
  rw [BSDClassicalFiniteSelmer.classicalTwoDimension_eq_log,
    BSDClassicalFiniteSelmer.classicalTwoDimension_eq_log]
  exact congrArg (Nat.log 2) (Nat.card_congr (((e A).trans j.symm.toEquiv).trans (e T).symm))

end BSDInertSelmer
#print axioms BSDInertSelmer.comparison
#print axioms BSDInertSelmer.local_eq
#print axioms BSDInertSelmer.dimension
