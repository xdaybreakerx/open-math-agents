import BSDRamifiedTwist
import BSDCrossPairing

/-! Equality of the dimensions of the two local Kummer images on the ramified support. -/
namespace BSDLocalDimensions
open WeierstrassCurve NumberField IsDedekindDomain BSDTwistedSelmerLocalization BSDTwistParity
open BSDLocalKummerNorm BSDTwoKummer BSDLocalKummerCohomology BSDTwoSelmerLocalization BSDQuadraticTwist
open BSDGoodComparison BSDRamifiedSupport BSDGoodReductionPoints BSDQuadraticNorm
open scoped Classical Padic

private theorem card_doubles {U V : Type*} [AddCommGroup U] [AddCommGroup V] (j : U ≃+ V) :
    Nat.card (U ⧸ (nsmulAddMonoidHom (2 : ℕ) : U →+ U).range) =
    Nat.card (V ⧸ (nsmulAddMonoidHom (2 : ℕ) : V →+ V).range) := by
  refine Nat.card_congr (QuotientAddGroup.congr _ _ j ?_).toEquiv
  ext P
  constructor
  · rintro ⟨_, ⟨X, rfl⟩, he⟩
    exact ⟨j X, (map_nsmul j 2 X).symm.trans he⟩
  · rintro ⟨X, rfl⟩
    obtain ⟨Y, rfl⟩ := j.surjective X
    exact ⟨(2 : ℕ) • Y, ⟨Y, rfl⟩, map_nsmul j 2 Y⟩

private theorem range_card {U V Z : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup Z]
    (f : U →+ V) (g : V →+ Z) (hg : Function.Injective g) :
    Nat.card (g.comp f).range = Nat.card f.range := by
  let j : f.range → (g.comp f).range := fun x => ⟨g x.val, by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨y, congrArg g hy⟩⟩
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective j
  constructor
  · exact fun _ _ h => Subtype.ext (hg (congrArg Subtype.val h))
  · rintro ⟨_,y,rfl⟩
    exact ⟨⟨f y, y, rfl⟩, rfl⟩

theorem local_card {M : Type} [Field M] (f : ℚ →+* M) (A : Affine ℚ) [A.IsElliptic]
    {d : ℚ} {r : AlgebraicClosure ℚ} (hr : r ≠ 0)
    (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) d) (hd : d ≠ 0)
    {p : ℕ} [Fact p.Prime] (e : M ≃+* ℚ_[p]) (W : Affine ℤ_[p])
    (hW : (A.map f).map e.toRingHom = W.map (algebraMap ℤ_[p] ℚ_[p]))
    [(W.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2) (u : ℤ_[p]ˣ)
    (hu : e (f d) = algebraMap ℤ_[p] ℚ_[p] (BSDRamifiedPadic.radicand u)) :
    letI : CharZero M := charZero_of_injective_ringHom f.injective
    Nat.card (twistedLocalImage f A hr hs hd) = Nat.card (pointKummer (A.map f)).range := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  let V := A.map f
  have hfd : f d ≠ 0 := (map_ne_zero f).mpr hd
  let := twist_isElliptic V hfd
  let T := twist V (f d)
  have hT : T.map e.toRingHom = twist (W.map (algebraMap ℤ_[p] ℚ_[p])) (e (f d)) := by
    let : Algebra M ℚ_[p] := e.toRingHom.toAlgebra
    exact (twist_baseChange (L := ℚ_[p]) V (f d)).trans (congrArg (fun C => twist C (e (f d))) hW)
  rw [hu] at hT
  let j := (pointEquivOfRingEquiv V e).trans (BSDSplitCubic.pointModelCongr hW)
  let k := (pointEquivOfRingEquiv T e).trans (BSDSplitCubic.pointModelCongr hT)
  have ht : Nat.card (twistedLocalImage f A hr hs hd) = Nat.card (pointKummer T).range := by
    unfold twistedLocalImage twistImage
    exact range_card _ _ (twistComparison_bijective _ _ _).injective
  rw [ht, ← Nat.card_congr (pointQuotientEquivKummerImage T).toEquiv,
    ← Nat.card_congr (pointQuotientEquivKummerImage V).toEquiv, card_doubles k, card_doubles j]
  let eq := quotientDoublesEquivOfReduction (reductionHom W) (reductionHom_surjective W)
    (two_nsmul_bijective_on_reduction_kernel W hp).surjective
  exact (Nat.card_congr (BSDRamifiedTwist.quotientEquiv u W hp)).trans
    ((Nat.card_congr eq.toEquiv).trans card_quotientDoubles_eq_card_twoTorsion).symm

local notation "F" => ZMod 2
local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective
noncomputable local instance {K : Type*} [Field K] (E : Affine K) : Module F (H1 E) :=
  cohomologyModule E

variable (A : Affine ℚ) [A.IsElliptic] {d : ℕ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ)) (hd : (d : ℚ) ≠ 0)
variable (h : SplitOutsideGood A d) (hsf : Squarefree d)

local notation "S" => support d
local notation "X" => originalPreimage A S
local notation "Y" => twistedPreimage A hr hs hd S

open Module BSDCrossPairing
include h hsf in
theorem equal_dimension (v : BSDTwistParity.Place) (hv : v ∈ S) :
    finrank F (twistedCondition A hr hs hd v) = finrank F (originalSubmodule (localCurve A v)) := by
  let := finiteDimensional_cohomology A v
  have hc : Nat.card (twistedCondition A hr hs hd v) = Nat.card (originalSubmodule (localCurve A v)) := by
    rcases v with i | p
    · simp [BSDRamifiedSupport.support] at hv
    let q := Rat.HeightOneSpectrum.primesEquiv p
    let : Fact q.val.Prime := ⟨q.property⟩
    let : NeZero d := ⟨hsf.ne_zero⟩
    have hv₁ : padicValNat q.val d = 1 :=
      BSDJacobiTwist.prime_val hsf ((mem_support_iff p hsf.ne_zero).mp hv)
    let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
    let f := completionMap (.inr p)
    obtain ⟨hp, hg⟩ : q.val ≠ 2 ∧ hasSmoothIntegralModel p (localCurve A (.inr p)) := by
      rcases h (.inr p) with ⟨x, hx⟩ | ⟨p', he, hp, hg⟩
      · have hx' : e x ^ 2 = (d : ℚ_[q.val]) := by
          rw [← map_pow, hx, map_natCast, map_natCast]
        have hz := congrArg Padic.valuation hx'
        rw [Padic.valuation_pow, Padic.valuation_natCast, hv₁] at hz
        omega
      · cases Sum.inr.inj he
        exact ⟨hp, hg⟩
    obtain ⟨V, hV, hE⟩ := exists_padic_model p (localCurve A (.inr p)) hg
    let := hE
    have hv₂ : padicValRat q.val (d : ℚ) = 1 := by rw [padicValRat.of_nat, hv₁]; rfl
    obtain ⟨u, hu⟩ := exists_padic_uniformizer_unit p d hd hv₂
    exact local_card f A hr hs hd e V hV hp u hu
  rw [Module.natCard_eq_pow_finrank (K := F) (V := ↥(twistedCondition A hr hs hd v)),
    Module.natCard_eq_pow_finrank (K := F) (V := ↥(originalSubmodule (localCurve A v))),
    Nat.card_zmod] at hc
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hc

noncomputable abbrev TwistPoints :=
  ∀ v : S, twistedCondition A hr hs hd v.val

include h hsf in
theorem product_dimension : finrank F (TwistPoints A hr hs hd) = finrank F (LocalPoints A d) := by
  let (v : S) := finiteDimensional_cohomology A v.val
  unfold TwistPoints LocalPoints
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun v _ => equal_dimension A hr hs hd h hsf v.val v.property

end BSDLocalDimensions
#print axioms BSDLocalDimensions.product_dimension
