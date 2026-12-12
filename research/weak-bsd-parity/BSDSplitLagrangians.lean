import BSDSplitLocalForm
import BSDLocalForms

/-! A compatible choice of the local forms for the split model. -/
namespace BSDSplitLagrangians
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

include h hsf in
omit [E.IsElliptic] in
theorem odd_place (v : S) : ∃ (p : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧
    Nonempty (Completion v.val ≃+* ℚ_[p]) := by
  rcases v with ⟨i|p,hv⟩
  · simp [support] at hv
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let : NeZero d := ⟨hsf.ne_zero⟩
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
  refine ⟨q.val,inferInstance,?_,⟨e⟩⟩
  rcases h (.inr p) with ⟨x,hx⟩ | ⟨p',he,hp,_⟩
  · have hv₁ : padicValNat q.val d = 1 :=
      BSDJacobiTwist.prime_val hsf ((mem_support_iff p hsf.ne_zero).mp hv)
    have hx' : e x ^ 2 = (d : ℚ_[q.val]) := by rw [← map_pow,hx,map_natCast,map_natCast]
    have hz := congrArg Padic.valuation hx'
    rw [Padic.valuation_pow,Padic.valuation_natCast,hv₁] at hz
    omega
  · cases Sum.inr.inj he
    exact hp

def Compatible (v : S) (q : QuadraticForm F (M v)) : Prop :=
  ∀ (C : cocycles E) (u v' : ℚˣ), Witness E a C u → Witness E b C v' →
    (q (restriction E v.val (classOf E C)) = 0 ↔ obstruction a b c hab hac hbc u v' v.val = 1)

include hE h hsf in
theorem local_choice (v : S) :
    ∃ q : QuadraticForm F (M v), (polarForm q).Nondegenerate ∧
      Lagrangian q (originalSubmodule (localCurve E v.val)) ∧
      Lagrangian q (twistedCondition E hr hs hd v.val) ∧ Compatible E hab hac hbc v q := by
  obtain ⟨p,hp,hn,⟨e⟩⟩ := odd_place E h hsf v
  let := finiteDimensional_cohomology E v.val
  let f := completionMap v.val
  let W := E.map f
  have hW := BSDSplitGlobal.mapped E hE v.val
  have ha := f.injective.ne hab
  have hb := f.injective.ne hac
  have hc := f.injective.ne hbc
  obtain ⟨q,hq,he⟩ := BSDSplitLocalForm.exists_form W hW ha hb hc hn e
  have hj := BSDLocalComplement.compl E hr hs hd h hsf v.val v.property
  have hdim := Submodule.finrank_add_eq_of_isCompl hj
  have hsame := equal_dimension E hr hs hd h hsf v.val v.property
  refine ⟨q,hq,lagrangian_of_half_dimension q hq _ ?_ (by rw [hsame] at hdim; exact hdim.symm),
    lagrangian_of_half_dimension q hq _ ?_ (by rw [← hsame] at hdim; exact hdim.symm),?_⟩
  · intro x hx
    obtain ⟨C,rfl⟩ := classOf_surjective W x
    obtain ⟨u,hu⟩ := exists_witness W hW ha C
    obtain ⟨w,hw⟩ := exists_witness W (hW.trans (model_swap_first_two _ _ _)) ha.symm C
    exact (he C u w hu hw).mpr (BSDSplitRestriction.on_image W hW hu hw ha hb hc hx)
  · intro x hx
    obtain ⟨C,rfl⟩ := classOf_surjective W x
    obtain ⟨u,hu⟩ := exists_witness W hW ha C
    obtain ⟨w,hw⟩ := exists_witness W (hW.trans (model_swap_first_two _ _ _)) ha.symm C
    change classOf W C ∈ twistedLocalImage f E hr hs hd at hx
    unfold twistedLocalImage at hx
    exact (he C u w hu hw).mpr (BSDSplitTwistConic.on_twist W hW _ _ _ hu hw ha hb hc hx)
  · intro C u w hu hw
    rw [one_iff]
    exact he _ _ _ (BSDSplitRestriction.restrict f E hu) (BSDSplitRestriction.restrict f E hw)

end BSDSplitLagrangians
#print axioms BSDSplitLagrangians.local_choice
