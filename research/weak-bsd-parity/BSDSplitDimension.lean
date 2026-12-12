import BSDLocalizationProjection

/-! Upper bounds on the dimension of split local cohomology, including two and infinity. -/
namespace BSDSplitDimension
open BSDHilbertForm BSDExceptionalHilbert BSDDyadicHilbertNorm Module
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


local notation "D" => ℚ_[2]

theorem cl_sq {K : Type*} [Field K] (u : Kˣ) : cl (u^2) = 0 :=
  Additive.toMul.injective ((QuotientGroup.eq_one_iff (u^2)).mpr ⟨u,rfl⟩)

theorem two_upper : Finite (Sq D) ∧ Nat.card (Sq D) ≤ 8 := by
  let f (i : Fin 2 × Fin 4) : Sq D := cl (Units.mk0 _ (rep_ne i.1 i.2))
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨a,rfl⟩ := onto a
    obtain ⟨e,u,x,hx,ha⟩ := exists_small_square_class a
    have he : a = (Units.mk0 x hx)^2 * Units.mk0 _ (rep_ne e u) := Units.ext (by simpa using ha)
    exact ⟨(e,u),by rw [he,cl_mul,cl_sq]; exact (zero_add (f (e,u))).symm⟩
  exact ⟨Finite.of_surjective f hf,by simpa [Nat.card_prod] using Nat.card_le_card_of_surjective f hf⟩

theorem real_upper : Finite (Sq ℝ) ∧ Nat.card (Sq ℝ) ≤ 2 := by
  let f (i : Bool) : Sq ℝ := if i then cl (-1) else 0
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨a,rfl⟩ := onto a
    have h (b : ℝˣ) (hb : 0 < b.val) : cl b = 0 := by
      let t := Units.mk0 (Real.sqrt b.val) (Real.sqrt_pos.mpr hb).ne'
      have he : b = t^2 := Units.ext (by simp [t,Real.sq_sqrt hb.le])
      rw [he,cl_sq]
    rcases lt_or_gt_of_ne a.ne_zero with ha|ha
    · refine ⟨true,?_⟩
      have he : cl (-a) = 0 := h _ (by simpa)
      have ht : (-1 : ℝˣ) * (-a) = a := by simp
      have := congrArg cl ht
      rw [cl_mul,he] at this
      exact (add_zero _).symm.trans this
    exact ⟨false,(h a ha).symm⟩
  exact ⟨Finite.of_surjective f hf,by simpa using Nat.card_le_card_of_surjective f hf⟩

noncomputable def real : BSDTwistParity.Place := placeEquiv.symm none
noncomputable def two : BSDTwistParity.Place := placeEquiv.symm (some ⟨2,Nat.prime_two⟩)
noncomputable def weight (v : BSDTwistParity.Place) : ℕ :=
  2 + (if v = two then 1 else 0) - (if v = real then 1 else 0)

theorem bound (v : BSDTwistParity.Place) : Nat.card (Sq (Completion v)) ≤ 2^weight v := by
  rcases v with i|p
  · have hi : i.IsReal := Subsingleton.elim Rat.infinitePlace i ▸ Rat.isReal_infinitePlace
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hi
    let : Finite (BSDQuadraticCharacters.SquareClasses ℝ) := real_upper.1
    have hw : weight (.inl i) = 1 := by
      have hr : Sum.inl i = real := placeEquiv.injective (by rw [real,placeEquiv.apply_symm_apply]; rfl)
      have ht : Sum.inl i ≠ two := by
        intro h
        have he := congrArg placeEquiv h
        rw [two,placeEquiv.apply_symm_apply] at he
        contradiction
      rw [weight,if_neg ht,if_pos hr]
    rw [hw,pow_one]
    exact (BSDSquareBound.transfer e).trans real_upper.2
  · let q := Rat.HeightOneSpectrum.primesEquiv p
    let : Fact q.val.Prime := ⟨q.property⟩
    let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
    have hr : Sum.inr p ≠ real := by
      intro h
      have he := congrArg placeEquiv h
      rw [real,placeEquiv.apply_symm_apply] at he
      contradiction
    have ht : Sum.inr p = two ↔ q.val = 2 := by
      rw [two,← placeEquiv.injective.eq_iff,placeEquiv.apply_symm_apply]
      exact Option.some.injEq q ⟨2,Nat.prime_two⟩ |>.to_iff.trans Subtype.ext_iff
    rw [weight,if_neg hr,tsub_zero]
    by_cases h : q.val = 2
    · rw [if_pos (ht.mpr h)]
      have aux {K : Type} [Field K] {n : ℕ} [Fact n.Prime] (j : K ≃+* ℚ_[n]) (hn : n = 2) :
          Nat.card (Sq K) ≤ 8 := by
        subst n
        let : Finite (BSDQuadraticCharacters.SquareClasses D) := two_upper.1
        exact (BSDSquareBound.transfer j).trans two_upper.2
      exact aux e h
    rw [if_neg (mt ht.mp h)]
    let : CharZero (Completion (.inr p)) := charZero_of_injective_ringHom (completionMap (.inr p)).injective
    exact (BSDSquareBound.padic h e (Completion (.inr p))).2

theorem total (T : Finset BSDTwistParity.Place) (hr : real ∈ T) (ht : two ∈ T) :
    ∑ v ∈ T, weight v = 2*T.card := by
  have he (v : BSDTwistParity.Place) : weight v + (if v = real then 1 else 0) =
      2 + (if v = two then 1 else 0) := by unfold weight; split_ifs <;> omega
  have hu := Finset.sum_congr (s₁ := T) rfl (fun v _ => he v)
  simp [Finset.sum_add_distrib,hr,ht] at hu
  omega

variable (E : Affine ℚ) [E.IsElliptic] {a b c : ℚ} (hE : E = model a b c) (hab : a ≠ b)
include hE hab in
theorem dimension (v : BSDTwistParity.Place) :
    finrank F (H1 (localCurve E v)) ≤ 2*weight v := by
  let := finiteDimensional_cohomology E v
  let e := BSDSplitDescent.equiv (localCurve E v) (BSDSplitGlobal.mapped E hE v)
    ((completionMap v).injective.ne hab)
  have hc := Nat.card_congr e.toEquiv
  rw [Nat.card_prod,Module.natCard_eq_pow_finrank (K := F) (V := H1 (localCurve E v)),Nat.card_zmod] at hc
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  rw [hc,two_mul,pow_add]
  exact Nat.mul_le_mul (bound v) (bound v)

include hE hab in
theorem dimension_sum (T : Finset BSDTwistParity.Place) (hr : real ∈ T) (ht : two ∈ T) :
    finrank F (∀ v : T, H1 (localCurve E v.val)) ≤ 4*T.card := by
  let (v : T) := finiteDimensional_cohomology E v.val
  rw [Module.finrank_pi_fintype]
  refine (Finset.sum_le_sum (fun v _ => dimension E hE hab v.val)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_coe_sort T weight,total T hr ht]
  omega

end BSDSplitDimension
#print axioms BSDSplitDimension.dimension_sum
