import SparsificationProbability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset

/-! A bound on simultaneous occupancy of specified bins by independent
trials. Each trial can hit at most one bin and may hit none. This is the
upper-orthant inequality for nonempty bins in Dubhashi and Ranjan's
*Balls and Bins: A Study in Negative Dependence*. -/

namespace MolloyReed.Occupancy

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {R B P : Type*}

/-- Every bin in `bins` is hit by a row in `rows`. -/
def allHit (hit : R → P → Option B) (rows : Finset R) (bins : Finset B) : Set (R → P) :=
  {x | ∀ b ∈ bins, ∃ r ∈ rows, hit r (x r) = some b}

private def rowHit (hit : R → P → Option B) (r : R) (b : B) : Set (R → P) :=
  {x | hit r (x r) = some b}

private def rowMiss (hit : R → P → Option B) (r : R) (bins : Finset B) : Set (R → P) :=
  {x | ∀ b ∈ bins, hit r (x r) ≠ some b}

private theorem allHit_insert [DecidableEq R] [DecidableEq B] (hit : R → P → Option B)
    (r : R) (rows : Finset R) (bins : Finset B) :
    allHit hit (insert r rows) bins = (rowMiss hit r bins ∩ allHit hit rows bins) ∪
      ⋃ b ∈ bins, rowHit hit r b ∩ allHit hit rows (bins.erase b) := by
  ext x
  constructor
  · intro hx
    by_cases h : ∃ b ∈ bins, hit r (x r) = some b
    · obtain ⟨b, hb, hHit⟩ := h
      refine Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, hHit, ?_⟩⟩)
      intro a ha
      obtain ⟨v, hv, hVal⟩ := hx a (Finset.erase_subset _ _ ha)
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ((Finset.mem_erase.mp ha).1 (Option.some.inj (hVal.symm.trans hHit))).elim
      · exact ⟨v, hv, hVal⟩
    · refine Or.inl ⟨fun b hb hc => h ⟨b, hb, hc⟩, ?_⟩
      intro b hb
      obtain ⟨v, hv, hVal⟩ := hx b hb
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (h ⟨b, hb, hVal⟩).elim
      · exact ⟨v, hv, hVal⟩
  · rintro (⟨_, hx⟩ | hx)
    · intro b hb
      obtain ⟨v, hv, hVal⟩ := hx b hb
      exact ⟨v, Finset.mem_insert_of_mem hv, hVal⟩
    · obtain ⟨b, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨_, hHit, hRest⟩ := Set.mem_iUnion.mp hx
      intro a ha
      by_cases hab : a = b
      · subst a
        exact ⟨r, Finset.mem_insert_self _ _, hHit⟩
      · obtain ⟨v, hv, hVal⟩ := hRest a (Finset.mem_erase.mpr ⟨hab, ha⟩)
        exact ⟨v, Finset.mem_insert_of_mem hv, hVal⟩

private theorem prod_add_lower [DecidableEq B] (bins : Finset B) (q z : B → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hz : ∀ b, 0 ≤ z b) :
    (∏ b ∈ bins, q b) + ∑ b ∈ bins, z b * ∏ a ∈ bins.erase b, q a ≤
      ∏ b ∈ bins, (q b + z b) := by
  induction bins using Finset.induction_on with
  | empty => simp
  | @insert b bins hb ih =>
    have hTail : (∑ a ∈ bins, z a * ∏ j ∈ (insert b bins).erase a, q j) =
        q b * ∑ a ∈ bins, z a * ∏ j ∈ bins.erase a, q j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have hba : b ≠ a := by
        intro heq
        subst a
        exact hb ha
      rw [Finset.erase_insert_of_ne hba,
        Finset.prod_insert (fun h => hb (Finset.mem_erase.mp h).2)]
      ring
    rw [Finset.sum_insert hb, Finset.erase_insert hb, hTail,
      Finset.prod_insert hb, Finset.prod_insert hb]
    have hProd : (∏ a ∈ bins, q a) ≤ ∏ a ∈ bins, (q a + z a) :=
      Finset.prod_le_prod (fun a _ => hq a) (fun a _ => le_add_of_nonneg_right (hz a))
    have h := add_le_add (mul_le_mul_of_nonneg_left ih (hq b))
      (mul_le_mul_of_nonneg_left hProd (hz b))
    linarith only [h, add_mul (q b) (z b) (∏ a ∈ bins, (q a + z a)),
      mul_add (q b) (∏ a ∈ bins, q a) (∑ a ∈ bins, z a * ∏ j ∈ bins.erase a, q j)]

section Measure

variable [Fintype R] [Finite P] [MeasurableSpace P] [MeasurableSingletonClass P]
variable (law : R → Measure P) [∀ r, IsProbabilityMeasure (law r)]

private theorem measureReal_row_inter [DecidableEq R] (hit : R → P → Option B)
    (r : R) (rows : Finset R) (hr : r ∉ rows) (bins : Finset B) (A : Set P) :
    (Measure.pi law).real (((fun x => x r) ⁻¹' A) ∩ allHit hit rows bins) =
      (Measure.pi law).real ((fun x => x r) ⁻¹' A) * (Measure.pi law).real (allHit hit rows bins) := by
  let X (i : R) (x : R → P) := x i
  have hX : iIndepFun X (Measure.pi law) := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hA : DependsOn (fun x : R → P => x r ∈ A) ({r} : Set R) := by
    intro x y hxy
    change (x r ∈ A) = (y r ∈ A)
    rw [hxy r (Set.mem_singleton r)]
  have hBins : DependsOn (fun x => x ∈ allHit hit rows bins) (rows : Set R) := by
    intro x y hxy
    apply propext
    constructor <;> intro h b hb <;> obtain ⟨v, hv, hVal⟩ := h b hb
    · exact ⟨v, hv, (congrArg (hit v) (hxy v hv)).symm.trans hVal⟩
    · exact ⟨v, hv, (congrArg (hit v) (hxy v hv)).trans hVal⟩
  have hInd : IndepSet ((fun x => x r) ⁻¹' A) (allHit hit rows bins) (Measure.pi law) := by
    exact Sparsification.indepSet_of_dependsOn X hX (fun i => measurable_pi_apply i)
      {r} rows (Finset.disjoint_singleton_left.mpr hr) ((fun x => x r) ⁻¹' A)
      (allHit hit rows bins) (by simpa using hA) hBins
  simp only [Measure.real, hInd.measure_inter_eq_mul, ENNReal.toReal_mul]

private theorem measureReal_allHit_insert [DecidableEq R] [DecidableEq B]
    (hit : R → P → Option B) (r : R) (rows : Finset R) (hr : r ∉ rows) (bins : Finset B) :
    (Measure.pi law).real (allHit hit (insert r rows) bins) =
      (1 - ∑ b ∈ bins, (Measure.pi law).real (rowHit hit r b)) *
          (Measure.pi law).real (allHit hit rows bins) +
        ∑ b ∈ bins, (Measure.pi law).real (rowHit hit r b) *
          (Measure.pi law).real (allHit hit rows (bins.erase b)) := by
  let m := Measure.pi law
  let hits (b : B) := rowHit hit r b
  let rest (b : B) := allHit hit rows (bins.erase b)
  have hPair : (bins : Set B).PairwiseDisjoint hits := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun x ha hb => hab (Option.some.inj (ha.symm.trans hb))
  have hPairInter : (bins : Set B).PairwiseDisjoint (fun b => hits b ∩ rest b) := by
    intro a ha b hb hne
    exact (hPair ha hb hne).mono Set.inter_subset_left Set.inter_subset_left
  have hNoHit : rowMiss hit r bins = (⋃ b ∈ bins, hits b)ᶜ := by
    ext x
    simp [rowMiss, hits, rowHit]
  have hSep : Disjoint (rowMiss hit r bins ∩ allHit hit rows bins)
      (⋃ b ∈ bins, hits b ∩ rest b) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨b, hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hb, hHit, _⟩ := Set.mem_iUnion.mp hy
    exact hx.1 b hb hHit
  have hMiss : m.real (rowMiss hit r bins) = 1 - ∑ b ∈ bins, m.real (hits b) := by
    rw [hNoHit, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
      measureReal_biUnion_finset hPair (fun _ _ => (Set.to_countable _).measurableSet)]
  have hMissInter : m.real (rowMiss hit r bins ∩ allHit hit rows bins) =
      m.real (rowMiss hit r bins) * m.real (allHit hit rows bins) :=
    measureReal_row_inter law hit r rows hr bins {p | ∀ b ∈ bins, hit r p ≠ some b}
  have hHitInter (b : B) : m.real (hits b ∩ rest b) = m.real (hits b) * m.real (rest b) :=
    measureReal_row_inter law hit r rows hr (bins.erase b) {p | hit r p = some b}
  rw [allHit_insert, measureReal_union hSep (Set.to_countable _).measurableSet
      (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_biUnion_finset hPairInter (fun _ _ => (Set.to_countable _).measurableSet),
    hMissInter, hMiss]
  simp only [hHitInter, hits, rest, m]

/-- The probability of hitting every specified bin is bounded by the
product of the probabilities of hitting those bins individually. -/
theorem measureReal_allHit_le_prod (hit : R → P → Option B) (rows : Finset R) (bins : Finset B) :
    (Measure.pi law).real (allHit hit rows bins) ≤
      ∏ b ∈ bins, (Measure.pi law).real (allHit hit rows {b}) := by
  classical
  let m := Measure.pi law
  induction rows using Finset.induction_on generalizing bins with
  | empty =>
    by_cases h : bins.Nonempty
    · obtain ⟨b, hb⟩ := h
      have hNone : allHit hit ∅ bins = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        obtain ⟨v, hv, _⟩ := hx b hb
        exact Finset.notMem_empty _ hv
      rw [hNone, measureReal_empty]
      exact Finset.prod_nonneg fun _ _ => measureReal_nonneg
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp [allHit]
  | @insert r rows hr ih =>
    let p (b : B) := m.real (rowHit hit r b)
    let q (b : B) := m.real (allHit hit rows {b})
    have hp (b : B) : 0 ≤ p b := measureReal_nonneg
    have hq (b : B) : 0 ≤ q b := measureReal_nonneg
    have hq₁ (b : B) : q b ≤ 1 := measureReal_le_one
    have hWeights : ∑ b ∈ bins, p b ≤ 1 := by
      have hPair : (bins : Set B).PairwiseDisjoint (rowHit hit r) := by
        intro a _ b _ hab
        exact Set.disjoint_left.mpr fun x ha hb => hab (Option.some.inj (ha.symm.trans hb))
      change (∑ b ∈ bins, m.real (rowHit hit r b)) ≤ 1
      rw [← measureReal_biUnion_finset hPair (fun _ _ => (Set.to_countable _).measurableSet)]
      exact measureReal_le_one
    have hEmpty : allHit hit rows ∅ = Set.univ := by ext x; simp [allHit]
    have hUpdate (b : B) : m.real (allHit hit (insert r rows) {b}) = q b + p b * (1 - q b) := by
      have h := measureReal_allHit_insert law hit r rows hr ({b} : Finset B)
      simp only [Finset.sum_singleton, Finset.erase_singleton, hEmpty, probReal_univ, mul_one] at h
      change m.real (allHit hit (insert r rows) {b}) = (1 - p b) * q b + p b at h
      rw [h]
      ring
    rw [measureReal_allHit_insert law hit r rows hr bins]
    change (1 - ∑ b ∈ bins, p b) * m.real (allHit hit rows bins) +
      ∑ b ∈ bins, p b * m.real (allHit hit rows (bins.erase b)) ≤ _
    have hBound := add_le_add (mul_le_mul_of_nonneg_left (ih bins) (sub_nonneg.mpr hWeights))
      (Finset.sum_le_sum fun b (_ : b ∈ bins) =>
        mul_le_mul_of_nonneg_left (ih (bins.erase b)) (hp b))
    refine hBound.trans ?_
    change (1 - ∑ b ∈ bins, p b) * (∏ b ∈ bins, q b) +
      ∑ b ∈ bins, p b * (∏ a ∈ bins.erase b, q a) ≤ _
    have hExpansion : (1 - ∑ b ∈ bins, p b) * (∏ b ∈ bins, q b) +
          ∑ b ∈ bins, p b * (∏ a ∈ bins.erase b, q a) =
        (∏ b ∈ bins, q b) + ∑ b ∈ bins, (p b * (1 - q b)) * ∏ a ∈ bins.erase b, q a := by
      have hTerm (b : B) (hb : b ∈ bins) :
          (p b * (1 - q b)) * (∏ a ∈ bins.erase b, q a) =
            p b * (∏ a ∈ bins.erase b, q a) - p b * ∏ a ∈ bins, q a := by
        rw [← Finset.prod_erase_mul _ _ hb]
        ring
      rw [Finset.sum_congr rfl hTerm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hExpansion]
    simp_rw [show ∀ b, (Measure.pi law).real (allHit hit (insert r rows) {b}) =
      q b + p b * (1 - q b) from hUpdate]
    exact prod_add_lower bins q (fun b => p b * (1 - q b)) hq
      (fun b => mul_nonneg (hp b) (sub_nonneg.mpr (hq₁ b)))

end Measure

private theorem one_third_le_avoid_pow (k d : ℕ) (hk : k ≤ d) :
    (1 / 3 : ℝ) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ k := by
  have hDen : 0 < (d : ℝ) + 1 := by positivity
  have hOne : 1 / ((d : ℝ) + 1) ≤ 1 := by
    apply (div_le_iff₀ hDen).mpr
    linarith [Nat.cast_nonneg (α := ℝ) d]
  refine le_trans ?_ (pow_le_pow_of_le_one (sub_nonneg.mpr hOne)
    (sub_le_self _ (by positivity)) hk)
  cases d with
  | zero => norm_num
  | succ d =>
    let x : ℝ := (d.succ : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    change (1 / 3 : ℝ) ≤ (1 - 1 / (x + 1)) ^ d.succ
    have hRecip : 1 - 1 / (x + 1) = 1 / (1 + 1 / x) := by
      have hPlus : x + 1 ≠ 0 := by positivity
      have hUnit : 1 + 1 / x ≠ 0 := by positivity
      field_simp
      ring
    have hExp : (1 + 1 / x) ^ d.succ ≤ Real.exp 1 := by
      calc
        (1 + 1 / x) ^ d.succ ≤ (Real.exp (1 / x)) ^ d.succ :=
          pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp (1 / x)) _
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div, div_self hx.ne']
    rw [hRecip, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (hExp.trans Real.exp_one_lt_three.le)

section Uniform

variable [Fintype R] [Fintype P] [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- Probability law for independent uniform colors at the rows. -/
noncomputable def uniformRows (R P : Type*) [Fintype R] [Fintype P] [Nonempty P]
    [MeasurableSpace P] : Measure (R → P) :=
  Measure.pi (fun _ : R => (PMF.uniformOfFintype P).toMeasure)

instance isProbabilityMeasure_uniformRows : IsProbabilityMeasure (uniformRows R P) := by
  unfold uniformRows
  infer_instance

/-- A row can block a bin when eligible and assigned that bin's color.
For distinct bin colors and a palette larger than every bin's eligible
neighborhood, the probability all designated bins are blocked decays
as the number of bins grows. -/
theorem measureReal_all_blocked_le (rows : Finset R) (bins : Finset B) (color : B → P)
    (eligible : R → B → Prop) [∀ r b, Decidable (eligible r b)]
    (uniqueColor : Set.InjOn color (bins : Set B)) (d : ℕ)
    (degreeBound : ∀ b ∈ bins, (rows.filter fun r => eligible r b).card ≤ d)
    (palette : d < Fintype.card P) :
    (uniformRows R P).real {x | ∀ b ∈ bins, ∃ r ∈ rows, eligible r b ∧ x r = color b} ≤
      (2 / 3 : ℝ) ^ bins.card := by
  classical
  let hit (r : R) (p : P) : Option B :=
    if h : ∃ b ∈ bins, eligible r b ∧ p = color b then some (Classical.choose h) else none
  have hHit (b : B) (hb : b ∈ bins) (r : R) (p : P) :
      hit r p = some b ↔ eligible r b ∧ p = color b := by
    constructor
    · intro hResult
      by_cases h : ∃ b ∈ bins, eligible r b ∧ p = color b
      · change (if h : ∃ b ∈ bins, eligible r b ∧ p = color b then
          some (Classical.choose h) else none) = some b at hResult
        rw [dif_pos h, Option.some.injEq] at hResult
        have hSpec := (Classical.choose_spec h).2
        rwa [hResult] at hSpec
      · simp [hit, h] at hResult
    · rintro ⟨hr, hColor⟩
      have h : ∃ b ∈ bins, eligible r b ∧ p = color b := ⟨b, hb, hr, hColor⟩
      have hSpec := Classical.choose_spec h
      have hEq := uniqueColor hSpec.1 hb (hSpec.2.2.symm.trans hColor)
      change (if h : ∃ b ∈ bins, eligible r b ∧ p = color b then
        some (Classical.choose h) else none) = some b
      rw [dif_pos h, hEq]
  have hEvent : {x | ∀ b ∈ bins, ∃ r ∈ rows, eligible r b ∧ x r = color b} =
      allHit hit rows bins := by
    ext x
    exact ⟨fun h b hb => by
      obtain ⟨r, hr, hy⟩ := h b hb
      exact ⟨r, hr, (hHit b hb r (x r)).mpr hy⟩, fun h b hb => by
      obtain ⟨r, hr, hy⟩ := h b hb
      exact ⟨r, hr, (hHit b hb r (x r)).mp hy⟩⟩
  have hIndividual (b : B) (hb : b ∈ bins) :
      (uniformRows R P).real (allHit hit rows {b}) ≤ (2 / 3 : ℝ) := by
    let neighbors := rows.filter fun r => eligible r b
    let m := uniformRows R P
    have hEventMiss : (allHit hit rows {b})ᶜ =
        (neighbors : Set R).pi (fun _ => ({color b} : Set P)ᶜ) := by
      ext x
      simp only [Set.mem_compl_iff, allHit, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq,
        Set.mem_pi, Set.mem_singleton_iff, Finset.mem_coe, neighbors, Finset.mem_filter, hHit b hb]
      push Not
      exact ⟨fun h r hr => h r hr.1 hr.2,
        fun h r hr he => h r ⟨hr, he⟩⟩
    have hSingle : (PMF.uniformOfFintype P).toMeasure.real ({color b} : Set P) =
        1 / (Fintype.card P : ℝ) := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformOfFintype_apply]
      simp [one_div]
    have hMiss : m.real (allHit hit rows {b})ᶜ =
        (1 - 1 / (Fintype.card P : ℝ)) ^ neighbors.card := by
      rw [hEventMiss]
      change (Measure.pi (fun _ : R => (PMF.uniformOfFintype P).toMeasure)).real _ = _
      rw [Measure.real, Measure.pi_pi_finset, ENNReal.toReal_prod]
      change (∏ _ ∈ neighbors, (PMF.uniformOfFintype P).toMeasure.real ({color b} : Set P)ᶜ) = _
      simp only [probReal_compl_eq_one_sub (measurableSet_singleton _),
        hSingle, Finset.prod_const]
    have hDegree : neighbors.card ≤ d := degreeBound b hb
    have hK : neighbors.card ≤ Fintype.card P - 1 := by omega
    have hAvoid := one_third_le_avoid_pow neighbors.card (Fintype.card P - 1) hK
    have hCard : ((Fintype.card P - 1 : ℕ) : ℝ) + 1 = (Fintype.card P : ℝ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card P)), Nat.cast_one]
      ring
    rw [hCard] at hAvoid
    have hTotal := measureReal_add_measureReal_compl (μ := m)
      (Set.to_countable (allHit hit rows ({b} : Finset B))).measurableSet
    rw [probReal_univ, hMiss] at hTotal
    change m.real (allHit hit rows {b}) ≤ _
    linarith
  rw [hEvent]
  refine (measureReal_allHit_le_prod (fun _ : R => (PMF.uniformOfFintype P).toMeasure) hit rows bins).trans ?_
  calc
    (∏ b ∈ bins, (uniformRows R P).real (allHit hit rows {b})) ≤ ∏ _ ∈ bins, (2 / 3 : ℝ) :=
      Finset.prod_le_prod (fun _ _ => measureReal_nonneg) hIndividual
    _ = _ := by rw [Finset.prod_const]

/-- The probability that at least `k` of the bins are blocked, by a union
over subsets of exactly `k` bins. -/
theorem measureReal_many_blocked_le [DecidableEq P] (rows : Finset R) (bins : Finset B)
    (color : B → P) (eligible : R → B → Prop) [∀ r b, Decidable (eligible r b)]
    (uniqueColor : Set.InjOn color (bins : Set B)) (d k : ℕ)
    (degreeBound : ∀ b ∈ bins, (rows.filter fun r => eligible r b).card ≤ d)
    (palette : d < Fintype.card P) :
    (uniformRows R P).real
      {x | k ≤ (bins.filter fun b => ∃ r ∈ rows, eligible r b ∧ x r = color b).card} ≤
      (bins.card.choose k : ℝ) * (2 / 3 : ℝ) ^ k := by
  classical
  let event (s : Finset B) : Set (R → P) :=
    {x | ∀ b ∈ s, ∃ r ∈ rows, eligible r b ∧ x r = color b}
  have hSub : {x | k ≤ (bins.filter fun b => ∃ r ∈ rows, eligible r b ∧ x r = color b).card} ⊆
      ⋃ s ∈ bins.powersetCard k, event s := by
    intro x hx
    obtain ⟨s, hs, hCard⟩ := Finset.exists_subset_card_eq hx
    have hMem : s ∈ bins.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨hs.trans (Finset.filter_subset _ _), hCard⟩
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hMem, fun b hb => (Finset.mem_filter.mp (hs hb)).2⟩⟩
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ event).trans ?_
  calc
    (∑ s ∈ bins.powersetCard k, (uniformRows R P).real (event s)) ≤
        ∑ _ ∈ bins.powersetCard k, (2 / 3 : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hSubset, hCard⟩ := Finset.mem_powersetCard.mp hs
      rw [← hCard]
      exact measureReal_all_blocked_le rows s color eligible
        (uniqueColor.mono hSubset) d (fun b hb => degreeBound b (hSubset hb)) palette
    _ = _ := by simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

end Uniform

/-- A tail bound for distinct candidate colors blocked by uncolored
neighbors outside the exposed vertices. -/
theorem measureReal_many_candidates_blocked_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (maxDegree : ∀ v, G.degree v ≤ d)
    (c : V → Option (Fin (d + 1))) (outside candidates : Finset V)
    (color : V → Fin (d + 1)) (uniqueColor : Set.InjOn color (candidates : Set V)) (k : ℕ) :
    (uniformRows V (Fin (d + 1))).real {x | k ≤
      (candidates.filter fun v => ∃ w ∈ outside, (G.Adj v w ∧ c w = none) ∧ x w = color v).card} ≤
      (candidates.card.choose k : ℝ) * (2 / 3 : ℝ) ^ k := by
  apply measureReal_many_blocked_le outside candidates color
    (fun w v => G.Adj v w ∧ c w = none) uniqueColor d k
  · intro v _
    refine le_trans ?_ (maxDegree v)
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun w hw => (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hw).2.1
  · simp

end MolloyReed.Occupancy
