import PhaseThreeKernelSwaps
import Mathlib.Probability.Distributions.Uniform

/-! Independent donor choices, with upper tails for the number of choices
landing in a prescribed neighborhood. -/

namespace MolloyReed

open MeasureTheory DenseColoring

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Independently choose one uniform donor from each nonempty list. -/
noncomputable def uniformDonorMeasure (lists : I → Finset V) (hNonempty : ∀ i, (lists i).Nonempty)
    (i : I) : Measure V :=
  (PMF.uniformOfFinset (lists i) (hNonempty i)).toMeasure

instance uniformDonorMeasure_isProbabilityMeasure
    (lists : I → Finset V) (hNonempty : ∀ i, (lists i).Nonempty) (i : I) :
    IsProbabilityMeasure (uniformDonorMeasure lists hNonempty i) := by
  unfold uniformDonorMeasure
  infer_instance

omit [Fintype I] in
theorem measureReal_uniformDonorMeasure (lists : I → Finset V) (hNonempty : ∀ i, (lists i).Nonempty)
    (i : I) (S : Finset V) :
    (uniformDonorMeasure lists hNonempty i).real (S : Set V) =
      ((lists i ∩ S).card : ℝ) / ((lists i).card : ℝ) := by
  classical
  rw [uniformDonorMeasure, Measure.real,
    PMF.toMeasure_uniformOfFinset_apply (hNonempty i) (S : Set V) (Set.to_countable (S : Set V)).measurableSet,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  apply congrArg (fun n : ℕ => (n : ℝ) / ((lists i).card : ℝ))
  apply congrArg Finset.card
  ext v
  simp

/-- Count selected donors in a test set, with multiplicities. -/
def donorHitCount (choices : I → V) (S : Finset V) : ℕ :=
  (Finset.univ.filter fun i => choices i ∈ S).card

/-- If no vertex can occur in more than `frequency` lists, then the
independent donor count in a prescribed set has an exponential upper tail. -/
theorem measureReal_donorHitCount_ge_le (lists : I → Finset V) (hNonempty : ∀ i, (lists i).Nonempty)
    (S : Finset V) (lower frequency : ℕ) (hLower : 0 < lower)
    (hSize : ∀ i, lower ≤ (lists i).card)
    (hFrequency : ∀ v ∈ S, (Finset.univ.filter fun i => v ∈ lists i).card ≤ frequency)
    (t : ℝ) :
    (Measure.pi (uniformDonorMeasure lists hNonempty)).real
      {choices | t ≤ (donorHitCount choices S : ℝ)} ≤
        Real.exp ((Real.exp 1 - 1) * (((S.card : ℝ) * frequency) / lower) - t) := by
  classical
  let μ := uniformDonorMeasure lists hNonempty
  let score (_ : I) (v : V) : ℝ := if v ∈ S then 1 else 0
  have hScore (i : I) : ∀ᵐ v ∂μ i, 0 ≤ score i v ∧ score i v ≤ 1 :=
    Filter.Eventually.of_forall fun v => by by_cases h : v ∈ S <;> simp [score, h]
  have hCount : (∑ i : I, (lists i ∩ S).card) ≤ S.card * frequency := by
    have hRow (i : I) : (lists i ∩ S).card = ∑ v ∈ S, if v ∈ lists i then 1 else 0 := by
      rw [Finset.sum_boole]
      congr 1
      ext v
      simp [and_comm]
    simp_rw [hRow]
    rw [Finset.sum_comm]
    simp only [Finset.sum_boole]
    calc
      _ ≤ ∑ _ ∈ S, frequency := Finset.sum_le_sum hFrequency
      _ = _ := by simp [Nat.mul_comm]
  have hMean (i : I) : (∫ v, score i v ∂μ i) ≤ ((lists i ∩ S).card : ℝ) / (lower : ℝ) := by
    have hIndicator : score i = (S : Set V).indicator (1 : V → ℝ) := by
      funext v
      simp [score, Set.indicator_apply]
    rw [hIndicator, integral_indicator_one (Set.to_countable (S : Set V)).measurableSet,
      measureReal_uniformDonorMeasure]
    exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hLower) (Nat.cast_le.mpr (hSize i))
  have hMeanSum : (∑ i, ∫ v, score i v ∂μ i) ≤ ((S.card : ℝ) * frequency) / lower := by
    calc
      _ ≤ ∑ i, ((lists i ∩ S).card : ℝ) / (lower : ℝ) := Finset.sum_le_sum fun i _ => hMean i
      _ ≤ _ := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hCount) (by positivity)
  have hEq (x : I → V) : (∑ i, score i (x i)) = (donorHitCount x S : ℝ) := by
    simp only [score, Finset.sum_boole, donorHitCount]
  simpa only [hEq, div_one] using
    measureReal_pi_sum_ge_le_of_bounded μ score 1 (((S.card : ℝ) * frequency) / lower) t
      one_pos hScore hMeanSum

omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- The neighborhood test reads only lists meeting that neighborhood. -/
theorem donorHitCount_dependsOn (lists : I → Finset V) (S : Finset V)
    (choices choices' : I → V)
    (hMem : ∀ i, choices i ∈ lists i) (hMem' : ∀ i, choices' i ∈ lists i)
    (hAgree : ∀ i, (lists i ∩ S).Nonempty → choices i = choices' i) :
    donorHitCount choices S = donorHitCount choices' S := by
  unfold donorHitCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rw [← hAgree i ⟨choices i, Finset.mem_inter.mpr ⟨hMem i, h⟩⟩]
    exact h
  · intro h
    rw [hAgree i ⟨choices' i, Finset.mem_inter.mpr ⟨hMem' i, h⟩⟩]
    exact h

omit [Fintype I] [DecidableEq V] in
/-- A uniform donor choice stays in its list almost surely. -/
theorem ae_uniformDonorMeasure_mem (lists : I → Finset V) (hNonempty : ∀ i, (lists i).Nonempty)
    (i : I) : ∀ᵐ v ∂uniformDonorMeasure lists hNonempty i, v ∈ lists i := by
  classical
  rw [ae_iff, uniformDonorMeasure, PMF.toMeasure_apply_eq_zero_iff
    (PMF.uniformOfFinset (lists i) (hNonempty i)) (Set.to_countable _).measurableSet]
  exact Set.disjoint_left.mpr (fun v hSupport hv =>
    hv ((PMF.mem_support_uniformOfFinset_iff (hNonempty i) v).mp hSupport))

/-- Prescribing distinct donor coordinates costs at most the reciprocal
square of the minimum list size. -/
theorem measureReal_two_uniformDonorChoices_le [DecidableEq I] (lists : I → Finset V)
    (hNonempty : ∀ i, (lists i).Nonempty) (lower : ℕ) (hLower : 0 < lower)
    (hSize : ∀ i, lower ≤ (lists i).card) (i j : I) (hNe : i ≠ j) (a b : V) :
    (Measure.pi (uniformDonorMeasure lists hNonempty)).real {s | s i = a ∧ s j = b} ≤
      (1 / (lower : ℝ)) ^ 2 := by
  classical
  let μ := uniformDonorMeasure lists hNonempty
  let sites (k : I) : Set V := if k = i then {a} else if k = j then {b} else Set.univ
  have hEvent : {s : I → V | s i = a ∧ s j = b} = Set.univ.pi sites := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hs k
      by_cases hi : k = i
      · subst k
        simp [sites, hs.1]
      · by_cases hj : k = j
        · subst k
          simp [sites, Ne.symm hNe, hs.2]
        · simp [sites, hi, hj]
    · intro hs
      exact ⟨by simpa [sites] using hs i, by simpa [sites, Ne.symm hNe] using hs j⟩
  rw [hEvent, Measure.real, Measure.pi_pi]
  change (∏ k, μ k (sites k)).toReal ≤ _
  have hProd : (∏ k, μ k (sites k)) = μ i {a} * μ j {b} := by
    rw [← Finset.prod_subset (s₁ := ({i, j} : Finset I)) (f := fun k => μ k (sites k)) (Finset.subset_univ _)
      (fun k _ h => by
        have hki : k ≠ i := fun he => h (Finset.mem_insert.mpr (Or.inl he))
        have hkj : k ≠ j := fun he => h (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he)))
        simp [sites, hki, hkj])]
    simp [sites, hNe, Ne.symm hNe]
  have hSingle (k : I) (c : V) : (μ k).real {c} ≤ 1 / (lower : ℝ) := by
    have h := measureReal_uniformDonorMeasure lists hNonempty k {c}
    simp only [Finset.coe_singleton] at h
    rw [h]
    have hCard : (lists k ∩ {c}).card ≤ 1 := by
      simpa only [Finset.card_singleton] using
        Finset.card_le_card (Finset.inter_subset_right : lists k ∩ {c} ⊆ {c})
    calc
      _ ≤ 1 / ((lists k).card : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
      _ ≤ _ := one_div_le_one_div_of_le (Nat.cast_pos.mpr hLower) (Nat.cast_le.mpr (hSize k))
  rw [hProd, ENNReal.toReal_mul, pow_two]
  exact mul_le_mul (hSingle i a) (hSingle j b) measureReal_nonneg (by positivity)

open scoped Classical in
/-- Choose donors avoiding every forbidden pair and every neighborhood
overload, provided their probability bounds fit the per-coordinate
asymmetric local-lemma budget. -/
theorem exists_donorChoices_avoiding_pairs_and_overloads
    [DecidableEq I] {N : Type*} [Fintype N]
    (lists : I → Finset V) (hNonempty : ∀ i, (lists i).Nonempty)
    (lower : ℕ) (hLower : 0 < lower) (hSize : ∀ i, lower ≤ (lists i).card)
    (forbidden : Finset ((I × V) × (I × V))) (hDiff : ∀ p ∈ forbidden, p.1.1 ≠ p.2.1)
    (neighborhood : N → Finset V) (limit : N → ℝ) (frequency : ℕ)
    (hFrequency : ∀ n v, v ∈ neighborhood n → (Finset.univ.filter fun i => v ∈ lists i).card ≤ frequency)
    (pairWeight : ℝ) (neighborhoodWeight : N → ℝ)
    (hPairWeight : 0 ≤ pairWeight) (hPairHalf : pairWeight ≤ 1 / 2)
    (hNeighborhoodWeight : ∀ n, 0 ≤ neighborhoodWeight n)
    (hNeighborhoodHalf : ∀ n, neighborhoodWeight n ≤ 1 / 2)
    (load : ℝ)
    (hLoad : ∀ k : I,
      (∑ p : forbidden, if k = p.val.1.1 ∨ k = p.val.2.1 then pairWeight else 0) +
        (∑ n : N, if (lists k ∩ neighborhood n).Nonempty then neighborhoodWeight n else 0) ≤ load)
    (hPairBound : (1 / (lower : ℝ)) ^ 2 ≤ pairWeight * Real.exp (-4 * load))
    (hNeighborhoodBound : ∀ n,
      Real.exp ((Real.exp 1 - 1) * ((((neighborhood n).card : ℝ) * frequency) / lower) - limit n) ≤
        neighborhoodWeight n * Real.exp (-2 *
          ((Finset.univ.filter fun i => (lists i ∩ neighborhood n).Nonempty).card : ℝ) * load)) :
    ∃ choices : I → V, (∀ i, choices i ∈ lists i) ∧
      (∀ p ∈ forbidden, choices p.1.1 = p.1.2 → choices p.2.1 ≠ p.2.2) ∧
      ∀ n, (donorHitCount choices (neighborhood n) : ℝ) < limit n := by
  classical
  let μ := uniformDonorMeasure lists hNonempty
  let events := Sum (↥forbidden) N
  let pairBad (p : ↥forbidden) : Set (I → V) := {s | s p.val.1.1 = p.val.1.2 ∧ s p.val.2.1 = p.val.2.2}
  let inBoth (n : N) (s : I → V) := (Finset.univ.filter fun i => s i ∈ lists i ∩ neighborhood n).card
  let neighborhoodBad (n : N) : Set (I → V) := {s | limit n ≤ (inBoth n s : ℝ)}
  let A : events → Set (I → V) := Sum.elim pairBad neighborhoodBad
  let pairReads (p : ↥forbidden) : Finset I := {p.val.1.1, p.val.2.1}
  let neighborhoodReads (n : N) : Finset I := Finset.univ.filter fun i => (lists i ∩ neighborhood n).Nonempty
  let support : events → Finset I := Sum.elim pairReads neighborhoodReads
  let weight : events → ℝ := Sum.elim (fun _ => pairWeight) neighborhoodWeight
  have hLocal (e : events) : DependsOn (fun s => s ∈ A e) (support e : Set I) := by
    intro left right agree
    cases e with
    | inl p =>
      change (left p.val.1.1 = p.val.1.2 ∧ left p.val.2.1 = p.val.2.2) =
        (right p.val.1.1 = p.val.1.2 ∧ right p.val.2.1 = p.val.2.2)
      rw [agree _ (by simp only [support, Sum.elim_inl, pairReads, Finset.coe_insert, Set.mem_insert_iff,
        true_or]), agree _ (by simp [support, pairReads])]
    | inr n =>
      have hCount : inBoth n left = inBoth n right := by
        apply congrArg Finset.card
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : (lists k ∩ neighborhood n).Nonempty
        · rw [agree k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
        · exact ⟨fun hl => (h ⟨left k, hl⟩).elim, fun hr => (h ⟨right k, hr⟩).elim⟩
      exact congrArg (fun z : ℕ => limit n ≤ (z : ℝ)) hCount
  have hWeights (e : events) : 0 ≤ weight e ∧ weight e ≤ 1 / 2 := by
    cases e with
    | inl p => exact ⟨hPairWeight, hPairHalf⟩
    | inr n => exact ⟨hNeighborhoodWeight n, hNeighborhoodHalf n⟩
  have hReads (k : I) : (∑ e : events, if k ∈ support e then weight e else 0) ≤ load := by
    rw [Fintype.sum_sum_type]
    simpa only [support, weight, Sum.elim_inl, Sum.elim_inr, pairReads, neighborhoodReads,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] using hLoad k
  have hSmall (e : events) : (Measure.pi μ).real (A e) ≤
      weight e * Real.exp (-2 * ((support e).card : ℝ) * load) := by
    cases e with
    | inl p =>
      have hNe := hDiff p.val p.property
      have hCard : (pairReads p).card = 2 := by simp [pairReads, hNe]
      change (Measure.pi μ).real (pairBad p) ≤ pairWeight * Real.exp (-2 * ((pairReads p).card : ℝ) * load)
      rw [show (-2 : ℝ) * ((pairReads p).card : ℝ) * load = -4 * load by rw [hCard]; norm_num]
      exact (measureReal_two_uniformDonorChoices_le lists hNonempty lower hLower hSize
        p.val.1.1 p.val.2.1 hNe p.val.1.2 p.val.2.2).trans hPairBound
    | inr n =>
      have hSub : neighborhoodBad n ⊆ {s | limit n ≤ (donorHitCount s (neighborhood n) : ℝ)} := by
        intro s hs
        have hCount : inBoth n s ≤ donorHitCount s (neighborhood n) :=
          Finset.card_le_card fun k hk =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp (Finset.mem_filter.mp hk).2).2⟩
        exact (show limit n ≤ (inBoth n s : ℝ) from hs).trans (Nat.cast_le.mpr hCount)
      exact ((measureReal_mono hSub (measure_ne_top _ _)).trans
        (measureReal_donorHitCount_ge_le lists hNonempty (neighborhood n) lower frequency
          hLower hSize (hFrequency n) (limit n))).trans (hNeighborhoodBound n)
  have hValid : ∀ᵐ s ∂Measure.pi μ, ∀ i, s i ∈ lists i :=
    Filter.eventually_all.mpr fun i => Measure.tendsto_eval_ae_ae.eventually
      (ae_uniformDonorMeasure_mem lists hNonempty i)
  obtain ⟨choices, hChoices, hAvoid⟩ := exists_avoid_pi_of_bounded_coordinate_load μ A support hLocal weight
    (fun e => (hWeights e).1) (fun e => (hWeights e).2) load hReads hSmall _ hValid
  refine ⟨choices, hChoices, fun p hp h₁ h₂ => hAvoid (.inl ⟨p, hp⟩) ⟨h₁, h₂⟩, fun n => ?_⟩
  have hCountEq : inBoth n choices = donorHitCount choices (neighborhood n) := by
    apply congrArg Finset.card
    ext k
    simp [hChoices k]
  rw [← hCountEq]
  exact lt_of_not_ge (hAvoid (.inr n))

end MolloyReed
