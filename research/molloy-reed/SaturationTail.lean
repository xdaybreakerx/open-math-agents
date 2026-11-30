import RejectSchedules
import Mathlib.Data.Nat.Choose.Bounds

/-! Count the witnesses for neighbors that have reached the cumulative
reject threshold. -/

namespace MolloyReed.Sparsification

open MeasureTheory SimpleGraph
open scoped BigOperators

/-- The probability factor per specified saturated center. -/
noncomputable def rejectWitnessCost (R critical : ℕ) : ℝ :=
  (1 / (1 - waitingDecayAt R)) ^ critical / (critical.factorial : ℝ)

theorem rejectWitnessCost_nonneg (R critical : ℕ) (hR : 0 < R) : 0 ≤ rejectWitnessCost R critical := by
  unfold rejectWitnessCost
  have := sub_pos.mpr (waitingDecayAt_lt_one hR)
  positivity

private theorem choose_mul_uniformPow_le (d k : ℕ) :
    (d.choose k : ℝ) * (1 / (d + 1 : ℝ)) ^ k ≤ 1 / (k.factorial : ℝ) := by
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  calc
    (d.choose k : ℝ) * (1 / (d + 1 : ℝ)) ^ k ≤
        (((d + 1 : ℝ) ^ k / (k.factorial : ℝ)) * (1 / (d + 1 : ℝ)) ^ k) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (Nat.choose_le_pow_div k d).trans ?_
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _) (by positivity)
    _ = _ := by
      rw [one_div_pow]
      field_simp

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every specified saturated center needs its own set of reject
witnesses. The sets for different centers are disjoint. -/
theorem measureReal_all_centers_saturated_le (R : ℕ) (hR : 0 < R) (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ) (centers : Finset V)
    (positiveTime : 0 < t) (large : 4 * R ≤ d) (enoughBatch : 10 ≤ batch)
    (smallCap : cap ≤ d / waitingScale R) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / R ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (small : centers.card * critical ≤ d / waitingScale R) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      let final := freezeRun G label seed seed (List.ofFn fun i v => x v i) critical batch cap
      ∀ u ∈ centers, critical ≤ (newRejects G label seed final u).card} ≤
      6 ^ t * rejectWitnessCost R critical ^ centers.card := by
  classical
  let μ := uniformTrials V (Fin (d + 1)) t
  let final (x : V → Fin t → Fin (d + 1)) :=
    freezeRun G label seed seed (List.ofFn fun i v => x v i) critical batch cap
  let choices (u : centers) := (G.neighborFinset u).powersetCard critical
  let Family := (u : centers) → ↥(choices u)
  let parts (f : Family) (u : centers) := (f u).val
  let support (f : Family) := Finset.univ.biUnion (parts f)
  let families : Finset Family := Finset.univ.filter fun f =>
    Pairwise (fun u v => Disjoint (parts f u) (parts f v)) ∧ ∀ v ∈ support f, seed v = none
  let color (f : Family) (v : V) : Fin (d + 1) :=
    if h : ∃ u, v ∈ parts f u then label ↑(Classical.choose h) v else 0
  let E (f : Family) : Set (V → Fin t → Fin (d + 1)) :=
    {x | ∀ v ∈ support f, final x v = some (color f v)}
  have hSupport (f : Family) (hf : f ∈ families) : (support f).card = centers.card * critical := by
    have hPair := (Finset.mem_filter.mp hf).2.1
    have hPart (u : centers) : (parts f u).card = critical :=
      (Finset.mem_powersetCard.mp (f u).property).2
    change (Finset.univ.biUnion (parts f)).card = _
    rw [Finset.card_biUnion (fun u _ v _ hne => hPair hne)]
    simp [hPart]
  have hCount : (families.card : ℝ) ≤ (d.choose critical : ℝ) ^ centers.card := by
    have hCard : Fintype.card Family = ∏ u : centers, (G.degree u).choose critical := by
      change Fintype.card ((u : centers) → ↥(choices u)) = _
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe, choices, Finset.card_powersetCard, G.card_neighborFinset_eq_degree]
    have hProduct : (∏ u : centers, (G.degree u).choose critical) ≤ (d.choose critical) ^ centers.card := by
      calc
        (∏ u : centers, (G.degree u).choose critical) ≤ ∏ _ : centers, d.choose critical :=
          Finset.prod_le_prod' (fun u _ => Nat.choose_le_choose _ (maxDegree u))
        _ = _ := by simp
    exact_mod_cast (Finset.card_le_univ families).trans (hCard ▸ hProduct)
  have hSub : {x | ∀ u ∈ centers, critical ≤ (newRejects G label seed (final x) u).card} ⊆
      ⋃ f ∈ families, E f := by
    intro x hx
    have hPick (u : centers) : ∃ a : ↥(choices u), a.val ⊆ newRejects G label seed (final x) u := by
      obtain ⟨a, ha, hSize⟩ := Finset.exists_subset_card_eq (hx u u.property)
      exact ⟨⟨a, Finset.mem_powersetCard.mpr
        ⟨ha.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), hSize⟩⟩, ha⟩
    choose chosen hChosen using hPick
    let f : Family := chosen
    have hHit (u : centers) (v : V) (hv : v ∈ parts f u) :
        seed v = none ∧ G.Adj u v ∧ final x v = some (label u v) := by
      obtain ⟨hit, initial⟩ := Finset.mem_filter.mp (hChosen u hv)
      obtain ⟨adj, color⟩ := Finset.mem_filter.mp hit
      exact ⟨initial, (G.mem_neighborFinset _ _).mp adj, color⟩
    have hPair : Pairwise (fun u v => Disjoint (parts f u) (parts f v)) := by
      intro u w hne
      refine Finset.disjoint_left.mpr fun v hu hw => ?_
      obtain ⟨_, adjU, colorU⟩ := hHit u v hu
      obtain ⟨_, adjW, colorW⟩ := hHit w v hw
      exact uniqueLabel v u w adjU adjW (fun heq => hne (Subtype.ext heq))
        (Option.some.inj (colorU.symm.trans colorW))
    have hInitial (v : V) (hv : v ∈ support f) : seed v = none := by
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hv
      exact (hHit u v hu).1
    refine Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPair, hInitial⟩, ?_⟩⟩
    intro v hv
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hv
    have hFound : ∃ u, v ∈ parts f u := ⟨u, hu⟩
    change final x v = some (color f v)
    dsimp only [color]
    rw [dif_pos hFound]
    exact (hHit _ v (Classical.choose_spec hFound)).2.2
  let base : ℝ := 6 ^ t * (1 / (d + 1 : ℝ)) ^ (centers.card * critical) *
    (1 / (1 - waitingDecayAt R)) ^ (centers.card * critical)
  have hBase : 0 ≤ base := by
    have := sub_pos.mpr (waitingDecayAt_lt_one hR)
    dsimp [base]
    positivity
  have hTerm (f : Family) (hf : f ∈ families) : μ.real (E f) ≤ base := by
    have hSize := hSupport f hf
    have h := measureReal_final_witnesses_colored_le G R hR d label seed critical batch cap t positiveTime
      (support f) (color f) large enoughBatch smallCap maxDegree uniqueLabel reserve
      (hSize ▸ small) (Finset.mem_filter.mp hf).2.2
    rwa [hSize] at h
  refine ((measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le families E)).trans ?_
  calc
    ∑ f ∈ families, μ.real (E f) ≤ ∑ _ ∈ families, base := Finset.sum_le_sum hTerm
    _ = (families.card : ℝ) * base := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d.choose critical : ℝ) ^ centers.card * base := mul_le_mul_of_nonneg_right hCount hBase
    _ = 6 ^ t * ((d.choose critical : ℝ) * (1 / (d + 1 : ℝ)) ^ critical *
          (1 / (1 - waitingDecayAt R)) ^ critical) ^ centers.card := by
      dsimp [base]
      rw [Nat.mul_comm centers.card critical, pow_mul, pow_mul, mul_pow, mul_pow]
      ring
    _ ≤ _ := by
      have hDecay : 0 < 1 - waitingDecayAt R := sub_pos.mpr (waitingDecayAt_lt_one hR)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have hCost : rejectWitnessCost R critical =
          1 / (critical.factorial : ℝ) * (1 / (1 - waitingDecayAt R)) ^ critical := by
        rw [rejectWitnessCost, one_div_mul_eq_div]
      rw [hCost]
      exact mul_le_mul_of_nonneg_right (choose_mul_uniformPow_le d critical)
        (pow_nonneg (one_div_pos.mpr hDecay).le _)

/-- The tail for the number of saturated neighbors of one vertex. -/
theorem measureReal_many_saturatedNeighbors_le (R : ℕ) (hR : 0 < R) (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ) (v : V)
    (positiveTime : 0 < t) (large : 4 * R ≤ d) (enoughBatch : 10 ≤ batch)
    (smallCap : cap ≤ d / waitingScale R) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / R ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (small : (cap + 1) * critical ≤ d / waitingScale R) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      let final := freezeRun G label seed seed (List.ofFn fun i w => x w i) critical batch cap
      cap < (saturatedNeighbors G label seed final critical v).card} ≤
      (d.choose (cap + 1) : ℝ) * (6 ^ t * rejectWitnessCost R critical ^ (cap + 1)) := by
  classical
  let μ := uniformTrials V (Fin (d + 1)) t
  let final (x : V → Fin t → Fin (d + 1)) :=
    freezeRun G label seed seed (List.ofFn fun i w => x w i) critical batch cap
  let witnesses := (G.neighborFinset v).powersetCard (cap + 1)
  let E (s : Finset V) : Set (V → Fin t → Fin (d + 1)) :=
    {x | ∀ u ∈ s, critical ≤ (newRejects G label seed (final x) u).card}
  let q : ℝ := 6 ^ t * rejectWitnessCost R critical ^ (cap + 1)
  have hSub : {x | cap < (saturatedNeighbors G label seed (final x) critical v).card} ⊆
      ⋃ s ∈ witnesses, E s := by
    intro x hx
    obtain ⟨s, hs, hSize⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hx)
    have hWitness : s ∈ witnesses := Finset.mem_powersetCard.mpr
      ⟨hs.trans (Finset.filter_subset _ _), hSize⟩
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨hWitness, fun u hu => (Finset.mem_filter.mp (hs hu)).2⟩⟩
  have hCount : (witnesses.card : ℝ) ≤ (d.choose (cap + 1) : ℝ) := by
    dsimp only [witnesses]
    rw [Finset.card_powersetCard, G.card_neighborFinset_eq_degree]
    exact_mod_cast Nat.choose_le_choose _ (maxDegree v)
  refine ((measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le witnesses E)).trans ?_
  calc
    ∑ s ∈ witnesses, μ.real (E s) ≤ ∑ _ ∈ witnesses, q := by
      apply Finset.sum_le_sum
      intro s hs
      have hSize := (Finset.mem_powersetCard.mp hs).2
      have h := measureReal_all_centers_saturated_le G R hR d label seed critical batch cap t s positiveTime
        large enoughBatch smallCap maxDegree uniqueLabel reserve (hSize ▸ small)
      rwa [hSize] at h
    _ = (witnesses.card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount
      (mul_nonneg (by positivity) (pow_nonneg (rejectWitnessCost_nonneg R critical hR) _))

end MolloyReed.Sparsification
