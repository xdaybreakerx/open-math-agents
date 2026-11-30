import RoundHistories

/-! Bounds for the histories of vertices witnessing cumulative rejects. -/

namespace MolloyReed.Sparsification

open MeasureTheory SimpleGraph
open scoped BigOperators

variable {V P : Type*} [Fintype V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

private theorem freezeRun_prefix_extends (seed : V → Option P) (trials : List (V → P))
    (critical batch cap i j : ℕ) (h : i ≤ j) :
    Extends (freezeRun G label seed seed (trials.take i) critical batch cap)
      (freezeRun G label seed seed (trials.take j) critical batch cap) := by
  have hExt := freezeRun_take_extends G label seed seed (trials.take j) critical batch cap i
  rwa [List.take_take, min_eq_left h] at hExt

/-- At its designated step a witness is available to receive the trial. -/
def scheduledTrial (seed : V → Option P) (critical batch cap : ℕ) {t : ℕ} (x : Fin t → V → P)
    (v : V) (i : Fin t) (a : P) : Prop :=
  let before := freezeRun G label seed seed ((List.ofFn x).take i.val) critical batch cap
  before v = none ∧ (saturatedNeighbors G label seed before critical v).card ≤ cap ∧ x i v = a

/-- Any new color in the final state has a scheduled trial witness. -/
theorem exists_scheduledTrial_of_new_color (seed : V → Option P) (critical batch cap : ℕ) {t : ℕ}
    (x : Fin t → V → P) (v : V) (a : P) (initial : seed v = none)
    (final : freezeRun G label seed seed (List.ofFn x) critical batch cap v = some a) :
    ∃ i : Fin t, scheduledTrial G label seed critical batch cap x v i a := by
  obtain ⟨before, trial, after, hList, hRetained, hColor, hSafe⟩ :=
    exists_round_of_new_color G label seed seed (List.ofFn x) critical batch cap v a initial final
  have hLength := congrArg List.length hList
  simp only [List.length_ofFn, List.length_append, List.length_cons] at hLength
  have hIndex : before.length < t := by omega
  let i : Fin t := ⟨before.length, hIndex⟩
  have hBefore : (List.ofFn x).take i.val = before := by
    change (List.ofFn x).take before.length = before
    rw [hList, List.take_left]
  have hAt := congrArg (fun l : List (V → P) => l[before.length]?) hList
  change (List.ofFn x)[before.length]? = (before ++ trial :: after)[before.length]? at hAt
  rw [List.getElem?_ofFn, dif_pos hIndex, List.getElem?_append_right le_rfl, Nat.sub_self] at hAt
  have hTrial : x i = trial := Option.some.inj hAt
  refine ⟨i, ?_⟩
  unfold scheduledTrial
  rw [hBefore, hTrial]
  exact ⟨hRetained.1, hSafe, hColor⟩

section Probability

variable [LinearOrder V]

/-- A fixed schedule for the trial witnesses gives a product bound with
one factor for each round that a witness was still waiting. -/
theorem measureReal_scheduledTrials_le (R : ℕ) (hR : 0 < R) (d : ℕ) (edgeColor : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ)
    (witnesses : Finset V) (schedule : V → Fin t) (known : V → Fin (d + 1))
    (large : 4 * R ≤ d) (enoughBatch : 10 ≤ batch) (smallCap : cap ≤ d / waitingScale R)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → edgeColor u v ≠ edgeColor w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / R ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (small : witnesses.card ≤ d / waitingScale R) :
    (uniformTrials V (Fin (d + 1)) t).real {x | ∀ v ∈ witnesses,
      scheduledTrial G edgeColor seed critical batch cap (fun i w => x w i) v (schedule v) (known v)} ≤
      6 ^ t * (1 / (d + 1 : ℝ)) ^ witnesses.card *
        waitingDecayAt R ^ (∑ v ∈ witnesses, (schedule v).val) := by
  let hit (i : Fin t) := witnesses.filter fun v => schedule v = i
  let wait (i : Fin t) := witnesses.filter fun v => i < schedule v
  let requirements (i : Fin t) : WaitingRound V (Fin (d + 1)) := ⟨hit i, known, wait i⟩
  let step (c : V → Option (Fin (d + 1))) (trial : V → Fin (d + 1)) :=
    freezeRound G edgeColor seed c trial critical batch cap
  let check (i : Fin t) := waitingCheck G edgeColor seed critical batch cap (requirements i)
  let μ := uniformTrials V (Fin (d + 1)) t
  have hApart (i : Fin t) : Disjoint (hit i) (wait i) := by
    refine Finset.disjoint_left.mpr fun v hh hw => ?_
    have hEq := (Finset.mem_filter.mp hh).2
    exact (lt_irrefl i) (hEq ▸ (Finset.mem_filter.mp hw).2)
  have hHit (i : Fin t) : (hit i).card ≤ d / waitingScale R :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans small
  have hWait (i : Fin t) : (wait i).card ≤ d / waitingScale R :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans small
  have hBound := measureReal_freezeTrace_le G R hR d edgeColor seed critical batch cap t requirements
    large enoughBatch smallCap maxDegree uniqueLabel reserve hApart hHit hWait
  have hSub : {x : V → Fin t → Fin (d + 1) | ∀ v ∈ witnesses,
      scheduledTrial G edgeColor seed critical batch cap (fun i w => x w i) v (schedule v) (known v)} ⊆
    {x | checkedTrace step t check seed (fun i v => x v i)} := by
    intro x hx
    let seq (i : Fin t) (v : V) := x v i
    let trials := List.ofFn seq
    let before (i : Fin t) := freezeRun G edgeColor seed seed (trials.take i.val) critical batch cap
    change checkedTrace step t check seed seq
    rw [checkedTrace_iff]
    intro i
    change waitingCheck G edgeColor seed critical batch cap (requirements i) (before i) (seq i)
    refine ⟨freezeRun_extends G edgeColor seed seed _ critical batch cap, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨hw, hlt⟩ := Finset.mem_filter.mp hv
      obtain ⟨hNone, hSafe, _⟩ := hx v hw
      have hExt : Extends (before i) (before (schedule v)) :=
        freezeRun_prefix_extends G edgeColor seed trials critical batch cap _ _ hlt.le
      exact ⟨uncolored_of_extends hExt v hNone,
        (Finset.card_le_card (saturatedNeighbors_mono G edgeColor seed _ _ hExt critical v)).trans hSafe⟩
    · intro v hv
      obtain ⟨hw, heq⟩ := Finset.mem_filter.mp hv
      have hColor := (hx v hw).2.2
      change x v i = known v
      rwa [heq] at hColor
    · intro v hv
      obtain ⟨hw, hlt⟩ := Finset.mem_filter.mp hv
      have hNone := (hx v hw).1
      have hExt := freezeRun_prefix_extends G edgeColor seed trials critical batch cap
        (i.val + 1) (schedule v).val hlt
      rw [freezeRun_take_succ G edgeColor seed seed seq i critical batch cap] at hExt
      exact uncolored_of_extends hExt v hNone
  have hHits : ∑ i : Fin t, (hit i).card = witnesses.card := by
    exact (Finset.card_eq_sum_card_fiberwise (s := witnesses) (t := Finset.univ) (f := schedule)
      (fun _ _ => Finset.mem_univ _)).symm
  have hWaits : ∑ i : Fin t, (wait i).card = ∑ v ∈ witnesses, (schedule v).val := by
    have hCount (i : Fin t) : (wait i).card = ∑ v ∈ witnesses, if i < schedule v then 1 else 0 :=
      (Finset.sum_boole (R := ℕ) (fun v => i < schedule v) witnesses).symm
    simp_rw [hCount]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_boole]
    have hSet : ((Finset.univ : Finset (Fin t)).filter fun i => i < schedule v) =
        Finset.Iio (schedule v) := by ext i; simp
    rw [hSet, Fin.card_Iio]
    norm_cast
  refine ((measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans hBound).trans_eq ?_
  change (∏ i : Fin t, (1 / (d + 1 : ℝ)) ^ (hit i).card * (6 * waitingDecayAt R ^ (wait i).card)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hHits, hWaits]
  ring

/-- Sum the scheduled estimates over all possible retention times. The
cost per witness is bounded by the geometric series in its waiting time. -/
theorem measureReal_final_witnesses_colored_le (R : ℕ) (hR : 0 < R) (d : ℕ) (edgeColor : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ) (positiveTime : 0 < t)
    (witnesses : Finset V) (known : V → Fin (d + 1))
    (large : 4 * R ≤ d) (enoughBatch : 10 ≤ batch) (smallCap : cap ≤ d / waitingScale R)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → edgeColor u v ≠ edgeColor w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / R ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (small : witnesses.card ≤ d / waitingScale R) (initial : ∀ v ∈ witnesses, seed v = none) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      let final := freezeRun G edgeColor seed seed (List.ofFn fun i v => x v i) critical batch cap
      ∀ v ∈ witnesses, final v = some (known v)} ≤
      6 ^ t * (1 / (d + 1 : ℝ)) ^ witnesses.card * (1 / (1 - waitingDecayAt R)) ^ witnesses.card := by
  classical
  let μ := uniformTrials V (Fin (d + 1)) t
  let Timing := witnesses → Fin t
  let extend (s : Timing) (v : V) : Fin t := if h : v ∈ witnesses then s ⟨v, h⟩ else ⟨0, positiveTime⟩
  let E (s : Timing) : Set (V → Fin t → Fin (d + 1)) := {x | ∀ v ∈ witnesses,
    scheduledTrial G edgeColor seed critical batch cap (fun i w => x w i) v (extend s v) (known v)}
  have hSub : {x : V → Fin t → Fin (d + 1) |
      let final := freezeRun G edgeColor seed seed (List.ofFn fun i v => x v i) critical batch cap
      ∀ v ∈ witnesses, final v = some (known v)} ⊆ ⋃ s ∈ (Finset.univ : Finset Timing), E s := by
    intro x hx
    have hExists (v : witnesses) : ∃ i : Fin t,
        scheduledTrial G edgeColor seed critical batch cap (fun i w => x w i) v i (known v) :=
      exists_scheduledTrial_of_new_color G edgeColor seed critical batch cap _
        v (known v) (initial v v.property) (hx v v.property)
    choose s hs using hExists
    refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro v hv
    simpa only [extend, dif_pos hv] using hs ⟨v, hv⟩
  let base : ℝ := 6 ^ t * (1 / (d + 1 : ℝ)) ^ witnesses.card
  have hTerm (s : Timing) : μ.real (E s) ≤ base * waitingDecayAt R ^ (∑ v : witnesses, (s v).val) := by
    have hTime : (∑ v ∈ witnesses, (extend s v).val) = ∑ v : witnesses, (s v).val := by
      calc
        (∑ v ∈ witnesses, (extend s v).val) =
            ∑ v ∈ witnesses.attach, (extend s v).val := (Finset.sum_attach _ _).symm
        _ = _ := by simp [extend]
    have h := measureReal_scheduledTrials_le G R hR d edgeColor seed critical batch cap t
      witnesses (extend s) known large enoughBatch smallCap maxDegree uniqueLabel reserve small
    rw [hTime] at h
    exact h
  have hSeries : (∑ i : Fin t, waitingDecayAt R ^ i.val) ≤ 1 / (1 - waitingDecayAt R) := by
    rw [Fin.sum_univ_eq_sum_range]
    apply (le_div_iff₀ (sub_pos.mpr (waitingDecayAt_lt_one hR))).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (waitingDecayAt_pos hR).le _)
  refine ((measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ E)).trans ?_
  calc
    ∑ s : Timing, μ.real (E s) ≤ ∑ s : Timing, base * waitingDecayAt R ^ (∑ v : witnesses, (s v).val) :=
      Finset.sum_le_sum fun s _ => hTerm s
    _ = base * (∑ i : Fin t, waitingDecayAt R ^ i.val) ^ witnesses.card := by
      rw [← Finset.mul_sum]
      simp_rw [← Finset.prod_pow_eq_pow_sum]
      rw [← Fintype.prod_sum (fun (_ : witnesses) (i : Fin t) => waitingDecayAt R ^ i.val),
        Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => pow_nonneg (waitingDecayAt_pos hR).le _) hSeries _)
      (by positivity)

end Probability

end MolloyReed.Sparsification
