import Occupancy
import TrialWitnesses
import Mathlib.Data.Nat.Choose.Sum

/-! Retention after a set of distinct candidate trials has been exposed.
The remaining trials can remove candidates by neighbor collisions or by
overflow at the centers targeted by their trials. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph

variable {V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- Complete a trial assignment by retaining the colors already exposed. -/
def fillTrials (exposed : Finset V) (known random : V → P) (v : V) : P :=
  if v ∈ exposed then known v else random v

/-- Trial hits at vertices outside the exposed set, counted by precoloring
the exposed vertices when computing `trialHits`. -/
def unseenTrialHits (exposed : Finset V) (c : V → Option P) (random : V → P) (u : V) : Finset V :=
  trialHits G label (fun v => if v ∈ exposed then some (random v) else c v) random u

theorem mem_unseenTrialHits (exposed : Finset V) (c : V → Option P) (random : V → P) (u v : V) :
    v ∈ unseenTrialHits G label exposed c random u ↔
      G.Adj u v ∧ v ∉ exposed ∧ c v = none ∧ random v = label u v := by
  by_cases h : v ∈ exposed <;> simp [unseenTrialHits, trialHits, G.mem_neighborFinset, h]

theorem trialHits_fillTrials_card_le (exposed : Finset V) (c : V → Option P) (known random : V → P)
    (u : V) :
    (trialHits G label c (fillTrials exposed known random) u).card ≤
      (trialHits G label c known u ∩ exposed).card +
        (unseenTrialHits G label exposed c random u).card := by
  have hSub : trialHits G label c (fillTrials exposed known random) u ⊆
      (trialHits G label c known u ∩ exposed) ∪ unseenTrialHits G label exposed c random u := by
    intro v hv
    obtain ⟨adj, uncolored, color⟩ := Finset.mem_filter.mp hv
    by_cases hx : v ∈ exposed
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨adj, uncolored, by simpa [fillTrials, hx] using color⟩, hx⟩)
    · exact Finset.mem_union_right _ ((mem_unseenTrialHits G label exposed c random u v).mpr
        ⟨(G.mem_neighborFinset u v).mp adj, hx, uncolored, by simpa [fillTrials, hx] using color⟩)
  exact (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)

/-- Conditions on the exposed trials for the candidates. A matching trial
may target one center. Two candidates cannot target the same center. -/
structure ScreenedCandidates (seed c : V → Option P) (exposed candidates : Finset V)
    (known : V → P) (target : V → Option V) (critical knownBudget : ℕ) : Prop where
  subset_exposed : candidates ⊆ exposed
  uncolored : ∀ v ∈ candidates, c v = none
  available : ∀ v ∈ candidates, ∀ w, G.Adj v w → c w ≠ some (known v)
  distinct_colors : Set.InjOn known (candidates : Set V)
  no_exposed_collision : ∀ v ∈ candidates, ∀ w ∈ exposed,
    G.Adj v w → c w = none → known w ≠ known v
  target_of_match : ∀ v ∈ candidates, ∀ u, G.Adj u v → known v = label u v → target v = some u
  distinct_targets : ∀ v ∈ candidates, ∀ w ∈ candidates, ∀ u,
    target v = some u → target w = some u → v = w
  target_safe : ∀ v ∈ candidates, ∀ u, target v = some u →
    (newRejects G label seed c u).card < critical ∧
      (trialHits G label c known u ∩ exposed).card ≤ knownBudget

def candidateTargets (candidates : Finset V) (target : V → Option V) : Finset V :=
  Finset.univ.filter fun u => ∃ v ∈ candidates, target v = some u

theorem candidateTargets_card_le (candidates : Finset V) (target : V → Option V) :
    (candidateTargets candidates target).card ≤ candidates.card := by
  classical
  let dest (v : V) := (target v).getD v
  have hSub : candidateTargets candidates target ⊆ candidates.image dest := by
    intro u hu
    obtain ⟨v, hv, hTarget⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_image.mpr ⟨v, hv, by simp [dest, hTarget]⟩
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

def blockedCandidates (c : V → Option P) (exposed candidates : Finset V) (known random : V → P) :
    Finset V :=
  candidates.filter fun v => ∃ w ∈ exposedᶜ, (G.Adj v w ∧ c w = none) ∧ random w = known v

def overloadedTargets (c : V → Option P) (exposed centers : Finset V) (random : V → P) (k : ℕ) :
    Finset V :=
  centers.filter fun u => k ≤ (unseenTrialHits G label exposed c random u).card

/-- If no screened candidate retains its color, each either collides with
an outside trial or has an overloaded target distinct from the others. -/
theorem card_le_blocked_add_overloaded (seed c : V → Option P) (exposed candidates : Finset V)
    (known random : V → P) (target : V → Option V) (critical knownBudget k batch : ℕ)
    (screened : ScreenedCandidates G label seed c exposed candidates known target critical knownBudget)
    (budget : knownBudget + k ≤ batch + 1)
    (noneRetain : ∀ v ∈ candidates, ¬ Retains G label seed c
      (fillTrials exposed known random) critical batch v) :
    candidates.card ≤ (blockedCandidates G c exposed candidates known random).card +
      (overloadedTargets G label c exposed (candidateTargets candidates target) random k).card := by
  classical
  let blocked := blockedCandidates G c exposed candidates known random
  let overloaded := overloadedTargets G label c exposed (candidateTargets candidates target) random k
  let clean := candidates \ blocked
  have hBlocked : blocked ⊆ candidates := Finset.filter_subset _ _
  have hTarget (v : V) (hv : v ∈ clean) :
      ∃ u ∈ overloaded, target v = some u := by
    obtain ⟨hCand, hClean⟩ := Finset.mem_sdiff.mp hv
    by_contra hAbsent
    have knownV : fillTrials exposed known random v = known v :=
      if_pos (screened.subset_exposed hCand)
    apply noneRetain v hCand
    refine ⟨screened.uncolored v hCand, ?_, ?_, ?_⟩
    · rw [knownV]
      exact screened.available v hCand
    · intro w adj uncolored
      rw [knownV]
      by_cases hw : w ∈ exposed
      · simpa [fillTrials, hw] using screened.no_exposed_collision v hCand w hw adj uncolored
      · intro color
        exact hClean (Finset.mem_filter.mpr ⟨hCand, w, Finset.mem_compl.mpr hw, ⟨adj, uncolored⟩,
          by simpa [fillTrials, hw] using color⟩)
    · intro u adj color
      have ht := screened.target_of_match v hCand u adj (knownV.symm.trans color)
      obtain ⟨safe, fixed⟩ := screened.target_safe v hCand u ht
      refine ⟨safe, ?_⟩
      have hCenter : u ∈ candidateTargets candidates target :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hCand, ht⟩
      have hLt : (unseenTrialHits G label exposed c random u).card < k :=
        lt_of_not_ge fun hGe => hAbsent ⟨u, Finset.mem_filter.mpr ⟨hCenter, hGe⟩, ht⟩
      have hCount := trialHits_fillTrials_card_le G label exposed c known random u
      omega
  let dest (v : V) := (target v).getD v
  have hCleanCard : clean.card ≤ overloaded.card := by
    refine Finset.card_le_card_of_injOn dest ?_ ?_
    · intro v hv
      obtain ⟨u, hu, ht⟩ := hTarget v hv
      simpa [dest, ht] using hu
    · intro v hv w hw eq
      obtain ⟨u, _, ht⟩ := hTarget v hv
      obtain ⟨z, _, hz⟩ := hTarget w hw
      have huz : u = z := by simpa [dest, ht, hz] using eq
      subst z
      exact screened.distinct_targets v (Finset.mem_sdiff.mp hv).1 w (Finset.mem_sdiff.mp hw).1 u ht hz
  have hSplit : clean.card + blocked.card = candidates.card :=
    Finset.card_sdiff_add_card_eq_card hBlocked
  change candidates.card ≤ blocked.card + overloaded.card
  rw [← hSplit, Nat.add_comm clean.card]
  exact Nat.add_le_add_left hCleanCard _

section Probability

variable [Fintype P] [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P]

omit [DecidableEq V] [DecidableEq P] [MeasurableSingletonClass P] in
private theorem map_uniformTrials_eval {t : ℕ} (i : Fin t) :
    (uniformTrials V P t).map (fun x v => x v i) = Occupancy.uniformRows V P := by
  let law := (PMF.uniformOfFintype P).toMeasure
  let perVertex := Measure.pi (fun _ : Fin t => law)
  have hPer : perVertex.map (fun x => x i) = law :=
    (measurePreserving_eval (fun _ : Fin t => law) i).map_eq
  let : ∀ _ : V, SigmaFinite (perVertex.map (fun x => x i)) := fun _ => by
    rw [hPer]
    infer_instance
  change (Measure.pi (fun _ : V => perVertex)).map (fun x v => x v i) = Measure.pi (fun _ : V => law)
  rw [Measure.pi_map_pi (fun _ => (measurable_pi_apply i).aemeasurable)]
  simp only [hPer]

private theorem measureReal_all_unseen_overloaded_le (c : V → Option P) (exposed centers : Finset V)
    (k : ℕ) (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (degreeBound : ∀ u ∈ centers, G.degree u ≤ Fintype.card P) :
    (Occupancy.uniformRows V P).real {x | ∀ u ∈ centers,
      k ≤ (unseenTrialHits G label exposed c x u).card} ≤ (1 / (k.factorial : ℝ)) ^ centers.card := by
  classical
  let i : Fin 1 := 0
  let E : Set (V → P) := {x | ∀ u ∈ centers, k ≤ (unseenTrialHits G label exposed c x u).card}
  let emptyColor : V × Fin 1 → P := fun _ => Classical.choice ‹Nonempty P›
  have hBound := measureReal_joint_free_trialHits_le_factorial G label centers (fun _ => i)
    (fun x _ v => if v ∈ exposed then some (x v i) else c v) k ∅ emptyColor uniqueLabel degreeBound
  have hEmpty : prescribedTrials ∅ emptyColor = Set.univ := by ext x; simp [prescribedTrials]
  simp only [hEmpty, Set.univ_inter, Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
    probReal_univ, one_mul] at hBound
  have hMap := map_uniformTrials_eval (V := V) (P := P) i
  have hMeas : Measurable (fun (x : V → Fin 1 → P) (v : V) => x v i) :=
    measurable_pi_lambda _ fun v => (measurable_pi_apply i).comp (measurable_pi_apply v)
  change (Occupancy.uniformRows V P).real E ≤ _
  rw [← hMap, Measure.real, Measure.map_apply hMeas (Set.to_countable E).measurableSet]
  exact hBound

/-- A tail bound for overloaded centers caused by trials whose colors
have yet to be exposed. -/
theorem measureReal_many_unseen_overloaded_le (c : V → Option P) (exposed centers : Finset V)
    (k q : ℕ) (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (degreeBound : ∀ u ∈ centers, G.degree u ≤ Fintype.card P) :
    (Occupancy.uniformRows V P).real {x | q ≤ (overloadedTargets G label c exposed centers x k).card}
      ≤ (centers.card.choose q : ℝ) * (1 / (k.factorial : ℝ)) ^ q := by
  classical
  let E (s : Finset V) : Set (V → P) :=
    {x | ∀ u ∈ s, k ≤ (unseenTrialHits G label exposed c x u).card}
  have hSub : {x | q ≤ (overloadedTargets G label c exposed centers x k).card} ⊆
      ⋃ s ∈ centers.powersetCard q, E s := by
    intro x hx
    obtain ⟨s, hs, hSize⟩ := Finset.exists_subset_card_eq hx
    have hWitness := Finset.mem_powersetCard.mpr ⟨hs.trans (Finset.filter_subset _ _), hSize⟩
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨hWitness, fun u hu => (Finset.mem_filter.mp (hs hu)).2⟩⟩
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ E).trans ?_
  calc
    (∑ s ∈ centers.powersetCard q, (Occupancy.uniformRows V P).real (E s)) ≤
        ∑ _ ∈ centers.powersetCard q, (1 / (k.factorial : ℝ)) ^ q := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hSubset, hCard⟩ := Finset.mem_powersetCard.mp hs
      rw [← hCard]
      exact measureReal_all_unseen_overloaded_le G label c exposed s k uniqueLabel
        (fun u hu => degreeBound u (hSubset hu))
    _ = _ := by simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

end Probability

/-- With screened trials fixed, the probability that every candidate
remains uncolored is bounded by the collision and overload tails. -/
theorem measureReal_all_screened_remain_uncolored_le (d : ℕ) (lab : V → V → Fin (d + 1))
    (seed c : V → Option (Fin (d + 1))) (exposed candidates : Finset V)
    (known : V → Fin (d + 1)) (target : V → Option V) (critical knownBudget k batch p q : ℕ)
    (screened : ScreenedCandidates G lab seed c exposed candidates known target critical knownBudget)
    (budget : knownBudget + k ≤ batch + 1) (split : p + q ≤ candidates.card + 1)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → lab u v ≠ lab w v) :
    (Occupancy.uniformRows V (Fin (d + 1))).real {x | ∀ v ∈ candidates,
      round G lab seed c (fillTrials exposed known x) critical batch v = none} ≤
      (candidates.card.choose p : ℝ) * (2 / 3 : ℝ) ^ p +
      ((candidateTargets candidates target).card.choose q : ℝ) * (1 / (k.factorial : ℝ)) ^ q := by
  classical
  let μ := Occupancy.uniformRows V (Fin (d + 1))
  let blockedCount (x : V → Fin (d + 1)) := (blockedCandidates G c exposed candidates known x).card
  let centers := candidateTargets candidates target
  let overloadCount (x : V → Fin (d + 1)) := (overloadedTargets G lab c exposed centers x k).card
  let A : Set (V → Fin (d + 1)) := {x | p ≤ blockedCount x}
  let B : Set (V → Fin (d + 1)) := {x | q ≤ overloadCount x}
  have hSub : {x | ∀ v ∈ candidates,
      round G lab seed c (fillTrials exposed known x) critical batch v = none} ⊆ A ∪ B := by
    intro x hx
    have noneRetain v (hv : v ∈ candidates) :
        ¬ Retains G lab seed c (fillTrials exposed known x) critical batch v := by
      intro hRetains
      have hNone := hx v hv
      simp [round, hRetains] at hNone
    have hCount : candidates.card ≤ blockedCount x + overloadCount x :=
      card_le_blocked_add_overloaded G lab seed c exposed candidates known x target
        critical knownBudget k batch screened budget noneRetain
    by_contra h
    have hA : ¬p ≤ blockedCount x := fun hA => h (Or.inl hA)
    have hB : ¬q ≤ overloadCount x := fun hB => h (Or.inr hB)
    omega
  have hA := Occupancy.measureReal_many_candidates_blocked_le G d maxDegree c
    exposedᶜ candidates known screened.distinct_colors p
  have hB := measureReal_many_unseen_overloaded_le G lab c exposed centers k q uniqueLabel
    (fun u _ => (maxDegree u).trans (by simp))
  exact (measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans <|
    (measureReal_union_le A B).trans (add_le_add hA hB)

private theorem collision_term_le (m p : ℕ) (hp : p ≤ m) (hLarge : 9 * m ≤ 10 * p) :
    (m.choose p : ℝ) * (2 / 3 : ℝ) ^ p ≤ (49 / 50 : ℝ) ^ m := by
  let A : ℝ := (m.choose p : ℝ) * (2 / 3 : ℝ) ^ p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hEight : (m.choose p : ℝ) * (8 : ℝ) ^ p ≤ (9 : ℝ) ^ m := by
    rw [show (9 : ℝ) = 8 + 1 by norm_num, add_pow]
    simpa only [one_pow, mul_one, one_mul, mul_comm] using
      (Finset.single_le_sum (s := Finset.range (m + 1))
        (f := fun j => (8 : ℝ) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hp)))
  have hScaled : A * (12 : ℝ) ^ p ≤ (9 : ℝ) ^ m := by
    dsimp only [A]
    rw [mul_assoc, ← mul_pow]
    rwa [show (2 / 3 : ℝ) * 12 = 8 by norm_num]
  have hTen : A ^ 10 * (12 : ℝ) ^ (p * 10) ≤ ((9 : ℝ) ^ 10) ^ m := by
    have hRaised := pow_le_pow_left₀ (mul_nonneg hA (by positivity)) hScaled 10
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm m 10] using hRaised
  have hExp : (12 : ℝ) ^ (9 * m) ≤ (12 : ℝ) ^ (p * 10) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hNum : (9 : ℝ) ^ 10 ≤ (49 / 50 : ℝ) ^ 10 * (12 : ℝ) ^ 9 := by norm_num
  have hLimit : ((9 : ℝ) ^ 10) ^ m ≤ ((49 / 50 : ℝ) ^ m) ^ 10 * (12 : ℝ) ^ (9 * m) := by
    have h := pow_le_pow_left₀ (by positivity) hNum m
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm 10 m] using h
  apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
  apply (mul_le_mul_iff_left₀ (show 0 < (12 : ℝ) ^ (9 * m) by positivity)).mp
  exact (mul_le_mul_of_nonneg_left hExp (pow_nonneg hA 10)).trans (hTen.trans hLimit)

private theorem overload_term_le (m n k q : ℕ) (hn : n ≤ m) (hk : 10 ≤ k) (hq : m ≤ 10 * q) :
    (n.choose q : ℝ) * (1 / (k.factorial : ℝ)) ^ q ≤ (1 / 2 : ℝ) ^ m := by
  have hChoose : (n.choose q : ℝ) ≤ (2 : ℝ) ^ m :=
    (by exact_mod_cast Nat.choose_le_two_pow n q : (n.choose q : ℝ) ≤ (2 : ℝ) ^ n).trans
      (pow_le_pow_right₀ (by norm_num) hn)
  have hFact : (2 : ℝ) ^ 20 ≤ k.factorial := by
    exact_mod_cast (by decide : (2 : ℕ) ^ 20 ≤ (10 : ℕ).factorial).trans (Nat.factorial_le hk)
  have hBase : (1 / (k.factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ 20 := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hFact
  have hPow : (1 / (k.factorial : ℝ)) ^ q ≤ (1 / 2 : ℝ) ^ (2 * m) := by
    refine (pow_le_pow_left₀ (by positivity) hBase q).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    (n.choose q : ℝ) * (1 / (k.factorial : ℝ)) ^ q ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (2 * m) :=
      mul_le_mul hChoose hPow (by positivity) (by positivity)
    _ = (1 / 2 : ℝ) ^ m := by
      rw [pow_mul, ← mul_pow]
      norm_num

/-- Ten unseen matching trials per targeted center suffice for a geometric
bound in the number of screened candidates. -/
theorem measureReal_all_screened_remain_uncolored_le_geometric (d : ℕ)
    (lab : V → V → Fin (d + 1)) (seed c : V → Option (Fin (d + 1))) (exposed candidates : Finset V)
    (known : V → Fin (d + 1)) (target : V → Option V) (critical knownBudget batch : ℕ)
    (screened : ScreenedCandidates G lab seed c exposed candidates known target critical knownBudget)
    (budget : knownBudget + 10 ≤ batch + 1) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → lab u v ≠ lab w v) :
    (Occupancy.uniformRows V (Fin (d + 1))).real {x | ∀ v ∈ candidates,
      round G lab seed c (fillTrials exposed known x) critical batch v = none} ≤
      2 * (49 / 50 : ℝ) ^ candidates.card := by
  let m := candidates.card
  let p := m - m / 10
  let q := m / 10 + 1
  have hSplit : p + q ≤ m + 1 := by dsimp [p, q]; omega
  have hP : p ≤ m := Nat.sub_le _ _
  have hP' : 9 * m ≤ 10 * p := by dsimp [p]; omega
  have hQ : m ≤ 10 * q := by dsimp [q]; omega
  have hLeast : (1 / 2 : ℝ) ^ m ≤ (49 / 50 : ℝ) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine (measureReal_all_screened_remain_uncolored_le G d lab seed c exposed candidates known
    target critical knownBudget 10 batch p q screened budget hSplit maxDegree uniqueLabel).trans ?_
  have hFirst := collision_term_le m p hP hP'
  have hSecond := overload_term_le m (candidateTargets candidates target).card 10 q
    (candidateTargets_card_le candidates target) le_rfl hQ
  exact (add_le_add hFirst (hSecond.trans hLeast)).trans_eq (by ring)

end MolloyReed.Sparsification
