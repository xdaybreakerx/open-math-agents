import PhaseTwoConflictBudget
import Mathlib.Data.Nat.Log

/-! Count all new temporary vertices across the dense rounds for one
group, with its external coloring fixed. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

abbrev GroupVertex (P : InitialClassPartition G d) (j : P.Group) :=
  Σ w : P.Slot j, ↥(P.vertices ⟨j, w⟩)

/-- The vertices newly colored by an extension whose assigned color
was already used externally. -/
noncomputable def denseTemporaryBetween (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (start finish : P.DenseState j) (cutoff : ℕ) : Finset (P.GroupVertex j) :=
  open Classical in
  Finset.univ.filter fun v => outsideDegree G (P.block j) v.2.val ≤ cutoff ∧ start.paint v.1 = none ∧
    ∃ c, finish.paint v.1 = some c ∧ ¬ externalColorSafe G (fun w => (P.classOf w).1) label paint v.2.val c

theorem mem_denseTemporaryBetween (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (start finish : P.DenseState j) (cutoff : ℕ) (v : P.GroupVertex j) :
    v ∈ P.denseTemporaryBetween label paint j start finish cutoff ↔
      outsideDegree G (P.block j) v.2.val ≤ cutoff ∧ start.paint v.1 = none ∧
        ∃ c, finish.paint v.1 = some c ∧ ¬ externalColorSafe G (fun w => (P.classOf w).1) label paint v.2.val c := by
  classical
  simp only [denseTemporaryBetween, Finset.mem_filter, Finset.mem_univ, true_and]

theorem denseTemporaryBetween_mono (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (start finish : P.DenseState j) {a b : ℕ} (hab : a ≤ b) :
    P.denseTemporaryBetween label paint j start finish a ⊆
      P.denseTemporaryBetween label paint j start finish b := by
  intro v hv
  obtain ⟨hDegree, hRest⟩ := (P.mem_denseTemporaryBetween label paint j start finish a v).mp hv
  exact (P.mem_denseTemporaryBetween label paint j start finish b v).mpr ⟨hDegree.trans hab, hRest⟩

theorem card_denseTemporaryBetween_le_add (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (start middle finish : P.DenseState j) (cutoff : ℕ)
    (hExtends : ∀ w c, middle.paint w = some c → finish.paint w = some c) :
    (P.denseTemporaryBetween label paint j start finish cutoff).card ≤
      (P.denseTemporaryBetween label paint j start middle cutoff).card +
        (P.denseTemporaryBetween label paint j middle finish cutoff).card := by
  classical
  refine (Finset.card_le_card (t :=
    P.denseTemporaryBetween label paint j start middle cutoff ∪
      P.denseTemporaryBetween label paint j middle finish cutoff) ?_).trans (Finset.card_union_le _ _)
  intro v hv
  obtain ⟨hDegree, hStart, c, hColor, hUnsafe⟩ :=
    (P.mem_denseTemporaryBetween label paint j start finish cutoff v).mp hv
  cases hMiddle : middle.paint v.1 with
  | none =>
    exact Finset.mem_union_right _ ((P.mem_denseTemporaryBetween label paint j middle finish cutoff v).mpr
      ⟨hDegree, hMiddle, c, hColor, hUnsafe⟩)
  | some a =>
    have ha : a = c := Option.some.inj ((hExtends v.1 a hMiddle).symm.trans hColor)
    subst a
    exact Finset.mem_union_left _ ((P.mem_denseTemporaryBetween label paint j start middle cutoff v).mpr
      ⟨hDegree, hStart, c, hMiddle, hUnsafe⟩)

theorem denseTemporaryBetween_self (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (s : P.DenseState j) (cutoff : ℕ) : P.denseTemporaryBetween label paint j s s cutoff = ∅ := by
  ext v
  simp only [P.mem_denseTemporaryBetween label paint j s s cutoff, Finset.notMem_empty, iff_false]
  rintro ⟨_, hNone, _, hSome, _⟩
  rw [hNone] at hSome
  cases hSome

open Classical in
theorem card_denseTemporaryBetween_advance (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group) (s : P.DenseState j)
    (cutoff threshold : ℕ) (adjusted : P.Slot j → Finset (Fin (d + 1)))
    (out : RoundOutcome s.slots s.colors) (hUncolored : ∀ w, s.paint w = none ↔ w ∈ s.slots) :
    let next := s.advance (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
      (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold adjusted out
    ((P.denseTemporaryBetween label paint j s next cutoff).card : ℝ) =
      P.denseStateRoundExternalConflicts label paint j s cutoff threshold adjusted out := by
  classical
  dsimp only
  unfold denseStateRoundExternalConflicts
  rw [P.roundExternalConflictCount_eq_card_vertices]
  let kept := roundKeptSlots (W := s.slots) (U := s.colors)
    (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
    (fun e => e.val.2) (fun e => label e.val.2 e.val.1) s.recorded threshold adjusted out
  let next := s.advance (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
    (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold adjusted out
  let vertices := (Finset.univ : Finset (P.RoundVertex j s.slots)).filter fun v =>
    outsideDegree G (P.block j) v.2.val ≤ cutoff ∧
      ¬ externalColorSafe G (fun w => (P.classOf w).1) label paint v.2.val (out.1 v.1).val ∧ v.1 ∈ kept
  let lift : P.RoundVertex j s.slots → P.GroupVertex j := fun v => ⟨v.1.val, v.2⟩
  have hInject : Function.Injective lift := by
    rintro ⟨w, v⟩ ⟨u, z⟩ he
    have hw : w = u := Subtype.ext (congrArg Sigma.fst he)
    subst u
    have hv : v = z := Subtype.ext (congrArg (fun t : P.GroupVertex j => t.2.val) he)
    subst z
    rfl
  let emb : P.RoundVertex j s.slots ↪ P.GroupVertex j := ⟨lift, hInject⟩
  have hMap : vertices.map emb = P.denseTemporaryBetween label paint j s next cutoff := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨hDegree, hUnsafe, hKept⟩ := (Finset.mem_filter.mp hw).2
      exact (P.mem_denseTemporaryBetween label paint j s next cutoff (emb w)).mpr
        ⟨hDegree, (hUncolored w.1.val).mpr w.1.property, (out.1 w.1).val,
          colorAfterRound_of_pick out.1 kept s.paint w.1 hKept, hUnsafe⟩
    · intro hv
      obtain ⟨hDegree, hNone, c, hSome, hUnsafe⟩ :=
        (P.mem_denseTemporaryBetween label paint j s next cutoff v).mp hv
      let w : s.slots := ⟨v.1, (hUncolored v.1).mp hNone⟩
      have hUsed : v.1 ∈ usedSlots kept := by
        by_contra hn
        change colorAfterRound out.1 kept s.paint v.1 = some c at hSome
        rw [colorAfterRound, if_neg hn, hNone] at hSome
        cases hSome
      obtain ⟨z, hz, hEq⟩ := mem_usedSlots.mp hUsed
      have hw : w ∈ kept := (Subtype.ext hEq : z = w) ▸ hz
      have hColor : (out.1 w).val = c := Option.some.inj
        ((colorAfterRound_of_pick out.1 kept s.paint w hw).symm.trans hSome)
      refine Finset.mem_map.mpr ⟨⟨w, v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact ⟨hDegree, hColor.symm ▸ hUnsafe, hw⟩
      · cases v
        rfl
  have h := (Finset.card_map emb).symm.trans (congrArg Finset.card hMap)
  exact_mod_cast h.symm

/-- For any fixed exterior, the group can reach the stopping size while
charging weighted new temporary vertices to the starting conflict density. -/
theorem exists_denseState_below_cutoff_with_weighted_external_budget (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (initial : P.DenseState j) (baseline : Finset (P.InternalArc j))
    (cutoffs : Finset ℕ) (weight : ℕ → ℝ) (hWeight : ∀ a ∈ cutoffs, 0 ≤ weight a)
    (threshold poolCutoff : ℕ) (κ : ℝ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (valid : initial.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hThreshold : 1601 ≤ threshold) (hCutoff : 10000 ≤ poolCutoff)
    (hκ : 0 ≤ κ) (hScale : 400000 * κ ≤ Real.sqrt poolCutoff)
    (hInvariant : P.DenseStateEnvelope label j initial κ)
    (hBudget : ∀ n, poolCutoff ≤ n → n ≤ initial.colors.card →
      denseRoundFailureBudget n (P.block j).card threshold
        (κ * Real.sqrt n / 2) (κ * Real.sqrt n / 2) ≤ 1 / 4) :
    ∃ final : P.DenseState j, final.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold ∧
      (∀ w c, initial.paint w = some c → final.paint w = some c) ∧
      final.colors.card < poolCutoff ∧ P.DenseStateEnvelope label j final κ ∧
      final.rawPalette ⊆ initial.rawPalette ∧
      (∑ a ∈ cutoffs, weight a * ((P.denseTemporaryBetween label paint j initial final a).card : ℝ)) +
        2 * (∑ a ∈ cutoffs, weight a * P.denseStateExternalConflictDensity label paint j final a) ≤
          2 * (∑ a ∈ cutoffs, weight a * P.denseStateExternalConflictDensity label paint j initial a) := by
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  let density (s : P.DenseState j) :=
    ∑ a ∈ cutoffs, weight a * P.denseStateExternalConflictDensity label paint j s a
  let added (s final : P.DenseState j) :=
    ∑ a ∈ cutoffs, weight a * ((P.denseTemporaryBetween label paint j s final a).card : ℝ)
  have iterate (n : ℕ) : ∀ s : P.DenseState j, s.colors.card = n → n ≤ initial.colors.card →
      s.Valid arcs baseline source target arcColor threshold → P.DenseStateEnvelope label j s κ →
      ∃ final : P.DenseState j, final.Valid arcs baseline source target arcColor threshold ∧
        (∀ w c, s.paint w = some c → final.paint w = some c) ∧ final.colors.card < poolCutoff ∧
        P.DenseStateEnvelope label j final κ ∧ final.rawPalette ⊆ s.rawPalette ∧
        added s final + 2 * density final ≤ 2 * density s := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs hUpper hsValid hsInvariant
      by_cases hStop : n < poolCutoff
      · refine ⟨s, hsValid, fun _ _ h => h, by omega, hsInvariant, Set.Subset.rfl, ?_⟩
        simp [added, P.denseTemporaryBetween_self label paint j s]
      have hn : poolCutoff ≤ s.colors.card := by omega
      have hSize : 10000 ≤ s.colors.card := hCutoff.trans hn
      have hS : 400000 * κ ≤ Real.sqrt s.colors.card :=
        hScale.trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn))
      have hB : denseRoundFailureBudget s.slots.card (P.block j).card threshold
          (κ * Real.sqrt s.colors.card / 2) (κ * Real.sqrt s.colors.card / 2) ≤ 1 / 4 := by
        rw [hsValid.card_eq, hs]
        exact hBudget n (by omega) hUpper
      obtain ⟨adjusted, out, nextValid, hPaint, _, hShrinks, nextInv, hCost⟩ :=
        P.exists_denseState_advance_with_weighted_external_envelope label paint j s baseline cutoffs weight hWeight
          threshold κ proper symmetric hsValid hThreshold hSize hκ hS hsInvariant hB
      let next := s.advance arcs source target arcColor threshold adjusted out
      have hPalette : next.rawPalette = s.rawPalette :=
        s.rawPalette_advance arcs source target arcColor threshold adjusted out
          (fun w hw => (hsValid.uncolored w).mpr hw)
      have hStrict : next.colors.card < s.colors.card := by
        have hSize' : (0 : ℝ) < s.colors.card := by exact_mod_cast (show 0 < s.colors.card by omega)
        change (next.colors.card : ℝ) ≤ (s.colors.card : ℝ) / 8 at hShrinks
        exact_mod_cast (show (next.colors.card : ℝ) < (s.colors.card : ℝ) by linarith)
      obtain ⟨final, hFinal, hExtends, hFinalSize, hFinalInv, hFinalPalette, hRemaining⟩ :=
        ih next.colors.card (hStrict.trans_le hs.le) next rfl
          (hStrict.le.trans (hs.le.trans hUpper)) nextValid nextInv
      refine ⟨final, hFinal, fun w c h => hExtends w c (hPaint w c h), hFinalSize, hFinalInv,
        hPalette ▸ hFinalPalette, ?_⟩
      have hAdd : added s final ≤ added s next + added next final := by
        dsimp only [added]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a ha => ?_
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (hWeight a ha)
        exact_mod_cast P.card_denseTemporaryBetween_le_add label paint j s next final a hExtends
      have hStep : added s next + 2 * density next ≤ 2 * density s := by
        dsimp only [added, density]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)).trans hCost
        have hEq := P.card_denseTemporaryBetween_advance label paint j s a threshold adjusted out
          hsValid.uncolored
        change ((P.denseTemporaryBetween label paint j s next a).card : ℝ) =
          P.denseStateRoundExternalConflicts label paint j s a threshold adjusted out at hEq
        rw [hEq]
        ring
      linarith only [hAdd, hStep, hRemaining]
  exact iterate initial.colors.card initial rfl le_rfl valid hInvariant

theorem denseStateExternalConflictDensity_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (s : P.DenseState j) (degreeCutoff : ℕ) (hCard : s.slots.card = s.colors.card) :
    P.denseStateExternalConflictDensity label paint j s degreeCutoff ≤ 4 * (degreeCutoff : ℝ) := by
  unfold denseStateExternalConflictDensity
  by_cases hz : s.colors.card = 0
  · simp [hz]
  · have hPos : 0 < (s.colors.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply (div_le_iff₀ hPos).mpr
    have h := P.card_roundExternalConflictPairs_le_pool label paint j s.slots s.colors degreeCutoff
    rw [hCard, Nat.mul_comm s.colors.card] at h
    exact_mod_cast h

/-- One outcome reaches the logarithmic stopping size and controls the
weighted sum of the temporary counts over the specified cutoffs. -/
theorem exists_denseState_below_logarithmic_cutoff_with_weighted_external_budget (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (initial : P.DenseState j) (baseline : Finset (P.InternalArc j))
    (cutoffs : Finset ℕ) (weight : ℕ → ℝ) (hWeight : ∀ a ∈ cutoffs, 0 ≤ weight a) (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (valid : initial.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hThreshold : 1601 ≤ threshold)
    (hInitial : (P.denseStateForbiddenCap label j initial : ℝ) +
      50 * (P.denseStatePotentialCap label j initial : ℝ) ≤ (3 / 100 : ℝ) * initial.colors.card) :
    ∃ final : P.DenseState j, final.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold ∧
      (∀ w c, initial.paint w = some c → final.paint w = some c) ∧
      final.colors.card < denseRoundStoppingSize initial.colors.card (P.block j).card threshold ∧
      final.rawPalette ⊆ initial.rawPalette ∧
      (∑ a ∈ cutoffs, weight a * ((P.denseTemporaryBetween label paint j initial final a).card : ℝ)) ≤
        8 * ∑ a ∈ cutoffs, weight a * (a : ℝ) := by
  let pool := initial.colors.card
  let vertices := (P.block j).card
  let κ := denseRoundLogScale pool vertices threshold
  let cutoff := denseRoundStoppingSize pool vertices threshold
  have hκ : 0 ≤ κ := by dsimp [κ, denseRoundLogScale]; positivity
  have hCutoff : 10000 ≤ cutoff := le_max_left _ _
  have hScale : 400000 * κ ≤ Real.sqrt cutoff := by
    apply Real.le_sqrt_of_sq_le
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 10000 _))
  have hInvariant : P.DenseStateEnvelope label j initial κ :=
    hInitial.trans (le_add_of_nonneg_right (by positivity))
  have hBudget (n : ℕ) (hn : cutoff ≤ n) (hnPool : n ≤ pool) :
      denseRoundFailureBudget n vertices threshold (κ * Real.sqrt n / 2) (κ * Real.sqrt n / 2) ≤ 1 / 4 :=
    denseRoundFailureBudget_le_quarter n pool vertices threshold (by omega) hnPool (by omega)
  obtain ⟨final, hValid, hExtends, hSize, _, hPalette, hCost⟩ :=
    P.exists_denseState_below_cutoff_with_weighted_external_budget label paint j initial baseline cutoffs
      weight hWeight threshold cutoff κ proper symmetric valid hThreshold hCutoff hκ hScale hInvariant hBudget
  have hDensity : (∑ a ∈ cutoffs, weight a * P.denseStateExternalConflictDensity label paint j initial a) ≤
      4 * ∑ a ∈ cutoffs, weight a * (a : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (P.denseStateExternalConflictDensity_le label paint j initial a valid.card_eq) (hWeight a ha)
  have hFinalDensity : 0 ≤
      ∑ a ∈ cutoffs, weight a * P.denseStateExternalConflictDensity label paint j final a :=
    Finset.sum_nonneg fun a ha => mul_nonneg (hWeight a ha) (by
      unfold denseStateExternalConflictDensity
      positivity)
  refine ⟨final, hValid, hExtends, hSize, hPalette, ?_⟩
  linarith only [hCost, hDensity, hFinalDensity]

/-- The Phase 1 sampler supplies the initial cap for the iteration
with an external conflict budget. -/
theorem exists_denseState_from_initial_with_external_budget (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) (degreeCutoff threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 0 < d) (hSeed : (seed j).card = d / 5000)
    (hCap : ∀ v ∈ P.block j, ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
      3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ)) :
    let initial := P.initialDenseState label gap limit F seed sample j
    let baseline := P.phaseOneInternalRejects label gap limit F seed sample j
    ∃ final : P.DenseState j, final.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold ∧
      (∀ w c, initial.paint w = some c → final.paint w = some c) ∧
      final.colors.card < denseRoundStoppingSize initial.colors.card (P.block j).card threshold ∧
      final.rawPalette ⊆ initial.rawPalette ∧
      (P.denseTemporaryBetween label paint j initial final degreeCutoff).card ≤ 8 * degreeCutoff := by
  obtain ⟨final, hValid, hExtends, hSize, hPalette, hCost⟩ :=
    P.exists_denseState_below_logarithmic_cutoff_with_weighted_external_budget label paint j _ _
      {degreeCutoff} (fun _ => 1) (by simp) threshold proper symmetric
      (P.initialDenseState_valid label gap limit F seed sample j threshold (by omega))
      hThreshold (P.initialDenseState_cap_le_pool label gap limit F seed sample j hd hSeed hCap)
  refine ⟨final, hValid, hExtends, hSize, hPalette, ?_⟩
  simp only [Finset.sum_singleton, one_mul] at hCost
  exact_mod_cast hCost

/-- With the exterior fixed, one Phase 2 outcome controls every positive
cutoff up to `d`. Comparing each cutoff with the next power of two keeps
the number of tests logarithmic in the degree. -/
theorem exists_denseState_from_initial_with_dyadic_external_budget (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 0 < d) (hSeed : (seed j).card = d / 5000)
    (hCap : ∀ v ∈ P.block j, ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
      3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ)) :
    let initial := P.initialDenseState label gap limit F seed sample j
    let baseline := P.phaseOneInternalRejects label gap limit F seed sample j
    ∃ final : P.DenseState j, final.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold ∧
      (∀ w c, initial.paint w = some c → final.paint w = some c) ∧
      final.colors.card < denseRoundStoppingSize initial.colors.card (P.block j).card threshold ∧
      final.rawPalette ⊆ initial.rawPalette ∧
      ∀ a, 0 < a → a ≤ d →
        (P.denseTemporaryBetween label paint j initial final a).card ≤ 16 * (Nat.clog 2 d + 1) * a := by
  let initial := P.initialDenseState label gap limit F seed sample j
  let m := Nat.clog 2 d + 1
  let cutoffs := (Finset.range m).image (fun k => 2 ^ k)
  let weight (a : ℕ) : ℝ := 1 / (a : ℝ)
  have hPositive (a : ℕ) (ha : a ∈ cutoffs) : 0 < a := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    positivity
  obtain ⟨final, hValid, hExtends, hSize, hPalette, hCost⟩ :=
    P.exists_denseState_below_logarithmic_cutoff_with_weighted_external_budget label paint j _ _
      cutoffs weight (fun a _ => by dsimp [weight]; positivity) threshold proper symmetric
      (P.initialDenseState_valid label gap limit F seed sample j threshold (by omega))
      hThreshold (P.initialDenseState_cap_le_pool label gap limit F seed sample j hd hSeed hCap)
  let count (a : ℕ) := (P.denseTemporaryBetween label paint j initial final a).card
  have hSum : (∑ a ∈ cutoffs, weight a * (a : ℝ)) = cutoffs.card := by
    calc
      _ = ∑ _ ∈ cutoffs, (1 : ℝ) :=
        Finset.sum_congr rfl fun a ha => by
          have hA : 0 < (a : ℝ) := Nat.cast_pos.mpr (hPositive a ha)
          simp only [weight, one_div, inv_mul_cancel₀ hA.ne']
      _ = _ := by simp
  rw [hSum] at hCost
  have hCard : cutoffs.card ≤ m := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hPer (a : ℕ) (ha : a ∈ cutoffs) : count a ≤ 8 * m * a := by
    have hNonneg (k : ℕ) (_ : k ∈ cutoffs) : 0 ≤ weight k * (count k : ℝ) := by
      dsimp only [weight]
      positivity
    have hTerm : weight a * (count a : ℝ) ≤
        ∑ k ∈ cutoffs, weight k * (count k : ℝ) :=
      Finset.single_le_sum hNonneg ha
    have hBound : weight a * (count a : ℝ) ≤ 8 * (m : ℝ) :=
      (hTerm.trans hCost).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCard) (by norm_num))
    have hA : 0 < (a : ℝ) := Nat.cast_pos.mpr (hPositive a ha)
    dsimp only [weight] at hBound
    rw [one_div_mul_eq_div] at hBound
    exact_mod_cast (div_le_iff₀ hA).mp hBound
  refine ⟨final, hValid, hExtends, hSize, hPalette, ?_⟩
  intro a ha had
  let k := Nat.clog 2 a
  have hk : 2 ^ k ∈ cutoffs := Finset.mem_image.mpr
    ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.clog_mono_right 2 had)), rfl⟩
  have hLow : a ≤ 2 ^ k := Nat.le_pow_clog (by decide) a
  have hHigh : 2 ^ k ≤ 2 * a := by
    by_cases hOne : a ≤ 1
    · have hkZero : k = 0 := Nat.clog_of_right_le_one hOne 2
      rw [hkZero, pow_zero]
      omega
    · have hPred : 2 ^ k.pred < a := Nat.pow_pred_clog_lt_self (by decide) (by omega)
      have hKPos : 0 < k := Nat.clog_pos (by decide) (by omega)
      rw [← Nat.succ_pred_eq_of_pos hKPos, pow_succ]
      exact (Nat.mul_le_mul_right 2 hPred.le).trans_eq (Nat.mul_comm _ _)
  calc
    count a ≤ count (2 ^ k) :=
      Finset.card_le_card (P.denseTemporaryBetween_mono label paint j initial final hLow)
    _ ≤ 8 * m * (2 ^ k) := hPer _ hk
    _ ≤ 8 * m * (2 * a) := Nat.mul_le_mul_left _ hHigh
    _ = _ := by dsimp only [m]; ring

end MolloyReed.RandomClassColors.InitialClassPartition
