import PhaseTwoExternalIteration
import PhaseTwoExternalColorBudget

/-! An ordered Phase 2 cleanup charges conflicts between newly painted groups
to the later group, which can see the earlier group's completed paint. -/

namespace MolloyReed.DenseColoring

open MolloyReed.Sparsification

section Paint

variable {V J C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (group : V → J) (rank : J → ℕ) (label : V → V → C)

/-- At the group being processed and at earlier groups use the new raw paint.
At later groups use the Phase 1 raw paint. -/
def phaseTwoPaintThrough (before after : V → Option C) (j : J) (v : V) : Option C :=
  if rank (group v) ≤ rank j then after v else before v

/-- Each group checks newly painted colors against the exterior available when it was processed. -/
noncomputable def orderedPhaseTwoTruePaint (oldTrue before after : V → Option C) (v : V) : Option C :=
  phaseTwoTruePaint G group label oldTrue before (phaseTwoPaintThrough group rank before after (group v)) v

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
private theorem extends_phaseTwoPaintThrough (before after : V → Option C)
    (hAfter : Extends before after) (j : J) :
    Extends before (phaseTwoPaintThrough group rank before after j) := by
  intro v c h
  unfold phaseTwoPaintThrough
  split
  · exact hAfter v c h
  · exact h

omit [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
theorem orderedPhaseTwoTruePaint_extends (oldTrue before after : V → Option C)
    (hBefore : Extends oldTrue before) :
    Extends oldTrue (orderedPhaseTwoTruePaint G group rank label oldTrue before after) := by
  intro v c h
  exact phaseTwoTruePaint_extends G group label oldTrue before _ hBefore v c h

omit [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
theorem orderedPhaseTwoTruePaint_assigns (oldTrue before after : V → Option C)
    (hBefore : Extends oldTrue before) (hAfter : Extends before after) {v : V} {c : C}
    (h : orderedPhaseTwoTruePaint G group rank label oldTrue before after v = some c) :
    after v = some c := by
  have hOwn := phaseTwoTruePaint_assigns G group label oldTrue before _ hBefore
    (extends_phaseTwoPaintThrough group rank before after hAfter (group v)) h
  simpa only [phaseTwoPaintThrough, le_refl, if_pos] using hOwn

omit [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
theorem orderedPhaseTwoTruePaint_proper (oldTrue before after : V → Option C)
    (hBefore : Extends oldTrue before) (hAfter : Extends before after) (hProper : Proper G oldTrue)
    (hInternal : ∀ v w c, G.Adj v w → group v = group w → after v = some c → after w ≠ some c) :
    Proper G (orderedPhaseTwoTruePaint G group rank label oldTrue before after) := by
  have hChecked (v w : V) (c : C) (hAdj : G.Adj v w) (hDiff : group v ≠ group w)
      (hv : orderedPhaseTwoTruePaint G group rank label oldTrue before after v = some c)
      (hw : orderedPhaseTwoTruePaint G group rank label oldTrue before after w = some c)
      (hNewV : before v = none) (hSeen : rank (group w) ≤ rank (group v) ∨ before w ≠ none) : False := by
    have hSafe := externalColorSafe_of_phaseTwoTruePaint G group label oldTrue before _ hNewV hv
    apply (hSafe w hAdj hDiff).1
    by_cases hRank : rank (group w) ≤ rank (group v)
    · rw [phaseTwoPaintThrough, if_pos hRank]
      exact orderedPhaseTwoTruePaint_assigns G group rank label oldTrue before after hBefore hAfter hw
    · rw [phaseTwoPaintThrough, if_neg hRank]
      have hOld := hSeen.resolve_left hRank
      rw [orderedPhaseTwoTruePaint, phaseTwoTruePaint, if_neg hOld] at hw
      exact hBefore w c hw
  intro v w c hAdj hv hw
  by_cases hSame : group v = group w
  · exact hInternal v w c hAdj hSame
      (orderedPhaseTwoTruePaint_assigns G group rank label oldTrue before after hBefore hAfter hv)
      (orderedPhaseTwoTruePaint_assigns G group rank label oldTrue before after hBefore hAfter hw)
  by_cases hNewV : before v = none
  · by_cases hNewW : before w = none
    · rcases le_total (rank (group w)) (rank (group v)) with hRank | hRank
      · exact hChecked v w c hAdj hSame hv hw hNewV (Or.inl hRank)
      · exact hChecked w v c hAdj.symm (Ne.symm hSame) hw hv hNewW (Or.inl hRank)
    · exact hChecked v w c hAdj hSame hv hw hNewV (Or.inr hNewW)
  · by_cases hNewW : before w = none
    · exact hChecked w v c hAdj.symm (Ne.symm hSame) hw hv hNewW (Or.inr hNewV)
    · rw [orderedPhaseTwoTruePaint, phaseTwoTruePaint, if_neg hNewV] at hv
      rw [orderedPhaseTwoTruePaint, phaseTwoTruePaint, if_neg hNewW] at hw
      exact hProper v w c hAdj hv hw

/-- The ordered cleanup excludes every new external reject. -/
theorem card_incomingRejects_orderedPhaseTwoTruePaint_le (oldTrue before after : V → Option C)
    (hBefore : Extends oldTrue before) (hAfter : Extends before after) (v : V) :
    (incomingRejects G label (orderedPhaseTwoTruePaint G group rank label oldTrue before after) v).card ≤
      (incomingRejects G label before v).card + (phaseTwoInternalNewRejects G group label before after v).card := by
  classical
  refine (Finset.card_le_card (t := incomingRejects G label before v ∪
    phaseTwoInternalNewRejects G group label before after v) ?_).trans (Finset.card_union_le _ _)
  intro w hw
  obtain ⟨hAdj, hAssign⟩ := Finset.mem_filter.mp hw
  by_cases hNew : before w = none
  · have hAfterColor :=
      orderedPhaseTwoTruePaint_assigns G group rank label oldTrue before after hBefore hAfter hAssign
    have hSafe := externalColorSafe_of_phaseTwoTruePaint G group label oldTrue before _ hNew hAssign
    have hSame : group w = group v := by
      by_contra hDiff
      exact (hSafe v ((G.mem_neighborFinset _ _).mp hAdj).symm hDiff).2 rfl
    exact Finset.mem_union_right _ ((mem_phaseTwoInternalNewRejects G group label before after v w).mpr
      ⟨Finset.mem_filter.mpr ⟨hAdj, hAfterColor⟩, hNew, hSame⟩)
  · rw [orderedPhaseTwoTruePaint, phaseTwoTruePaint, if_neg hNew] at hAssign
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAdj, hBefore w _ hAssign⟩)

end Paint

/-- Choose values in a finite order when the test for each value only
reads earlier choices and always admits a value. -/
theorem exists_ordered_groupChoices {J : Type*} [Fintype J] [DecidableEq J]
    {S : J → Type*} (order : J ≃ Fin (Fintype.card J)) (initial : ∀ j, S j)
    (valid : ∀ j, (∀ i, S i) → S j → Prop)
    (hLocal : ∀ j (left right : ∀ i, S i),
      (∀ i, (order i).val < (order j).val → left i = right i) → ∀ s, valid j left s → valid j right s)
    (hChoose : ∀ j current, ∃ s, valid j current s) :
    ∃ state, ∀ j, valid j state (state j) := by
  have hPrefix (k : ℕ) (hk : k ≤ Fintype.card J) :
      ∃ state, ∀ j, (order j).val < k → valid j state (state j) := by
    induction k with
    | zero => exact ⟨initial, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨current, hCurrent⟩ := ih (Nat.le_of_succ_le hk)
      let j := order.symm ⟨k, hk⟩
      have hj : (order j).val = k := congrArg Fin.val (order.apply_symm_apply ⟨k, hk⟩)
      obtain ⟨s, hs⟩ := hChoose j current
      let next := Function.update current j s
      have hEarlier (i : J) (hi : (order i).val < k) : current i = next i := by
        have hNe : i ≠ j := fun he => (Nat.ne_of_lt hi) (he ▸ hj)
        exact (Function.update_of_ne hNe s current).symm
      refine ⟨next, fun i hi => ?_⟩
      by_cases hEq : i = j
      · subst i
        rw [show next j = s from Function.update_self j s current]
        exact hLocal j current next (fun u hu => hEarlier u (hj ▸ hu)) s hs
      · have hNe : (order i).val ≠ k :=
          fun h => hEq (order.injective (Fin.ext (h.trans hj.symm)))
        have hi' : (order i).val < k := by omega
        rw [← hEarlier i hi']
        exact hLocal i current next (fun u hu => hEarlier u (hu.trans hi')) (current i) (hCurrent i hi')
  obtain ⟨state, hs⟩ := hPrefix (Fintype.card J) le_rfl
  exact ⟨state, fun j => hs j (order j).isLt⟩

end MolloyReed.DenseColoring

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

private theorem denseTemporaryBetween_eq_of_external_eq (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (first second : V → Option (Fin (d + 1))) (j : P.Group)
    (start finish : P.DenseState j) (a : ℕ)
    (hAgree : ∀ v ∈ P.block j, ∀ w, G.Adj v w → (P.classOf v).1 ≠ (P.classOf w).1 →
      first w = second w) :
    P.denseTemporaryBetween label first j start finish a =
      P.denseTemporaryBetween label second j start finish a := by
  ext u
  have hMember : u.2.val ∈ P.block j := (P.memBlock j _).mpr
    (congrArg Sigma.fst (P.belongs ⟨j, u.1⟩ u.2.val u.2.property))
  have hSafe (c : Fin (d + 1)) :
      externalColorSafe G (fun v => (P.classOf v).1) label first u.2.val c ↔
        externalColorSafe G (fun v => (P.classOf v).1) label second u.2.val c := by
    rw [externalColorSafe_iff_notMem_externalColorList, externalColorSafe_iff_notMem_externalColorList,
      externalColorList_eq_of_external_eq G _ label first second _ (hAgree _ hMember)]
  simp only [mem_denseTemporaryBetween, hSafe]

set_option maxHeartbeats 1000000 in
/-- Process the groups in order and charge a conflict between new colors
to the later group. This gives a proper extension of the Phase 1 paint
and controls the same logarithmic temporary budget in every dense group. -/
theorem exists_ordered_phaseTwoTruePaint_with_dyadic_external_budgets_of_initialPaint (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (threshold : ℕ)
    (order : P.Group ≃ Fin (Fintype.card P.Group))
    (oldTrue : V → Option (Fin (d + 1)))
    (hBefore : Extends oldTrue (P.initialPrunedVertexPaint label gap limit F seed sample))
    (hOldProper : Proper G oldTrue)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 0 < d) (hF : 0 < F)
    (hSeed : ∀ j, P.dense j → (seed j).card = d / 5000)
    (hCap : ∀ j, P.dense j → ∀ v ∈ P.block j,
      ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
        3 * ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ)) :
    ∃ state : ∀ j, P.DenseState j,
      let groups := fun v => (P.classOf v).1
      let rank := fun j => (order j).val
      let before := P.initialPrunedVertexPaint label gap limit F seed sample
      let after := P.assembledDensePaint state
      let paint := orderedPhaseTwoTruePaint G groups rank label oldTrue before after
      (∀ j, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j (state j)) ∧
      Extends oldTrue paint ∧ Proper G paint ∧
      (∀ v, (incomingRejects G label paint v).card < 2 * (101 + F) * (20000 * F ^ 2) + threshold) ∧
      ∀ j, P.dense j → ∀ a, 0 < a → a ≤ d →
        (P.denseTemporaryBetween label (phaseTwoPaintThrough groups rank before after j) j
          (P.initialDenseState label gap limit F seed sample j) (state j) a).card ≤
            16 * (Nat.clog 2 d + 1) * a := by
  classical
  let groups := fun v => (P.classOf v).1
  let rank := fun j => (order j).val
  let initial := P.initialDenseState label gap limit F seed sample
  let before := P.initialPrunedVertexPaint label gap limit F seed sample
  let exterior (j : P.Group) (current : ∀ i, P.DenseState i) :=
    phaseTwoPaintThrough groups rank before (P.assembledDensePaint current) j
  let valid (j : P.Group) (current : ∀ i, P.DenseState i) (final : P.DenseState j) :=
    P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j final ∧
      (P.dense j → ∀ a, 0 < a → a ≤ d →
        (P.denseTemporaryBetween label (exterior j current) j (initial j) final a).card ≤
          16 * (Nat.clog 2 d + 1) * a)
  have hLocal (j : P.Group) (left right : ∀ i, P.DenseState i)
      (agree : ∀ i, (order i).val < (order j).val → left i = right i)
      (final : P.DenseState j) (hValid : valid j left final) : valid j right final := by
    refine ⟨hValid.1, fun hj a ha had => ?_⟩
    have hEq := P.denseTemporaryBetween_eq_of_external_eq label (exterior j left) (exterior j right) j
      (initial j) final a
    rw [← hEq]
    · exact hValid.2 hj a ha had
    · intro v hv w _ hDiff
      have hvGroup := (P.memBlock j v).mp hv
      have hwGroup : j ≠ groups w := hvGroup ▸ hDiff
      dsimp only [exterior, phaseTwoPaintThrough]
      split_ifs with hSeen
      · have hUnequal : rank (groups w) ≠ rank j :=
          fun e => hwGroup ((order.injective (Fin.ext e)).symm)
        have hwEarlier := lt_of_le_of_ne hSeen hUnequal
        exact congrArg (fun s : P.DenseState (P.classOf w).1 => s.paint (P.classOf w).2)
          (agree (groups w) hwEarlier)
      · rfl
  have hChoose (j : P.Group) (current : ∀ i, P.DenseState i) : ∃ final, valid j current final := by
    by_cases hj : P.dense j
    · have hCap' (v : V) (hv : v ∈ P.block j) :
          ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
            3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) := by
        rw [hSeed j hj]
        exact hCap j hj v hv
      obtain ⟨final, hValid, hExtends, hSize, hPalette, hBound⟩ :=
        P.exists_denseState_from_initial_with_dyadic_external_budget label (exterior j current)
          gap limit F seed sample j threshold proper symmetric hThreshold hd (hSeed j hj) hCap'
      exact ⟨final, ⟨hValid, hExtends, fun _ => hValid.card_eq ▸ hSize, hPalette⟩, fun _ => hBound⟩
    · exact ⟨initial j, ⟨P.initialDenseState_valid label gap limit F seed sample j threshold (by omega),
        fun _ _ h => h, fun h => (hj h).elim, Set.Subset.rfl⟩, fun h => (hj h).elim⟩
  obtain ⟨state, hs⟩ := exists_ordered_groupChoices order initial valid hLocal hChoose
  let after := P.assembledDensePaint state
  have hAfter : Extends before after := fun v c h => (hs (groups v)).1.2.1 (P.classOf v).2 c h
  have hInternal := P.assembledDensePaint_internal_proper state
    (fun j _ _ _ h h' => (hs j).1.1.injective h h')
  refine ⟨state, fun j => (hs j).1, orderedPhaseTwoTruePaint_extends G groups rank label oldTrue before after hBefore,
    orderedPhaseTwoTruePaint_proper G groups rank label oldTrue before after hBefore hAfter hOldProper hInternal,
    ?_, fun j => (hs j).2⟩
  intro v
  exact (card_incomingRejects_orderedPhaseTwoTruePaint_le G groups rank label oldTrue before after
    hBefore hAfter v).trans_lt (Nat.add_lt_add
      (P.card_incomingRejects_initialPrunedVertexPaint_lt label gap limit F hF symmetric seed sample v)
      (P.card_phaseTwoInternalNewRejects_assembledDensePaint_lt label gap limit F seed sample
        state threshold (fun j => (hs j).1.1) v))

/-- Ordered Phase 2 assembly extending the original class-level true paint. -/
theorem exists_ordered_phaseTwoTruePaint_with_dyadic_external_budgets (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (threshold : ℕ)
    (order : P.Group ≃ Fin (Fintype.card P.Group))
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 0 < d) (hF : 0 < F)
    (hSeed : ∀ j, P.dense j → (seed j).card = d / 5000)
    (hCap : ∀ j, P.dense j → ∀ v ∈ P.block j,
      ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
        3 * ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ)) :
    ∃ state : ∀ j, P.DenseState j,
      let groups := fun v => (P.classOf v).1
      let rank := fun j => (order j).val
      let before := P.initialPrunedVertexPaint label gap limit F seed sample
      let after := P.assembledDensePaint state
      let oldTrue := P.initialTruePaint label gap limit F seed sample
      let paint := orderedPhaseTwoTruePaint G groups rank label oldTrue before after
      (∀ j, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j (state j)) ∧
      Extends oldTrue paint ∧ Proper G paint ∧
      (∀ v, (incomingRejects G label paint v).card < 2 * (101 + F) * (20000 * F ^ 2) + threshold) ∧
      ∀ j, P.dense j → ∀ a, 0 < a → a ≤ d →
        (P.denseTemporaryBetween label (phaseTwoPaintThrough groups rank before after j) j
          (P.initialDenseState label gap limit F seed sample j) (state j) a).card ≤
            16 * (Nat.clog 2 d + 1) * a :=
  P.exists_ordered_phaseTwoTruePaint_with_dyadic_external_budgets_of_initialPaint label gap limit F seed
    sample threshold order (P.initialTruePaint label gap limit F seed sample)
    (P.initialTruePaint_extends_to_initialPrunedVertexPaint label gap limit F seed sample)
    (P.initialTruePaint_proper_and_bounded label gap limit F hF symmetric seed sample).1
    proper symmetric hThreshold hd hF hSeed hCap

open scoped Classical in
/-- Within a cutoff, a vertex left uncolored by the ordered cleanup was already
temporary in Phase 1, is still raw-uncolored, or received a new unsafe color. -/
theorem card_uncolored_orderedPhaseTwoTruePaint_le_of_initialPaint (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (threshold : ℕ) (rank : P.Group → ℕ)
    (oldTrue : V → Option (Fin (d + 1)))
    (state : ∀ j, P.DenseState j)
    (hOutcome : ∀ j, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j (state j))
    (j : P.Group) (a : ℕ) :
    let groups := fun v => (P.classOf v).1
    let before := P.initialPrunedVertexPaint label gap limit F seed sample
    let after := P.assembledDensePaint state
    let paint := orderedPhaseTwoTruePaint G groups rank label oldTrue before after
    let oldTemporary := (P.block j).filter
      (fun v => outsideDegree G (P.block j) v ≤ a ∧ before v ≠ none ∧ oldTrue v = none)
    ((P.block j).filter (fun v => outsideDegree G (P.block j) v ≤ a ∧ paint v = none)).card ≤
      oldTemporary.card + (state j).slots.card * 2 +
        (P.denseTemporaryBetween label (phaseTwoPaintThrough groups rank before after j) j
          (P.initialDenseState label gap limit F seed sample j) (state j) a).card := by
  classical
  let groups := fun v => (P.classOf v).1
  let initial := P.initialDenseState label gap limit F seed sample
  let before := P.initialPrunedVertexPaint label gap limit F seed sample
  let after := P.assembledDensePaint state
  let paint := orderedPhaseTwoTruePaint G groups rank label oldTrue before after
  let pending := (P.block j).filter fun v => outsideDegree G (P.block j) v ≤ a ∧ paint v = none
  let oldTemporary := (P.block j).filter
    (fun v => outsideDegree G (P.block j) v ≤ a ∧ before v ≠ none ∧ oldTrue v = none)
  let unmatched := (P.block j).filter fun v => after v = none
  let newTemporary := P.denseTemporaryBetween label (phaseTwoPaintThrough groups rank before after j) j
    (initial j) (state j) a
  let affected := newTemporary.image (fun u => u.2.val)
  have hSubset : pending ⊆ oldTemporary ∪ unmatched ∪ affected := by
    intro v hv
    obtain ⟨hBlock, hDegree, hUncolored⟩ := Finset.mem_filter.mp hv
    change orderedPhaseTwoTruePaint G groups rank label oldTrue before after v = none at hUncolored
    by_cases hNew : before v = none
    · cases hRaw : after v with
      | none =>
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hBlock, hRaw⟩))
      | some c =>
        have hGroup : groups v = j := (P.memBlock j v).mp hBlock
        have hUnsafe : ¬ externalColorSafe G groups label (phaseTwoPaintThrough groups rank before after j) v c := by
          intro hSafe
          have hOwn : phaseTwoPaintThrough groups rank before after (groups v) v = after v := by
            simp only [phaseTwoPaintThrough, le_refl, if_pos]
          rw [orderedPhaseTwoTruePaint, phaseTwoTruePaint, if_pos hNew, hOwn, hRaw, hGroup] at hUncolored
          have hKept : (some c).filter (fun x =>
              decide (externalColorSafe G groups label (phaseTwoPaintThrough groups rank before after j) v x))
                = some c := Option.filter_eq_some_iff.mpr ⟨rfl, decide_eq_true hSafe⟩
          rw [hKept] at hUncolored
          cases hUncolored
        have hClassGroup := (P.memBlock j v).mp hBlock
        generalize hClass : P.classOf v = q at hClassGroup
        obtain ⟨i, w⟩ := q
        change i = j at hClassGroup
        subst i
        let u : P.GroupVertex j := ⟨w, ⟨v, hClass ▸ P.cover v⟩⟩
        have hStart : (initial j).paint w = none :=
          (P.assembledDensePaint_of_class initial hClass.symm).symm.trans hNew
        have hFinish : (state j).paint w = some c :=
          (P.assembledDensePaint_of_class state hClass.symm).symm.trans hRaw
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,
          (P.mem_denseTemporaryBetween label _ j (initial j) (state j) a u).mpr
            ⟨hDegree, hStart, c, hFinish, hUnsafe⟩, rfl⟩)
    · rw [orderedPhaseTwoTruePaint, phaseTwoTruePaint, if_neg hNew] at hUncolored
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hBlock, hDegree, hNew, hUncolored⟩))
  have hUnmatched : unmatched.card ≤ (state j).slots.card * 2 :=
    P.card_unpainted_assembledDensePaint_le state j (fun w => ((hOutcome j).1.uncolored w).mp)
  calc
    pending.card ≤ (oldTemporary ∪ unmatched ∪ affected).card := Finset.card_le_card hSubset
    _ ≤ (oldTemporary ∪ unmatched).card + affected.card := Finset.card_union_le _ _
    _ ≤ oldTemporary.card + (state j).slots.card * 2 + newTemporary.card :=
      Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hUnmatched _))
        Finset.card_image_le

open scoped Classical in
/-- Account for all uncolored vertices when the ordered assembly uses the class-level true paint. -/
theorem card_uncolored_orderedPhaseTwoTruePaint_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (threshold : ℕ) (rank : P.Group → ℕ)
    (state : ∀ j, P.DenseState j)
    (hOutcome : ∀ j, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j (state j))
    (j : P.Group) (a : ℕ) :
    let groups := fun v => (P.classOf v).1
    let before := P.initialPrunedVertexPaint label gap limit F seed sample
    let after := P.assembledDensePaint state
    let oldTrue := P.initialTruePaint label gap limit F seed sample
    let paint := orderedPhaseTwoTruePaint G groups rank label oldTrue before after
    let oldTemporary := (P.block j).filter
      (fun v => outsideDegree G (P.block j) v ≤ a ∧ before v ≠ none ∧ oldTrue v = none)
    ((P.block j).filter (fun v => outsideDegree G (P.block j) v ≤ a ∧ paint v = none)).card ≤
      oldTemporary.card + (state j).slots.card * 2 +
        (P.denseTemporaryBetween label (phaseTwoPaintThrough groups rank before after j) j
          (P.initialDenseState label gap limit F seed sample j) (state j) a).card :=
  P.card_uncolored_orderedPhaseTwoTruePaint_le_of_initialPaint label gap limit F seed sample threshold rank
    (P.initialTruePaint label gap limit F seed sample) state hOutcome j a

end MolloyReed.RandomClassColors.InitialClassPartition
