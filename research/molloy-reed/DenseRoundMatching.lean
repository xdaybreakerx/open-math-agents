import InitialRejects

/-! One round of Phase 2 matches the uncolored slots to unused colors,
screens the proposed rejects, and removes the assignments it retains. -/

namespace MolloyReed.DenseColoring

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

/-- The proposed assignment is supported on the uncolored slots. -/
def proposedColor (matching : W ≃ U) (w : A) : Option C :=
  if h : w ∈ W then some (matching ⟨w, h⟩).val else none

def proposedRejects (matching : W ≃ U) (arcs : Finset E) (source : E → A) (label : E → C) : Finset E :=
  arcs.filter fun e => proposedColor matching (source e) = some (label e)

/-- Screen the matched color, an outcome of the final thinning coin,
and all internal rejects it would cause. -/
noncomputable def keptSlots (matching : W ≃ U) (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (coin : W → Prop) : Finset W :=
  open Classical in
  Finset.univ.filter fun w => coin w ∧ (matching w).val ∉ forbidden w.val ∧
    ∀ e ∈ proposedRejects matching arcs source label, source e = w.val →
      target e ∉ priorRejects.image target ∧
        ((proposedRejects matching arcs source label).filter fun f => target f = target e).card < threshold

omit [DecidableEq E] in
theorem mem_keptSlots (matching : W ≃ U) (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (priorRejects : Finset E) (threshold : ℕ)
    (forbidden : A → Finset C) (coin : W → Prop) (w : W) :
    w ∈ keptSlots matching arcs source target label priorRejects threshold forbidden coin ↔
      coin w ∧ (matching w).val ∉ forbidden w.val ∧
        ∀ e ∈ proposedRejects matching arcs source label, source e = w.val →
          target e ∉ priorRejects.image target ∧
            ((proposedRejects matching arcs source label).filter fun f => target f = target e).card < threshold := by
  classical
  simp only [keptSlots, Finset.mem_filter, Finset.mem_univ, true_and]

def usedSlots (kept : Finset W) : Finset A := kept.map (Function.Embedding.subtype (· ∈ W))

omit [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq V] in
theorem mem_usedSlots {kept : Finset W} {w : A} :
    w ∈ usedSlots kept ↔ ∃ s ∈ kept, s.val = w :=
  Finset.mem_map

def usedColors (matching : W ≃ U) (kept : Finset W) : Finset C :=
  kept.map (matching.toEmbedding.trans (Function.Embedding.subtype (· ∈ U)))

/-- Keep each previously assigned color and install the accepted matches. -/
def colorAfterRound (matching : W ≃ U) (kept : Finset W) (paint : A → Option C) (w : A) : Option C :=
  if w ∈ usedSlots kept then proposedColor matching w else paint w

omit [DecidableEq C] [DecidableEq E] [DecidableEq V] in
theorem colorAfterRound_of_pick (matching : W ≃ U) (kept : Finset W) (paint : A → Option C)
    (w : W) (hw : w ∈ kept) : colorAfterRound matching kept paint w.val = some (matching w).val := by
  have hUsed : w.val ∈ usedSlots kept := Finset.mem_map.mpr ⟨w, hw, rfl⟩
  simp only [colorAfterRound, if_pos hUsed, proposedColor, dif_pos w.property]

omit [DecidableEq C] [DecidableEq E] [DecidableEq V] in
theorem colorAfterRound_extends (matching : W ≃ U) (kept : Finset W) (paint : A → Option C)
    (hUncolored : ∀ w ∈ W, paint w = none) {w : A} {c : C} (h : paint w = some c) :
    colorAfterRound matching kept paint w = some c := by
  have hNotUsed : w ∉ usedSlots kept := by
    intro hw
    obtain ⟨s, _, rfl⟩ := mem_usedSlots.mp hw
    rw [hUncolored s.val s.property] at h
    cases h
  rw [colorAfterRound, if_neg hNotUsed, h]

omit [DecidableEq C] [DecidableEq E] [DecidableEq V] in
theorem colorAfterRound_eq_none_iff (matching : W ≃ U) (kept : Finset W) (paint : A → Option C)
    (hUncolored : ∀ w, paint w = none ↔ w ∈ W) (w : A) :
    colorAfterRound matching kept paint w = none ↔ w ∈ W \ usedSlots kept := by
  by_cases hw : w ∈ usedSlots kept
  · obtain ⟨s, hs, rfl⟩ := mem_usedSlots.mp hw
    simp only [colorAfterRound_of_pick matching kept paint s hs, reduceCtorEq, Finset.mem_sdiff, hw, not_true_eq_false,
      and_false]
  · rw [colorAfterRound, if_neg hw, hUncolored]
    simp only [Finset.mem_sdiff, hw, not_false_eq_true, and_true]

omit [DecidableEq C] [DecidableEq E] [DecidableEq V] in
/-- A bijective matching with unused colors preserves uniqueness of the
color assigned to each class. -/
theorem colorAfterRound_injective (matching : W ≃ U) (kept : Finset W) (paint : A → Option C)
    (hCurrent : ∀ {w z c}, paint w = some c → paint z = some c → w = z)
    (hUnused : ∀ {w c}, paint w = some c → c ∉ U)
    {w z : A} {c : C} (hw : colorAfterRound matching kept paint w = some c)
    (hz : colorAfterRound matching kept paint z = some c) : w = z := by
  by_cases hUsedW : w ∈ usedSlots kept
  · obtain ⟨s, hs, rfl⟩ := mem_usedSlots.mp hUsedW
    rw [colorAfterRound_of_pick matching kept paint s hs] at hw
    have hc : c ∈ U := Option.some.inj hw ▸ (matching s).property
    by_cases hUsedZ : z ∈ usedSlots kept
    · obtain ⟨r, hr, rfl⟩ := mem_usedSlots.mp hUsedZ
      rw [colorAfterRound_of_pick matching kept paint r hr] at hz
      exact congrArg Subtype.val (matching.injective (Subtype.ext ((Option.some.inj hw).trans
        (Option.some.inj hz).symm)))
    · rw [colorAfterRound, if_neg hUsedZ] at hz
      exact (hUnused hz hc).elim
  · rw [colorAfterRound, if_neg hUsedW] at hw
    by_cases hUsedZ : z ∈ usedSlots kept
    · obtain ⟨r, hr, rfl⟩ := mem_usedSlots.mp hUsedZ
      rw [colorAfterRound_of_pick matching kept paint r hr] at hz
      have hc : c ∈ U := Option.some.inj hz ▸ (matching r).property
      exact (hUnused hw hc).elim
    · rw [colorAfterRound, if_neg hUsedZ] at hz
      exact hCurrent hw hz

omit [DecidableEq E] [DecidableEq V] in
theorem colorAfterRound_not_mem_remaining_colors (matching : W ≃ U) (kept : Finset W) (paint : A → Option C)
    (hUnused : ∀ {w c}, paint w = some c → c ∉ U)
    {w : A} {c : C} (h : colorAfterRound matching kept paint w = some c) :
    c ∉ U \ usedColors matching kept := by
  intro hc
  obtain ⟨hcU, hcUnused⟩ := Finset.mem_sdiff.mp hc
  by_cases hw : w ∈ usedSlots kept
  · obtain ⟨s, hs, rfl⟩ := mem_usedSlots.mp hw
    rw [colorAfterRound_of_pick matching kept paint s hs] at h
    exact hcUnused (Finset.mem_map.mpr ⟨s, hs, Option.some.inj h⟩)
  · rw [colorAfterRound, if_neg hw] at h
    exact hUnused h hcU

/-- Retaining a matched pair removes one slot and one color. -/
theorem card_remaining_slots_eq_card_remaining_colors (matching : W ≃ U) (kept : Finset W) :
    (W \ usedSlots kept).card = (U \ usedColors matching kept).card := by
  have hSlots : usedSlots kept ⊆ W := by
    intro w hw
    obtain ⟨w', _, rfl⟩ := Finset.mem_map.mp hw
    exact w'.property
  have hColors : usedColors matching kept ⊆ U := by
    intro c hc
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hc
    exact (matching w).property
  have hCard : W.card = U.card := by simpa only [Fintype.card_coe] using Fintype.card_congr matching
  rw [Finset.card_sdiff_of_subset hSlots, Finset.card_sdiff_of_subset hColors, hCard]
  simp only [usedSlots, usedColors, Finset.card_map]

def acceptedRejects (matching : W ≃ U) (arcs : Finset E) (source : E → A) (label : E → C)
    (kept : Finset W) : Finset E :=
  (proposedRejects matching arcs source label).filter fun e => source e ∈ usedSlots kept

omit [DecidableEq V] in
/-- The recorded accepts are exactly the new rejects in the updated
assignment. -/
theorem filter_rejects_colorAfterRound (matching : W ≃ U) (arcs : Finset E)
    (source : E → A) (label : E → C) (kept : Finset W) (paint : A → Option C)
    (hUncolored : ∀ w ∈ W, paint w = none) :
    let rejects (c : A → Option C) := arcs.filter fun e => c (source e) = some (label e)
    rejects (colorAfterRound matching kept paint) = rejects paint ∪ acceptedRejects matching arcs source label kept := by
  classical
  dsimp only
  ext e
  simp only [acceptedRejects, proposedRejects, Finset.mem_filter, Finset.mem_union]
  by_cases hUsed : source e ∈ usedSlots kept
  · obtain ⟨w, _, he⟩ := mem_usedSlots.mp hUsed
    have hw : source e ∈ W := he ▸ w.property
    simp [colorAfterRound, hUsed, hUncolored _ hw]
  · simp [colorAfterRound, hUsed]

omit [DecidableEq E] in
/-- The accepted rejects never hit an earlier reject target, and every
target that is hit remains below the round threshold. -/
theorem acceptedRejects_target_bound (matching : W ≃ U) (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C) (coin : W → Prop)
    {e : E} (he : e ∈ acceptedRejects matching arcs source label
      (keptSlots matching arcs source target label priorRejects threshold forbidden coin)) :
    target e ∉ priorRejects.image target ∧
      ((acceptedRejects matching arcs source label
        (keptSlots matching arcs source target label priorRejects threshold forbidden coin)).filter
          fun f => target f = target e).card < threshold := by
  classical
  obtain ⟨hProposed, hSlot⟩ := Finset.mem_filter.mp he
  obtain ⟨w, hw, hSource⟩ := Finset.mem_map.mp hSlot
  have h := (Finset.mem_filter.mp hw).2.2.2 e hProposed hSource.symm
  refine ⟨h.1, ?_⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.filter_subset _ _))).trans_lt h.2

/-- Recording one round preserves the reject budget even at vertices
that already had rejects from an earlier round. -/
theorem card_recordedRejects_at_lt (matching : W ≃ U) (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C) (coin : W → Prop)
    (v : V) (hOld : (priorRejects.filter fun e => target e = v).card < threshold) :
    ((priorRejects ∪ acceptedRejects matching arcs source label
      (keptSlots matching arcs source target label priorRejects threshold forbidden coin)).filter
        fun e => target e = v).card < threshold := by
  let fresh := acceptedRejects matching arcs source label
    (keptSlots matching arcs source target label priorRejects threshold forbidden coin)
  let atVertex (edges : Finset E) := edges.filter fun e => target e = v
  change (atVertex (priorRejects ∪ fresh)).card < threshold
  have hFilter : atVertex (priorRejects ∪ fresh) = atVertex priorRejects ∪ atVertex fresh :=
    Finset.filter_union _ _ _
  rw [hFilter]
  by_cases hNew : (atVertex fresh).Nonempty
  · obtain ⟨e, he⟩ := hNew
    obtain ⟨hFresh, hAt⟩ := Finset.mem_filter.mp he
    obtain ⟨hNotOld, hBound⟩ :=
      acceptedRejects_target_bound matching arcs source target label priorRejects threshold forbidden coin hFresh
    have hEmpty : atVertex priorRejects = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf => hNotOld ?_
      obtain ⟨hMem, hTarget⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_image.mpr ⟨f, hMem, hTarget.trans hAt.symm⟩
    rw [hEmpty, Finset.empty_union]
    change (fresh.filter fun f => target f = v).card < threshold
    simpa only [hAt] using hBound
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNew, Finset.union_empty]
    exact hOld

end MolloyReed.DenseColoring
