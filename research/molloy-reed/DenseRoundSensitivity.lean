import DenseRoundRetention

/-! Changing a few proposed matches can only affect the changed slots
and the previously viable slots whose reject targets become overloaded. -/

namespace MolloyReed.DenseColoring

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

open Classical in
private theorem count_newly_hit_targets_le (matching : W ≃ U) (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C) (changed : Finset W) (capacity : ℕ)
    (hCapacity : ∀ (w : W) (c : U),
      (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ capacity) :
    ((changed.biUnion fun w => arcs.filter fun e =>
      source e = w.val ∧ label e = (matching w).val).image target).card ≤ changed.card * capacity := by
  classical
  exact Finset.card_image_le.trans (Finset.card_biUnion_le_card_mul _ _ _ fun w _ =>
    hCapacity w (matching w))

/-- The only losses outside the changed slots come from targets with a new
proposal. Each such target can cost at most `threshold - 1` old survivors. -/
theorem card_lost_keptSlots_le (first second : W ≃ U) (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (firstCoin secondCoin : W → Prop) (changed : Finset W) (capacity : ℕ)
    (hCapacity : ∀ (w : W) (c : U),
      (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ capacity)
    (hMatch : ∀ w ∉ changed, first w = second w)
    (hCoin : ∀ w ∉ changed, firstCoin w → secondCoin w) :
    ((keptSlots first arcs source target label priorRejects threshold forbidden firstCoin) \
     (keptSlots second arcs source target label priorRejects threshold forbidden secondCoin)).card ≤
      changed.card + changed.card * capacity * (threshold - 1) := by
  classical
  let firstKept := keptSlots first arcs source target label priorRejects threshold forbidden firstCoin
  let secondKept := keptSlots second arcs source target label priorRejects threshold forbidden secondCoin
  let firstAt (v : V) := (proposedRejects first arcs source label).filter fun e => target e = v
  let secondAt (v : V) := (proposedRejects second arcs source label).filter fun e => target e = v
  let affected := (changed.biUnion fun w =>
    arcs.filter fun e => source e = w.val ∧ label e = (second w).val).image target
  let candidate (v : V) : Finset W :=
    if (firstAt v).card < threshold then
      Finset.univ.filter fun w => ∃ e ∈ firstAt v, source e = w.val
    else ∅
  have hCandidate (v : V) : (candidate v).card ≤ threshold - 1 := by
    by_cases hLoad : (firstAt v).card < threshold
    · have hCard : (candidate v).card ≤ (firstAt v).card := by
        have hImage : usedSlots (candidate v) ⊆ (firstAt v).image source := by
          intro s hs
          obtain ⟨w, hw, rfl⟩ := mem_usedSlots.mp hs
          simp only [candidate, if_pos hLoad, Finset.mem_filter] at hw
          obtain ⟨e, he, hSource⟩ := hw.2
          exact Finset.mem_image.mpr ⟨e, he, hSource⟩
        simpa only [usedSlots, Finset.card_map] using
          (Finset.card_le_card hImage).trans Finset.card_image_le
      omega
    · simp only [candidate, if_neg hLoad, Finset.card_empty, Nat.zero_le]
  have hAgree (w : W) (hw : w ∉ changed) (e : E) (he : source e = w.val) :
      e ∈ proposedRejects first arcs source label ↔ e ∈ proposedRejects second arcs source label := by
    have hColor : proposedColor first (source e) = proposedColor second (source e) := by
      rw [he]
      simp only [proposedColor, dif_pos w.property, hMatch w hw]
    simp only [proposedRejects, Finset.mem_filter, hColor]
  have hNewTarget (v : V) (hLoad : (firstAt v).card < (secondAt v).card) : v ∈ affected := by
    obtain ⟨e, heSecond, heFirst⟩ := Finset.not_subset.mp (fun hSub => (Finset.card_le_card hSub).not_gt hLoad)
    obtain ⟨heProposed, heTarget⟩ := Finset.mem_filter.mp heSecond
    have heNotProposed : e ∉ proposedRejects first arcs source label :=
      fun h => heFirst (Finset.mem_filter.mpr ⟨h, heTarget⟩)
    obtain ⟨heArc, heColor⟩ := Finset.mem_filter.mp heProposed
    change proposedColor second (source e) = some (label e) at heColor
    by_cases hSource : source e ∈ W
    · let w : W := ⟨source e, hSource⟩
      have hw : w ∈ changed := by
        by_contra hn
        exact heNotProposed ((hAgree w hn e rfl).mpr heProposed)
      rw [proposedColor, dif_pos hSource] at heColor
      refine Finset.mem_image.mpr ⟨e, Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩, heTarget⟩
      exact Finset.mem_filter.mpr ⟨heArc, rfl, (Option.some.inj heColor).symm⟩
    · simp only [proposedColor, dif_neg hSource, reduceCtorEq] at heColor
  have hSubset : firstKept \ secondKept ⊆ changed ∪ affected.biUnion candidate := by
    intro w hw
    obtain ⟨hwFirst, hwSecond⟩ := Finset.mem_sdiff.mp hw
    by_cases hwChanged : w ∈ changed
    · exact Finset.mem_union_left _ hwChanged
    have hwKeep := (mem_keptSlots first arcs source target label priorRejects threshold forbidden firstCoin w).mp hwFirst
    have hCoin' := hCoin w hwChanged hwKeep.1
    have hAllowed : (second w).val ∉ forbidden w.val := by
      rw [← hMatch w hwChanged]
      exact hwKeep.2.1
    have hFail : ¬ ∀ e ∈ proposedRejects second arcs source label, source e = w.val →
        target e ∉ priorRejects.image target ∧ (secondAt (target e)).card < threshold :=
      fun h => hwSecond ((mem_keptSlots second arcs source target label priorRejects threshold
        forbidden secondCoin w).mpr ⟨hCoin', hAllowed, h⟩)
    push Not at hFail
    obtain ⟨e, heSecond, heSource, heFail⟩ := hFail
    have heFirst := (hAgree w hwChanged e heSource).mpr heSecond
    obtain ⟨heFresh, heBelow⟩ := hwKeep.2.2 e heFirst heSource
    have heBelow' : (firstAt (target e)).card < threshold := heBelow
    have heAbove : threshold ≤ (secondAt (target e)).card := heFail heFresh
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨target e, hNewTarget _ (lt_of_lt_of_le heBelow' heAbove), ?_⟩)
    simp only [candidate, if_pos heBelow']
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, Finset.mem_filter.mpr ⟨heFirst, rfl⟩, heSource⟩
  have hAffected := count_newly_hit_targets_le second arcs source target label changed capacity hCapacity
  calc
    (firstKept \ secondKept).card ≤ (changed ∪ affected.biUnion candidate).card :=
      Finset.card_le_card hSubset
    _ ≤ changed.card + (affected.biUnion candidate).card := Finset.card_union_le _ _
    _ ≤ changed.card + affected.card * (threshold - 1) :=
      Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => hCandidate v) _
    _ ≤ changed.card + changed.card * capacity * (threshold - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hAffected) _

/-- With at most two proposed rejects per class–color pair, swapping two
matches changes the retained count by at most `2 + 4 * (threshold - 1)`.
This bound holds for every common table of coin flips. -/
theorem abs_card_roundKeptSlots_sub_swap_le (matching : W ≃ U) (a b : W) (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C) (bits : W × U → Bool)
    (hCapacity : ∀ (w : W) (c : U),
      (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2) :
    |((roundKeptSlots arcs source target label priorRejects threshold forbidden (matching, bits)).card : ℝ) -
      ((roundKeptSlots arcs source target label priorRejects threshold forbidden
        ((Equiv.swap a b).trans matching, bits)).card : ℝ)| ≤ (2 + 4 * (threshold - 1) : ℕ) := by
  classical
  let changed : Finset W := {a, b}
  let swapped := (Equiv.swap a b).trans matching
  let firstCoin (w : W) := bits (w, matching w) = true
  let secondCoin (w : W) := bits (w, swapped w) = true
  let firstKept := keptSlots matching arcs source target label priorRejects threshold forbidden firstCoin
  let secondKept := keptSlots swapped arcs source target label priorRejects threshold forbidden secondCoin
  have hChanged : changed.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  have hSame (w : W) (hw : w ∉ changed) : matching w = swapped w := by
    have hNe : w ≠ a ∧ w ≠ b := by simpa [changed] using hw
    change matching w = matching (Equiv.swap a b w)
    rw [Equiv.swap_apply_of_ne_of_ne hNe.1 hNe.2]
  have hCoins (w : W) (hw : w ∉ changed) : firstCoin w ↔ secondCoin w := by
    simp only [firstCoin, secondCoin, hSame w hw]
  have hLe : changed.card + changed.card * 2 * (threshold - 1) ≤ 2 + 4 * (threshold - 1) := by
    exact Nat.add_le_add hChanged (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 hChanged))
  have hFirst : (firstKept \ secondKept).card ≤ 2 + 4 * (threshold - 1) :=
    (card_lost_keptSlots_le matching swapped arcs source target label priorRejects threshold forbidden
      firstCoin secondCoin changed 2 hCapacity hSame (fun w hw => (hCoins w hw).mp)).trans hLe
  have hSecond : (secondKept \ firstKept).card ≤ 2 + 4 * (threshold - 1) :=
    (card_lost_keptSlots_le swapped matching arcs source target label priorRejects threshold forbidden
      secondCoin firstCoin changed 2 hCapacity (fun w hw => (hSame w hw).symm)
      (fun w hw => (hCoins w hw).mpr)).trans hLe
  have hFirst' : firstKept.card ≤ secondKept.card + (2 + 4 * (threshold - 1)) := by
    have h := Finset.card_le_card_sdiff_add_card (s := firstKept) (t := secondKept)
    omega
  have hSecond' : secondKept.card ≤ firstKept.card + (2 + 4 * (threshold - 1)) := by
    have h := Finset.card_le_card_sdiff_add_card (s := secondKept) (t := firstKept)
    omega
  change |(firstKept.card : ℝ) - secondKept.card| ≤ _
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  exact ⟨by exact_mod_cast (by simpa only [add_comm] using hFirst'),
    by exact_mod_cast (by simpa only [add_comm] using hSecond')⟩

end MolloyReed.DenseColoring
