import DenseRoundConcentration
import DenseRoundPotentialSurvival

/-! A potential-reject statistic can be evaluated on any fixed set of
active arcs. Its changes are controlled by the classes and colors whose
retention changes. -/

namespace MolloyReed.DenseColoring

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

def survivingArcs (tracked : Finset E) (source : E → A) (label : E → C)
    (matching : W ≃ U) (kept : Finset W) : Finset E :=
  tracked.filter fun e => source e ∉ usedSlots kept ∧ label e ∉ usedColors matching kept

theorem survivingArcs_potentialRoundArcs_eq (arcs : Finset E) (source : E → A) (target : E → V)
    (label : E → C) (matching : W ≃ U) (kept : Finset W) (v : V) :
    survivingArcs ((potentialRoundArcs W U arcs source label).filter fun e => target e = v)
      source label matching kept =
        (potentialRoundArcs (W \ usedSlots kept) (U \ usedColors matching kept) arcs source label).filter
          fun e => target e = v := by
  ext e
  simp only [survivingArcs, potentialRoundArcs, Finset.mem_filter, Finset.mem_sdiff]
  tauto

open Classical in
private theorem card_lost_survivingArcs_le (tracked : Finset E) (source : E → A) (label : E → C)
    (first second : W ≃ U) (firstKept secondKept : Finset W) (rowCap colCap : ℕ)
    (hRows : ∀ a, (tracked.filter fun e => source e = a).card ≤ rowCap)
    (hCols : ∀ c, (tracked.filter fun e => label e = c).card ≤ colCap) :
    (survivingArcs tracked source label first firstKept \
      survivingArcs tracked source label second secondKept).card ≤
      (usedSlots secondKept \ usedSlots firstKept).card * rowCap +
        (usedColors second secondKept \ usedColors first firstKept).card * colCap := by
  classical
  let rows := usedSlots secondKept \ usedSlots firstKept
  let cols := usedColors second secondKept \ usedColors first firstKept
  let rowArcs (a : A) := tracked.filter fun e => source e = a
  let colArcs (c : C) := tracked.filter fun e => label e = c
  have hCover : survivingArcs tracked source label first firstKept \
      survivingArcs tracked source label second secondKept ⊆
        rows.biUnion rowArcs ∪ cols.biUnion colArcs := by
    intro e he
    obtain ⟨heFirst, heSecond⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heTracked, heRow, heCol⟩ := Finset.mem_filter.mp heFirst
    by_cases hRow : source e ∈ usedSlots secondKept
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨source e, Finset.mem_sdiff.mpr ⟨hRow, heRow⟩, Finset.mem_filter.mpr ⟨heTracked, rfl⟩⟩)
    · have hCol : label e ∈ usedColors second secondKept := by
        by_contra h
        exact heSecond (Finset.mem_filter.mpr ⟨heTracked, hRow, h⟩)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨label e, Finset.mem_sdiff.mpr ⟨hCol, heCol⟩, Finset.mem_filter.mpr ⟨heTracked, rfl⟩⟩)
  calc
    _ ≤ (rows.biUnion rowArcs ∪ cols.biUnion colArcs).card := Finset.card_le_card hCover
    _ ≤ (rows.biUnion rowArcs).card + (cols.biUnion colArcs).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add
      (Finset.card_biUnion_le_card_mul _ _ _ fun w _ => hRows w)
      (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => hCols c)

omit [DecidableEq V] in
private theorem card_usedSlots_sdiff (first second : Finset W) :
    (usedSlots second \ usedSlots first).card = (second \ first).card := by
  rw [usedSlots, usedSlots, ← Finset.map_sdiff, Finset.card_map]

omit [DecidableEq V] in
private theorem card_usedColors_sdiff_le (first second : W ≃ U) (firstKept secondKept changed : Finset W)
    (hSame : ∀ w ∉ changed, first w = second w) :
    (usedColors second secondKept \ usedColors first firstKept).card ≤
      (secondKept \ firstKept).card + changed.card := by
  classical
  have hSub : usedColors second secondKept \ usedColors first firstKept ⊆
      usedColors second ((secondKept \ firstKept) ∪ changed) := by
    intro c hc
    obtain ⟨hColor, hNotColor⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨w, hw, hEq⟩ := Finset.mem_map.mp hColor
    refine Finset.mem_map.mpr ⟨w, ?_, hEq⟩
    by_cases hChanged : w ∈ changed
    · exact Finset.mem_union_right _ hChanged
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, ?_⟩)
      intro hwFirst
      apply hNotColor
      refine Finset.mem_map.mpr ⟨w, hwFirst, ?_⟩
      change (first w).val = c
      rw [hSame w hChanged]
      exact hEq
  exact (Finset.card_le_card hSub).trans
    (by simpa only [usedColors, Finset.card_map] using
      Finset.card_union_le (secondKept \ firstKept) changed)

open Classical in
private theorem card_lost_survivingArcs_round_le (tracked arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C) (priorRejects : Finset E)
    (threshold : ℕ) (forbidden : A → Finset C) (f g : W ≃ U)
    (firstBits secondBits : W × U → Bool) (changed : Finset W)
    (hSame : ∀ w ∉ changed, f w = g w)
    (hCoin : ∀ w ∉ changed, secondBits (w, g w) = true → firstBits (w, f w) = true)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (hRows : ∀ a, (tracked.filter fun e => source e = a).card ≤ 2)
    (hCols : ∀ c, (tracked.filter fun e => label e = c).card ≤ 1) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    (survivingArcs tracked source label f (kept (f, firstBits)) \
      survivingArcs tracked source label g (kept (g, secondBits))).card ≤
      3 * (changed.card + changed.card * 2 * (threshold - 1)) + changed.card := by
  classical
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let firstKept := kept (f, firstBits)
  let secondKept := kept (g, secondBits)
  have hLost : (secondKept \ firstKept).card ≤ changed.card + changed.card * 2 * (threshold - 1) :=
    card_lost_keptSlots_le g f arcs source target label priorRejects threshold forbidden
      (fun w => secondBits (w, g w) = true) (fun w => firstBits (w, f w) = true)
      changed 2 hPairs (fun w hw => (hSame w hw).symm) hCoin
  have hRowBound := (card_usedSlots_sdiff firstKept secondKept).le.trans hLost
  have hColBound := (card_usedColors_sdiff_le f g firstKept secondKept changed hSame).trans
    (Nat.add_le_add_right hLost _)
  calc
    _ ≤ (usedSlots secondKept \ usedSlots firstKept).card * 2 +
        (usedColors g secondKept \ usedColors f firstKept).card * 1 :=
      card_lost_survivingArcs_le tracked source label f g firstKept secondKept 2 1 hRows hCols
    _ ≤ _ := by rw [Nat.mul_one]; omega

/-- With capacities two per class and one per color among the tracked
arcs, a matching swap changes the survivor count by at most
`3 * (2 + 4 * (threshold - 1)) + 2`. -/
theorem abs_card_survivingArcs_sub_swap_le (tracked arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C) (priorRejects : Finset E)
    (threshold : ℕ) (forbidden : A → Finset C) (matching : W ≃ U) (a b : W) (bits : W × U → Bool)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (hRows : ∀ w, (tracked.filter fun e => source e = w).card ≤ 2)
    (hCols : ∀ c, (tracked.filter fun e => label e = c).card ≤ 1) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    let swapped := (Equiv.swap a b).trans matching
    |((survivingArcs tracked source label matching (kept (matching, bits))).card : ℝ) -
      ((survivingArcs tracked source label swapped (kept (swapped, bits))).card : ℝ)| ≤
      (3 * (2 + 4 * (threshold - 1)) + 2 : ℕ) := by
  classical
  let changed : Finset W := {a, b}
  let swapped := (Equiv.swap a b).trans matching
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let first := survivingArcs tracked source label matching (kept (matching, bits))
  let second := survivingArcs tracked source label swapped (kept (swapped, bits))
  have hSize : changed.card ≤ 2 := (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  have hSame (w : W) (hw : w ∉ changed) : matching w = swapped w := by
    have hn : w ≠ a ∧ w ≠ b := by simpa [changed] using hw
    change matching w = matching (Equiv.swap a b w)
    rw [Equiv.swap_apply_of_ne_of_ne hn.1 hn.2]
  have hCost : 3 * (changed.card + changed.card * 2 * (threshold - 1)) + changed.card ≤
      3 * (2 + 4 * (threshold - 1)) + 2 := by
    have hProduct := Nat.mul_le_mul_right (threshold - 1) (Nat.mul_le_mul_right 2 hSize)
    omega
  have hFirst : (first \ second).card ≤ 3 * (2 + 4 * (threshold - 1)) + 2 :=
    (card_lost_survivingArcs_round_le tracked arcs source target label priorRejects threshold forbidden
      matching swapped bits bits changed hSame (fun w hw h => by rwa [hSame w hw]) hPairs hRows hCols).trans hCost
  have hSecond : (second \ first).card ≤ 3 * (2 + 4 * (threshold - 1)) + 2 :=
    (card_lost_survivingArcs_round_le tracked arcs source target label priorRejects threshold forbidden
      swapped matching bits bits changed (fun w hw => (hSame w hw).symm)
      (fun w hw h => by rwa [← hSame w hw]) hPairs hRows hCols).trans hCost
  have hFirst' : first.card ≤ (3 * (2 + 4 * (threshold - 1)) + 2) + second.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hFirst _)
  have hSecond' : second.card ≤ (3 * (2 + 4 * (threshold - 1)) + 2) + first.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hSecond _)
  change |(first.card : ℝ) - second.card| ≤ _
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  exact ⟨by exact_mod_cast hFirst', by exact_mod_cast hSecond'⟩

/-- Once the matching is fixed, changing one selected coin can remove
or restore only its matched class and color. -/
theorem abs_card_survivingArcs_sub_coin_le (tracked arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C) (priorRejects : Finset E)
    (threshold : ℕ) (forbidden : A → Finset C) (matching : W ≃ U) (w : W)
    (firstBits secondBits : W × U → Bool)
    (hAgree : ∀ z : W, z ≠ w → firstBits (z, matching z) = secondBits (z, matching z))
    (hRows : ∀ a, (tracked.filter fun e => source e = a).card ≤ 2)
    (hCols : ∀ c, (tracked.filter fun e => label e = c).card ≤ 1) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    |((survivingArcs tracked source label matching (kept (matching, firstBits))).card : ℝ) -
      ((survivingArcs tracked source label matching (kept (matching, secondBits))).card : ℝ)| ≤ 3 := by
  classical
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let firstKept := kept (matching, firstBits)
  let secondKept := kept (matching, secondBits)
  let first := survivingArcs tracked source label matching firstKept
  let second := survivingArcs tracked source label matching secondKept
  have hKeptAgree (z : W) (hz : z ≠ w) : z ∈ firstKept ↔ z ∈ secondKept := by
    simp only [firstKept, secondKept, kept, mem_roundKeptSlots, hAgree z hz]
  have hFirstSlots : firstKept \ secondKept ⊆ {w} := by
    intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hz
    apply Finset.mem_singleton.mpr
    exact Classical.byContradiction fun hn => h2 ((hKeptAgree z hn).mp h1)
  have hSecondSlots : secondKept \ firstKept ⊆ {w} := by
    intro z hz
    obtain ⟨h2, h1⟩ := Finset.mem_sdiff.mp hz
    apply Finset.mem_singleton.mpr
    exact Classical.byContradiction fun hn => h1 ((hKeptAgree z hn).mpr h2)
  have hUsedSlots (p q : Finset W) (h : (q \ p).card ≤ 1) :
      (usedSlots q \ usedSlots p).card ≤ 1 := (card_usedSlots_sdiff p q).le.trans h
  have hUsedColors (p q : Finset W) (h : (q \ p).card ≤ 1) :
      (usedColors matching q \ usedColors matching p).card ≤ 1 := by
    rw [usedColors, usedColors, ← Finset.map_sdiff, Finset.card_map]
    exact h
  have hFirstBound : (firstKept \ secondKept).card ≤ 1 := by
    simpa only [Finset.card_singleton] using Finset.card_le_card hFirstSlots
  have hSecondBound : (secondKept \ firstKept).card ≤ 1 := by
    simpa only [Finset.card_singleton] using Finset.card_le_card hSecondSlots
  have hFirst : (first \ second).card ≤ 3 := by
    have h := card_lost_survivingArcs_le tracked source label matching matching firstKept secondKept 2 1 hRows hCols
    have hRow := hUsedSlots firstKept secondKept hSecondBound
    have hCol := hUsedColors firstKept secondKept hSecondBound
    change (first \ second).card ≤ _ at h
    omega
  have hSecond : (second \ first).card ≤ 3 := by
    have h := card_lost_survivingArcs_le tracked source label matching matching secondKept firstKept 2 1 hRows hCols
    have hRow := hUsedSlots secondKept firstKept hFirstBound
    have hCol := hUsedColors secondKept firstKept hFirstBound
    change (second \ first).card ≤ _ at h
    omega
  have hFirst' : first.card ≤ 3 + second.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hFirst _)
  have hSecond' : second.card ≤ 3 + first.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hSecond _)
  change |(first.card : ℝ) - second.card| ≤ _
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  exact ⟨by exact_mod_cast hFirst', by exact_mod_cast hSecond'⟩

end MolloyReed.DenseColoring
