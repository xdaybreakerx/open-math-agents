import DenseRoundNewForbidden

/-! A potential reject survives only if both its class and its color
survive. Two forbidden proposals are controlled by the two-match law,
while an allowed proposal is lost with probability at most one in 200. -/

namespace MolloyReed.DenseColoring

open MeasureTheory

/-- Larger pools allow a slightly larger balanced forbidden degree
while keeping the same bound on joint survival. -/
def denseRoundPaddingAdmissible (n t : ℕ) : Prop :=
  (1000 ≤ n ∧ 40 * t ≤ n) ∨ (10000 ≤ n ∧ 32 * t ≤ n)

theorem denseRoundPaddingAdmissible.card_lower {n t : ℕ} (h : denseRoundPaddingAdmissible n t) :
    1000 ≤ n := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem denseRoundPaddingAdmissible.room {n t : ℕ} (h : denseRoundPaddingAdmissible n t) :
    9 * t ≤ n := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private theorem forbiddenPairDecay_numeric (n r s minimum divisor loss : ℝ)
    (hn : minimum ≤ n) (hMin : 1 < minimum) (hDiv : 0 < divisor)
    (hr : divisor * r ≤ n) (hs : divisor * s ≤ n) (hs0 : 0 ≤ s)
    (hSlope : n / divisor ^ 2 ≤ (n - 1) * loss)
    (hSum : 1 / minimum + loss + 1 / 100 ≤ 1 / 70) :
    1 / n + r * s / (n * (n - 1)) + 1 / 100 ≤ 1 / 70 := by
  have hnPos : 0 < n := by linarith
  have hnShift : 0 < n - 1 := by linarith
  have hSingle : 1 / n ≤ 1 / minimum := one_div_le_one_div_of_le (by linarith) hn
  have hDouble : r * s / (n * (n - 1)) ≤ loss := by
    apply (div_le_iff₀ (mul_pos hnPos hnShift)).mpr
    have hr' : r ≤ n / divisor := (le_div_iff₀ hDiv).mpr (by linarith)
    have hs' : s ≤ n / divisor := (le_div_iff₀ hDiv).mpr (by linarith)
    calc
      r * s ≤ (n / divisor) * (n / divisor) := mul_le_mul hr' hs' hs0 (by positivity)
      _ = n * (n / divisor ^ 2) := by ring
      _ ≤ n * ((n - 1) * loss) := mul_le_mul_of_nonneg_left hSlope hnPos.le
      _ = _ := by ring
  linarith

private theorem measureReal_allowed_loss_le {D I : Type*} [Finite D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (μ : Measure D) [IsFiniteMeasure μ]
    (coord : D → I) (allowed : Finset I) (retained : Set D) (n : ℕ) (hn : 0 < n)
    (hCount : allowed.card ≤ n)
    (hUniform : ∀ i, μ.real {out | coord out = i} = 1 / (n : ℝ))
    (hRetained : ∀ i ∈ allowed, μ.real {out | coord out = i ∧ out ∈ retained} = (199 / 200 : ℝ) / n) :
    μ.real {out | coord out ∈ allowed ∧ out ∉ retained} ≤ (1 / 200 : ℝ) := by
  let proposed (i : I) : Set D := {out | coord out = i}
  let kept (i : I) : Set D := {out | coord out = i ∧ out ∈ retained}
  let lost (i : I) : Set D := proposed i \ kept i
  have hSub : {out : D | coord out ∈ allowed ∧ out ∉ retained} ⊆ ⋃ i ∈ allowed, lost i := by
    intro out h
    exact Set.mem_iUnion.mpr ⟨coord out,
      Set.mem_iUnion.mpr ⟨h.1, rfl, fun h' => h.2 h'.2⟩⟩
  have hLost (i : I) (hi : i ∈ allowed) : μ.real (lost i) = (1 / 200 : ℝ) / n := by
    have hInside : kept i ⊆ proposed i := fun _ h => h.1
    change μ.real (proposed i \ kept i) = _
    rw [measureReal_sdiff hInside (Set.to_countable _).measurableSet]
    change μ.real {out | coord out = i} - μ.real {out | coord out = i ∧ out ∈ retained} = _
    rw [hUniform i, hRetained i hi]
    ring
  have hCount' : (allowed.card : ℝ) ≤ n := by exact_mod_cast hCount
  have hSize : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ μ.real (⋃ i ∈ allowed, lost i) := measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ allowed, μ.real (lost i) := measureReal_biUnion_finset_le allowed lost
    _ = ∑ _ ∈ allowed, (1 / 200 : ℝ) / n := Finset.sum_congr rfl hLost
    _ ≤ (1 / 200 : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (n : ℝ) * ((1 / 200 : ℝ) / n) := mul_le_mul_of_nonneg_right hCount' (by positivity)
        _ = _ := by field_simp [hSize.ne']

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

omit [DecidableEq A] [DecidableEq C] [DecidableEq V] in
private theorem measureReal_roundLaw_matchingEvent (reference : W ≃ U) (p : W → U → unitInterval)
    (event : Set (W ≃ U)) :
    (roundLaw reference p).real (Prod.fst ⁻¹' event) = (uniformMatching reference).real event := by
  have hEvent : (Prod.fst : RoundOutcome W U → W ≃ U) ⁻¹' event = event ×ˢ Set.univ := by
    ext out
    simp
  rw [hEvent, roundLaw, measureReal_prod_prod, probReal_univ, mul_one]

omit [DecidableEq A] [DecidableEq C] [DecidableEq V] in
private theorem measureReal_roundLaw_match_eq (reference : W ≃ U) (p : W → U → unitInterval)
    (w : W) (c : U) :
    (roundLaw reference p).real {out | out.1 w = c} = 1 / (U.card : ℝ) := by
  change (roundLaw reference p).real (Prod.fst ⁻¹' {f : W ≃ U | f w = c}) = _
  simpa only [measureReal_roundLaw_matchingEvent, Fintype.card_coe] using
    measureReal_match_eq reference w c

omit [DecidableEq A] [DecidableEq C] [DecidableEq V] in
private theorem measureReal_roundLaw_two_matches_le (reference : W ≃ U) (p : W → U → unitInterval)
    {w z : W} (hDistinct : w ≠ z) (c b : U) :
    (roundLaw reference p).real {out | out.1 w = c ∧ out.1 z = b} ≤
      1 / ((U.card : ℝ) * ((U.card : ℝ) - 1)) := by
  change (roundLaw reference p).real (Prod.fst ⁻¹' {f : W ≃ U | f w = c ∧ f z = b}) ≤ _
  rw [measureReal_roundLaw_matchingEvent]
  simpa only [Fintype.card_coe] using measureReal_two_matches_le reference hDistinct c b

section Pair

variable (reference : W ≃ U) (p : W → U → unitInterval) (forbidden : A → Finset C)

/-- If the proposals of both endpoints are forbidden, they either match
each other or contribute to a union of two distinct prescribed matches. -/
private theorem measureReal_both_forbidden_le (w : W) (c : U) (hSize : 2 ≤ U.card) :
    (roundLaw reference p).real {out | (out.1 w).val ∈ forbidden w.val ∧
      c.val ∈ forbidden (out.1.symm c).val} ≤
      1 / (U.card : ℝ) +
        ((roundForbiddenColors (U := U) forbidden w).card : ℝ) *
          ((roundForbiddenSlots (W := W) forbidden c).card : ℝ) /
            ((U.card : ℝ) * ((U.card : ℝ) - 1)) := by
  classical
  let μ := roundLaw reference p
  let row := roundForbiddenColors (U := U) forbidden w
  let col := roundForbiddenSlots (W := W) forbidden c
  let n : ℝ := U.card
  let same : Set (RoundOutcome W U) := {out | out.1 w = c}
  let distinct := (row.product col).filter fun bc => bc.2 ≠ w
  let events (bc : U × W) : Set (RoundOutcome W U) := {out | out.1 w = bc.1 ∧ out.1 bc.2 = c}
  have hSub : {out : RoundOutcome W U | (out.1 w).val ∈ forbidden w.val ∧
      c.val ∈ forbidden (out.1.symm c).val} ⊆ same ∪ (⋃ bc ∈ distinct, events bc) := by
    intro out h
    by_cases he : out.1.symm c = w
    · apply Or.inl
      change out.1 w = c
      exact he ▸ out.1.apply_symm_apply c
    · have hMem : (out.1 w, out.1.symm c) ∈ distinct :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩, he⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨(out.1 w, out.1.symm c),
        Set.mem_iUnion.mpr ⟨hMem, rfl, out.1.apply_symm_apply c⟩⟩)
  have hEvents (bc : U × W) (hbc : bc ∈ distinct) : μ.real (events bc) ≤ 1 / (n * (n - 1)) :=
    measureReal_roundLaw_two_matches_le reference p (Ne.symm (Finset.mem_filter.mp hbc).2) _ _
  have hCard : distinct.card ≤ row.card * col.card :=
    Finset.card_filter_le _ _ |>.trans_eq (Finset.card_product _ _)
  have hCard' : (distinct.card : ℝ) ≤ (row.card : ℝ) * (col.card : ℝ) := by exact_mod_cast hCard
  have hn : (2 : ℝ) ≤ n := by
    change (2 : ℝ) ≤ (U.card : ℝ)
    exact_mod_cast hSize
  have hBound :
      μ.real (⋃ bc ∈ distinct, events bc) ≤ (row.card : ℝ) * (col.card : ℝ) / (n * (n - 1)) := by
    calc
      _ ≤ ∑ bc ∈ distinct, μ.real (events bc) := measureReal_biUnion_finset_le distinct events
      _ ≤ ∑ _ ∈ distinct, 1 / (n * (n - 1)) := Finset.sum_le_sum hEvents
      _ = (distinct.card : ℝ) * (1 / (n * (n - 1))) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_one_div]
        have hNonneg : 0 ≤ n * (n - 1) := mul_nonneg (by linarith) (by linarith)
        exact div_le_div_of_nonneg_right hCard' hNonneg
  calc
    _ ≤ μ.real (same ∪ (⋃ bc ∈ distinct, events bc)) := measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ μ.real same + μ.real (⋃ bc ∈ distinct, events bc) := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_roundLaw_match_eq reference p w c).le hBound

variable (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
variable (priorRejects : Finset E) (threshold : ℕ)

omit [DecidableEq A] in
private theorem mem_usedSlots_val_iff (kept : Finset W) (w : W) : w.val ∈ usedSlots kept ↔ w ∈ kept := by
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := mem_usedSlots.mp h
    have he' : s = w := Subtype.ext he
    exact he' ▸ hs
  · exact fun h => mem_usedSlots.mpr ⟨w, h, rfl⟩

omit [DecidableEq A] [DecidableEq C] in
private theorem mem_usedColors_val_iff (matching : W ≃ U) (kept : Finset W) (c : U) :
    c.val ∈ usedColors matching kept ↔ matching.symm c ∈ kept := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := Finset.mem_map.mp h
    have he' : matching w = c := Subtype.ext he
    rw [← he', Equiv.symm_apply_apply]
    exact hw
  · exact fun h => Finset.mem_map.mpr ⟨matching.symm c, h, congrArg Subtype.val (matching.apply_symm_apply c)⟩

/-- The joint survival probability of a specified slot and color is
bounded by the probability of two forbidden proposals plus the two
chances of losing an allowed proposal. -/
theorem measureReal_round_pair_survives_le (w : W) (c : U) (hSize : 2 ≤ U.card)
    (keptPair : ∀ (s : W) (b : U), b.val ∉ forbidden s.val →
      (roundLaw reference p).real {out | out.1 s = b ∧
        s ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    (roundLaw reference p).real {out | w.val ∈ W \ usedSlots (kept out) ∧
      c.val ∈ U \ usedColors out.1 (kept out)} ≤
      1 / (U.card : ℝ) +
        ((roundForbiddenColors (U := U) forbidden w).card : ℝ) *
          ((roundForbiddenSlots (W := W) forbidden c).card : ℝ) /
            ((U.card : ℝ) * ((U.card : ℝ) - 1)) + 1 / 100 := by
  classical
  let μ := roundLaw reference p
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let slotLost : Set (RoundOutcome W U) := {out | out.1 w ∈ roundAllowedColors (U := U) forbidden w ∧ w ∉ kept out}
  let colorLost : Set (RoundOutcome W U) := {out | out.1.symm c ∈ roundAllowedSlots (W := W) forbidden c ∧
    out.1.symm c ∉ kept out}
  let bothForbidden : Set (RoundOutcome W U) := {out | (out.1 w).val ∈ forbidden w.val ∧
    c.val ∈ forbidden (out.1.symm c).val}
  have hPos : 0 < U.card := by omega
  have hSlots : μ.real slotLost ≤ (1 / 200 : ℝ) := by
    apply measureReal_allowed_loss_le μ (fun (out : RoundOutcome W U) => out.1 w)
      (roundAllowedColors (U := U) forbidden w) {out | w ∈ kept out} U.card hPos
    · simpa only [Fintype.card_coe] using Finset.card_le_univ (roundAllowedColors (U := U) forbidden w)
    · exact measureReal_roundLaw_match_eq reference p w
    · intro b hb
      exact keptPair w b (Finset.mem_filter.mp hb).2
  have hInverse (s : W) : {out : RoundOutcome W U | out.1.symm c = s} = {out | out.1 s = c} := by
    ext out
    change out.1.symm c = s ↔ out.1 s = c
    exact ⟨fun h => h ▸ out.1.apply_symm_apply c, fun h => h ▸ out.1.symm_apply_apply s⟩
  have hColors : μ.real colorLost ≤ (1 / 200 : ℝ) := by
    apply measureReal_allowed_loss_le μ (fun (out : RoundOutcome W U) => out.1.symm c)
      (roundAllowedSlots (W := W) forbidden c) {out | out.1.symm c ∈ kept out} U.card hPos
    · have hCard : W.card = U.card := by simpa only [Fintype.card_coe] using Fintype.card_congr reference
      simpa only [Fintype.card_coe, hCard] using Finset.card_le_univ (roundAllowedSlots (W := W) forbidden c)
    · intro s
      rw [hInverse]
      exact measureReal_roundLaw_match_eq reference p s c
    · intro s hs
      have hEvent : {out : RoundOutcome W U | out.1.symm c = s ∧ out.1.symm c ∈ kept out} =
          {out | out.1 s = c ∧ s ∈ kept out} := by
        ext out
        change (out.1.symm c = s ∧ out.1.symm c ∈ kept out) ↔ out.1 s = c ∧ s ∈ kept out
        have ht : out.1.symm c = s ↔ out.1 s = c := iff_of_eq (congrArg (fun t : Set _ => out ∈ t) (hInverse s))
        exact ⟨fun h => ⟨ht.mp h.1, h.1 ▸ h.2⟩, fun h => ⟨ht.mpr h.1, (ht.mpr h.1).symm ▸ h.2⟩⟩
      change μ.real {out | out.1.symm c = s ∧ out.1.symm c ∈ kept out} = _
      rw [hEvent]
      exact keptPair s c (Finset.mem_filter.mp hs).2
  have hSub : {out : RoundOutcome W U | w.val ∈ W \ usedSlots (kept out) ∧
      c.val ∈ U \ usedColors out.1 (kept out)} ⊆ bothForbidden ∪ (slotLost ∪ colorLost) := by
    intro out h
    have hw : w ∉ kept out := fun hKept => (Finset.mem_sdiff.mp h.1).2 ((mem_usedSlots_val_iff _ _).mpr hKept)
    have hc : out.1.symm c ∉ kept out := fun hKept =>
      (Finset.mem_sdiff.mp h.2).2 ((mem_usedColors_val_iff _ _ _).mpr hKept)
    by_cases hRow : (out.1 w).val ∈ forbidden w.val
    · by_cases hCol : c.val ∈ forbidden (out.1.symm c).val
      · exact Or.inl ⟨hRow, hCol⟩
      · exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩, hc⟩)
    · exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRow⟩, hw⟩)
  have hBad := measureReal_both_forbidden_le reference p forbidden w c hSize
  dsimp only
  calc
    _ ≤ μ.real (bothForbidden ∪ (slotLost ∪ colorLost)) := measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ μ.real bothForbidden + (μ.real slotLost + μ.real colorLost) :=
      (measureReal_union_le _ _).trans (add_le_add (le_refl _) (measureReal_union_le _ _))
    _ ≤ _ := by
      have hBoth := add_le_add hBad (add_le_add hSlots hColors)
      simpa only [show (1 / 200 : ℝ) + 1 / 200 = 1 / 100 by norm_num] using hBoth

/-- At the balanced forbidden degree used for large rounds, an active
pair survives with probability at most one in seventy. -/
theorem measureReal_round_pair_survives_le_one_div_seventy (w : W) (c : U)
    (hDensity : (1000 ≤ U.card ∧ 20 * (roundForbiddenColors (U := U) forbidden w).card ≤ U.card ∧
      20 * (roundForbiddenSlots (W := W) forbidden c).card ≤ U.card) ∨
      (10000 ≤ U.card ∧ 16 * (roundForbiddenColors (U := U) forbidden w).card ≤ U.card ∧
        16 * (roundForbiddenSlots (W := W) forbidden c).card ≤ U.card))
    (keptPair : ∀ (s : W) (b : U), b.val ∉ forbidden s.val →
      (roundLaw reference p).real {out | out.1 s = b ∧
        s ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    (roundLaw reference p).real {out | w.val ∈ W \ usedSlots (kept out) ∧
      c.val ∈ U \ usedColors out.1 (kept out)} ≤ (1 / 70 : ℝ) := by
  let n : ℝ := U.card
  let r : ℝ := (roundForbiddenColors (U := U) forbidden w).card
  let s : ℝ := (roundForbiddenSlots (W := W) forbidden c).card
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hSize : 2 ≤ U.card := by rcases hDensity with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  refine (measureReal_round_pair_survives_le reference p forbidden arcs source target label
    priorRejects threshold w c hSize keptPair).trans ?_
  change 1 / n + r * s / (n * (n - 1)) + 1 / 100 ≤ (1 / 70 : ℝ)
  rcases hDensity with ⟨hN, hRow, hCol⟩ | ⟨hN, hRow, hCol⟩
  · have hn : (1000 : ℝ) ≤ n := by
      change (1000 : ℝ) ≤ (U.card : ℝ)
      exact_mod_cast hN
    have hr : (20 : ℝ) * r ≤ n := by
      change (20 : ℝ) * ((roundForbiddenColors (U := U) forbidden w).card : ℝ) ≤ (U.card : ℝ)
      exact_mod_cast hRow
    have hs : (20 : ℝ) * s ≤ n := by
      change (20 : ℝ) * ((roundForbiddenSlots (W := W) forbidden c).card : ℝ) ≤ (U.card : ℝ)
      exact_mod_cast hCol
    exact forbiddenPairDecay_numeric n r s 1000 20 (1 / 399) hn (by norm_num) (by norm_num)
      hr hs hs0 (by norm_num; linarith) (by norm_num)
  · have hn : (10000 : ℝ) ≤ n := by
      change (10000 : ℝ) ≤ (U.card : ℝ)
      exact_mod_cast hN
    have hr : (16 : ℝ) * r ≤ n := by
      change (16 : ℝ) * ((roundForbiddenColors (U := U) forbidden w).card : ℝ) ≤ (U.card : ℝ)
      exact_mod_cast hRow
    have hs : (16 : ℝ) * s ≤ n := by
      change (16 : ℝ) * ((roundForbiddenSlots (W := W) forbidden c).card : ℝ) ≤ (U.card : ℝ)
      exact_mod_cast hCol
    exact forbiddenPairDecay_numeric n r s 10000 16 (1 / 255) hn (by norm_num) (by norm_num)
      hr hs hs0 (by norm_num; linarith) (by norm_num)

end Pair

section PotentialRejects

variable (reference : W ≃ U) (p : W → U → unitInterval) (arcs : Finset E)
variable (source : E → A) (target : E → V) (label : E → C)
variable (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)

/-- The expected number of remaining potential rejects at a target is
at most one seventieth of the current count. No independence between
the remaining arcs is needed for this expectation. -/
theorem integral_card_remaining_potentialRoundArcs_le (v : V)
    (hDensity : ∀ (w : W) (c : U),
      (1000 ≤ U.card ∧ 20 * (roundForbiddenColors (U := U) forbidden w).card ≤ U.card ∧
        20 * (roundForbiddenSlots (W := W) forbidden c).card ≤ U.card) ∨
      (10000 ≤ U.card ∧ 16 * (roundForbiddenColors (U := U) forbidden w).card ≤ U.card ∧
        16 * (roundForbiddenSlots (W := W) forbidden c).card ≤ U.card))
    (keptPair : ∀ (s : W) (b : U), b.val ∉ forbidden s.val →
      (roundLaw reference p).real {out | out.1 s = b ∧
        s ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    (∫ out, (((potentialRoundArcs (W \ usedSlots (kept out))
      (U \ usedColors out.1 (kept out)) arcs source label).filter fun e => target e = v).card : ℝ)
      ∂(roundLaw reference p)) ≤
      (((potentialRoundArcs W U arcs source label).filter fun e => target e = v).card : ℝ) / 70 := by
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let remainingSlots (out : RoundOutcome W U) := W \ usedSlots (kept out)
  let remainingColors (out : RoundOutcome W U) := U \ usedColors out.1 (kept out)
  let active := (potentialRoundArcs W U arcs source label).filter fun e => target e = v
  let survives (out : RoundOutcome W U) (e : E) :=
    source e ∈ remainingSlots out ∧ label e ∈ remainingColors out
  let μ := roundLaw reference p
  have hFilter (out : RoundOutcome W U) :
      ((potentialRoundArcs (remainingSlots out) (remainingColors out) arcs source label).filter
        fun e => target e = v) = active.filter (survives out) := by
    ext e
    simp only [active, survives, potentialRoundArcs, Finset.mem_filter]
    constructor
    · rintro ⟨⟨ha, hw, hc⟩, hv⟩
      exact ⟨⟨⟨ha, (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hc).1⟩, hv⟩, hw, hc⟩
    · rintro ⟨⟨⟨ha, _, _⟩, hv⟩, hw, hc⟩
      exact ⟨⟨ha, hw, hc⟩, hv⟩
  change (∫ out, (((potentialRoundArcs (remainingSlots out) (remainingColors out)
    arcs source label).filter fun e => target e = v).card : ℝ) ∂μ) ≤ (active.card : ℝ) / 70
  simp_rw [hFilter]
  rw [integral_card_filter_eq_sum_measureReal]
  calc
    _ ≤ ∑ _ ∈ active, (1 / 70 : ℝ) := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨_, heW, heU⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
      let w : W := ⟨source e, heW⟩
      let c : U := ⟨label e, heU⟩
      exact measureReal_round_pair_survives_le_one_div_seventy reference p forbidden arcs source target
        label priorRejects threshold w c (hDensity w c) keptPair
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]

end PotentialRejects

end MolloyReed.DenseColoring
