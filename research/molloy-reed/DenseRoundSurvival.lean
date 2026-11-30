import DenseRoundBalance

/-! Balanced forbidden degrees give a common survival probability on
both sides of a round. This also counts survivors of any fixed subset. -/

namespace MolloyReed.DenseColoring

open MeasureTheory

/-- If at most one fortieth of the pairs in each row and column were
originally forbidden, the balanced round has survival probability at
most `219 / 4000` on each side. -/
theorem balanced_survival_factor_le (n t : ℕ) (hPos : 0 < n) (hThin : 40 * t ≤ n) :
    1 - ((n - 2 * t : ℕ) : ℝ) * ((199 / 200 : ℝ) / n) ≤ (219 / 4000 : ℝ) := by
  have hSub : 2 * t ≤ n := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast hPos
  have ht : (40 : ℝ) * t ≤ n := by exact_mod_cast hThin
  have hRatio : (19 / 20 : ℝ) ≤ ((n : ℝ) - 2 * t) / n := by
    apply (le_div_iff₀ hn).mpr
    linarith
  rw [Nat.cast_sub hSub, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = 1 - (199 / 200 : ℝ) * (((n : ℝ) - 2 * t) / n) := by ring
    _ ≤ _ := by linarith

theorem integral_card_filter_eq_sum_measureReal {D I : Type*} [Finite D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (μ : Measure D) [IsFiniteMeasure μ]
    (tracked : Finset I) (survives : D → I → Prop) [∀ out i, Decidable (survives out i)] :
    (∫ out, ((tracked.filter (survives out)).card : ℝ) ∂μ) =
      ∑ i ∈ tracked, μ.real {out | survives out i} := by
  classical
  let events (i : I) : Set D := {out | survives out i}
  have hCount (out : D) : ((tracked.filter (survives out)).card : ℝ) =
      ∑ i ∈ tracked, (events i).indicator (1 : D → ℝ) out := by
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
    congr
  simp_rw [hCount]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have hMeas (i : I) : MeasurableSet (events i) := (Set.to_countable _).measurableSet
  simp_rw [integral_indicator_one (hMeas _)]
  rfl

private theorem integral_card_filter_of_constant_probability {D I : Type*} [Finite D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (μ : Measure D) [IsFiniteMeasure μ]
    (tracked : Finset I) (survives : D → I → Prop) [∀ out i, Decidable (survives out i)]
    (probability : ℝ) (hProb : ∀ i ∈ tracked, μ.real {out | survives out i} = probability) :
    (∫ out, ((tracked.filter (survives out)).card : ℝ) ∂μ) = tracked.card * probability := by
  rw [integral_card_filter_eq_sum_measureReal]
  calc
    _ = ∑ _ ∈ tracked, probability := Finset.sum_congr rfl hProb
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

/-- With the same number of allowed partners in every row and column,
any fixed set of unused colors or uncolored slots shrinks in expectation
by the common survival factor. -/
theorem integral_tracked_survivors_of_balanced_round (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (m : ℕ) (rowBalance : ∀ w : W, (roundAllowedColors (U := U) forbidden w).card = m)
    (colBalance : ∀ c : U, (roundAllowedSlots (W := W) forbidden c).card = m)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
          (199 / 200 : ℝ) / U.card)
    (trackedSlots : Finset W) (trackedColors : Finset U) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    let μ := roundLaw reference p
    let survival := 1 - (m : ℝ) * ((199 / 200 : ℝ) / U.card)
    (∫ out, ((trackedSlots.filter fun w => w.val ∈ W \ usedSlots (kept out)).card : ℝ) ∂μ) =
      (trackedSlots.card : ℝ) * survival ∧
    (∫ out, ((trackedColors.filter fun c => c.val ∈ U \ usedColors out.1 (kept out)).card : ℝ) ∂μ) =
      (trackedColors.card : ℝ) * survival := by
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let μ := roundLaw reference p
  let survival := 1 - (m : ℝ) * ((199 / 200 : ℝ) / U.card)
  refine ⟨integral_card_filter_of_constant_probability μ trackedSlots _ survival ?_,
    integral_card_filter_of_constant_probability μ trackedColors _ survival ?_⟩
  · intro w _
    let event : Set (RoundOutcome W U) := {out | w ∈ kept out}
    have hEvent : {out : RoundOutcome W U | w.val ∈ W \ usedSlots (kept out)} = eventᶜ := by
      ext out
      change w.val ∈ W \ usedSlots (kept out) ↔ w ∉ kept out
      have hUsed : w.val ∈ usedSlots (kept out) ↔ w ∈ kept out := by
        constructor
        · intro hw
          obtain ⟨s, hs, hEq⟩ := mem_usedSlots.mp hw
          have hEq' : s = w := Subtype.ext hEq
          exact hEq' ▸ hs
        · exact fun hw => mem_usedSlots.mpr ⟨w, hw, rfl⟩
      exact ⟨fun h hw => (Finset.mem_sdiff.mp h).2 (hUsed.mpr hw),
        fun h => Finset.mem_sdiff.mpr ⟨w.property, fun hw => h (hUsed.mp hw)⟩⟩
    change μ.real {out | w.val ∈ W \ usedSlots (kept out)} = survival
    rw [hEvent, measureReal_compl (Set.to_countable event).measurableSet, probReal_univ]
    have hRetain := measureReal_roundKeptSlot reference p arcs source target label priorRejects
      threshold forbidden w (keptPair w)
    rw [rowBalance w] at hRetain
    change 1 - μ.real event = _
    rw [show μ.real event = _ from hRetain]
  · intro c _
    let event : Set (RoundOutcome W U) := {out | c.val ∈ usedColors out.1 (kept out)}
    have hEvent : {out : RoundOutcome W U | c.val ∈ U \ usedColors out.1 (kept out)} = eventᶜ := by
      ext out
      change c.val ∈ U \ usedColors out.1 (kept out) ↔ c.val ∉ usedColors out.1 (kept out)
      exact ⟨fun h => (Finset.mem_sdiff.mp h).2, fun h => Finset.mem_sdiff.mpr ⟨c.property, h⟩⟩
    change μ.real {out | c.val ∈ U \ usedColors out.1 (kept out)} = survival
    rw [hEvent, measureReal_compl (Set.to_countable event).measurableSet, probReal_univ]
    have hUsed := measureReal_roundUsedColor reference p arcs source target label priorRejects
      threshold forbidden c (fun w => keptPair w c)
    rw [colBalance c] at hUsed
    change 1 - μ.real event = _
    rw [show μ.real event = _ from hUsed]

end MolloyReed.DenseColoring
