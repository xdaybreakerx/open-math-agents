import PhaseTwoExternalIteration
import Mathlib.Data.Fintype.Powerset
import Mathlib.Probability.ConditionalProbability

/-! A dense round can be sampled subject to its internal bounds,
with controlled probabilities for specific class–color pairs. -/

namespace MolloyReed.DenseColoring

open MeasureTheory ProbabilityTheory

theorem cond_isProbabilityMeasure_of_three_quarters {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (good : Set Ω) (hGood : (3 / 4 : ℝ) ≤ μ.real good) :
    IsProbabilityMeasure (cond μ good) := by
  apply cond_isProbabilityMeasure
  intro h
  rw [Measure.real, h, ENNReal.toReal_zero] at hGood
  norm_num at hGood

theorem measureReal_cond_le_four_thirds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (good event : Set Ω) (hMeas : MeasurableSet good)
    (hGood : (3 / 4 : ℝ) ≤ μ.real good) :
    (cond μ good).real event ≤ (4 / 3 : ℝ) * μ.real event := by
  have hInv : (μ.real good)⁻¹ ≤ (4 / 3 : ℝ) := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 4) hGood).trans_eq (by norm_num)
  have hInter : μ.real (good ∩ event) ≤ μ.real event :=
    measureReal_mono Set.inter_subset_right (measure_ne_top μ _)
  rw [Measure.real, cond_apply hMeas, ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact mul_le_mul hInv hInter measureReal_nonneg (by norm_num)

section Round

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

/-- A specified pair is retained with probability at most the common
marginal, including the case when the pair is forbidden. -/
theorem measureReal_roundKeptPair_le (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C) (w : W) (c : U)
    (keptPair : ∀ (s : W) (a : U), a.val ∉ forbidden s.val →
      (roundLaw reference p).real {out | out.1 s = a ∧
        s ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) :
    (roundLaw reference p).real {out | out.1 w = c ∧
      w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} ≤
      (199 / 200 : ℝ) / U.card := by
  by_cases h : c.val ∈ forbidden w.val
  · have hEmpty : {out : RoundOutcome W U | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro out ho
      obtain ⟨hColor, hKept⟩ := ho
      have hAllowed := (mem_roundKeptSlots arcs source target label priorRejects threshold
        forbidden out w).mp hKept
      exact hAllowed.2.1 (hColor.symm ▸ h)
    rw [hEmpty, measureReal_empty]
    positivity
  · exact (keptPair w c h).le

/-- Under the conditioned round law, a specified pair is assigned
with probability at most \(4/(3n)\). -/
theorem measureReal_cond_roundKeptPair_le (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (good : Set (RoundOutcome W U)) (hGood : (3 / 4 : ℝ) ≤ (roundLaw reference p).real good)
    (w : W) (c : U)
    (keptPair : ∀ (s : W) (a : U), a.val ∉ forbidden s.val →
      (roundLaw reference p).real {out | out.1 s = a ∧
        s ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) :
    (cond (roundLaw reference p) good).real {out | out.1 w = c ∧
      w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} ≤
      (4 / 3 : ℝ) / U.card := by
  refine (measureReal_cond_le_four_thirds (roundLaw reference p) good _ (Set.to_countable good).measurableSet
    hGood).trans ?_
  calc
    _ ≤ (4 / 3 : ℝ) * ((199 / 200 : ℝ) / U.card) := mul_le_mul_of_nonneg_left
      (measureReal_roundKeptPair_le reference p arcs source target label priorRejects threshold forbidden
        w c keptPair) (by norm_num)
    _ = ((4 / 3 : ℝ) * (199 / 200)) / U.card := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- In a large balanced round, a specified class and color both stay
available with probability at most \(2/105\) under the same law. -/
theorem measureReal_cond_roundPair_survives_le (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (good : Set (RoundOutcome W U)) (hGood : (3 / 4 : ℝ) ≤ (roundLaw reference p).real good)
    (w : W) (c : U) (hSize : 10000 ≤ U.card)
    (hRow : 16 * (roundForbiddenColors (U := U) forbidden w).card ≤ U.card)
    (hCol : 16 * (roundForbiddenSlots (W := W) forbidden c).card ≤ U.card)
    (keptPair : ∀ (s : W) (a : U), a.val ∉ forbidden s.val →
      (roundLaw reference p).real {out | out.1 s = a ∧
        s ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    (cond (roundLaw reference p) good).real {out | w.val ∈ W \ usedSlots (kept out) ∧
      c.val ∈ U \ usedColors out.1 (kept out)} ≤ (2 / 105 : ℝ) := by
  dsimp only
  refine (measureReal_cond_le_four_thirds (roundLaw reference p) good _ (Set.to_countable good).measurableSet
    hGood).trans ?_
  calc
    _ ≤ (4 / 3 : ℝ) * (1 / 70 : ℝ) := mul_le_mul_of_nonneg_left
      (measureReal_round_pair_survives_le_one_div_seventy reference p forbidden arcs source target
        label priorRejects threshold w c (Or.inr ⟨hSize, hRow, hCol⟩) keptPair) (by norm_num)
    _ = _ := by norm_num

end Round

scoped instance roundStateMeasurableSpace {A C E : Type*} : MeasurableSpace (RoundState A C E) := ⊤

scoped instance roundStateMeasurableSingleton {A C E : Type*} :
    MeasurableSingletonClass (RoundState A C E) := ⟨fun _ => trivial⟩

instance {A C E : Type*} [Finite A] [Finite C] [Finite E] : Finite (RoundState A C E) := by
  let : Fintype A := Fintype.ofFinite A
  let : Fintype C := Fintype.ofFinite C
  let : Fintype E := Fintype.ofFinite E
  exact Finite.of_injective (fun s : RoundState A C E => (s.slots, s.colors, s.paint, s.recorded)) (by
    rintro ⟨slots₁, colors₁, paint₁, rejects₁⟩ ⟨slots₂, colors₂, paint₂, rejects₂⟩ h
    simpa only [Prod.mk.injEq, RoundState.mk.injEq] using h)

namespace RoundState

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq V]

/-- A class that was uncolored is assigned a color exactly when the
round retained that pair. -/
theorem paint_advance_eq_some_iff_kept (s : RoundState A C E) (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (threshold : ℕ) (adjusted : A → Finset C)
    (out : RoundOutcome s.slots s.colors) (w : s.slots) (c : s.colors) (hNone : s.paint w.val = none) :
    (s.advance arcs source target label threshold adjusted out).paint w.val = some c.val ↔
      out.1 w = c ∧ w ∈ roundKeptSlots arcs source target label s.recorded threshold adjusted out := by
  let kept := roundKeptSlots arcs source target label s.recorded threshold adjusted out
  change colorAfterRound out.1 kept s.paint w.val = some c.val ↔ out.1 w = c ∧ w ∈ kept
  by_cases h : w ∈ kept
  · rw [colorAfterRound_of_pick out.1 kept s.paint w h]
    exact ⟨fun hColor => ⟨Subtype.ext (Option.some.inj hColor), h⟩,
      fun hPair => congrArg (fun x : s.colors => some x.val) hPair.1⟩
  · have hUsed : w.val ∉ usedSlots kept := by
      intro hw
      obtain ⟨z, hz, hEq⟩ := mem_usedSlots.mp hw
      exact h ((Subtype.ext hEq : z = w) ▸ hz)
    simp [colorAfterRound, hUsed, hNone, h]

/-- A new color in an advance comes from its current unused pool. -/
theorem paint_advance_new_color_mem (s : RoundState A C E) (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (threshold : ℕ) (adjusted : A → Finset C)
    (out : RoundOutcome s.slots s.colors) {w : A} {c : C}
    (hNone : s.paint w = none)
    (hNew : (s.advance arcs source target label threshold adjusted out).paint w = some c) :
    c ∈ s.colors := by
  let kept := roundKeptSlots arcs source target label s.recorded threshold adjusted out
  have hUsed : w ∈ usedSlots kept := by
    by_contra h
    change colorAfterRound out.1 kept s.paint w = some c at hNew
    rw [colorAfterRound, if_neg h, hNone] at hNew
    cases hNew
  obtain ⟨z, hz, rfl⟩ := mem_usedSlots.mp hUsed
  have hColor := colorAfterRound_of_pick out.1 kept s.paint z hz
  exact Option.some.inj (hColor.symm.trans hNew) ▸ (out.1 z).property

end RoundState

end MolloyReed.DenseColoring

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory ProbabilityTheory MolloyReed.DenseColoring
open scoped MolloyReed.DenseColoring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- The conditioned law on the next dense state keeps the internal
invariants almost surely and controls every class–color pair. -/
theorem exists_denseState_advance_distribution (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) (s : P.DenseState j)
    (baseline : Finset (P.InternalArc j)) (threshold : ℕ) (κ : ℝ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (valid : s.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hThreshold : 1601 ≤ threshold) (hSize : 10000 ≤ s.colors.card)
    (hκ : 0 ≤ κ) (hScale : 400000 * κ ≤ Real.sqrt s.colors.card)
    (hInvariant : P.DenseStateEnvelope label j s κ)
    (hBudget : denseRoundFailureBudget s.slots.card (P.block j).card threshold
      (κ * Real.sqrt s.colors.card / 2) (κ * Real.sqrt s.colors.card / 2) ≤ 1 / 4) :
    ∃ ν : Measure (P.DenseState j), IsProbabilityMeasure ν ∧
      (∀ᵐ next ∂ν,
        next.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
          (fun e => label e.val.2 e.val.1) threshold ∧
        P.DenseStateEnvelope label j next κ ∧
        (s.colors.card : ℝ) / 16 ≤ (next.colors.card : ℝ) ∧
        (next.colors.card : ℝ) ≤ (s.colors.card : ℝ) / 8 ∧
        next.slots ⊆ s.slots ∧ next.colors ⊆ s.colors ∧
        (∀ w c, s.paint w = some c → next.paint w = some c) ∧
        (∀ w c, s.paint w = none → next.paint w = some c → c ∈ s.colors)) ∧
      (∀ (w : s.slots) (c : s.colors), ν.real {next | next.paint w.val = some c.val} ≤
        (4 / 3 : ℝ) / s.colors.card) ∧
      ∀ (w : s.slots) (c : s.colors), ν.real {next | w.val ∈ next.slots ∧ c.val ∈ next.colors} ≤ (2 / 105 : ℝ) := by
  let n := s.colors.card
  let t := n / 32
  let f := P.denseStateForbiddenCap label j s
  let potential := P.denseStatePotentialCap label j s
  let deviation := κ * Real.sqrt n / 2
  have hDev : 0 ≤ deviation := by dsimp [deviation]; positivity
  have hPadding : denseRoundPaddingAdmissible n t := Or.inr ⟨hSize, by omega⟩
  have hForbidden : f ≤ t := denseForbiddenCap_le_padding n f potential κ hSize hScale hInvariant
  have hRows (w : s.slots) :
      (roundForbiddenColors (U := s.colors) (P.denseStateForbidden label j s) w).card ≤ t :=
    (P.roundForbiddenColors_le_denseStateForbiddenCap label j s w).trans hForbidden
  have hCols (c : s.colors) :
      (roundForbiddenSlots (W := s.slots) (P.denseStateForbidden label j s) c).card ≤ t :=
    (P.roundForbiddenSlots_le_denseStateForbiddenCap label j s c).trans hForbidden
  have hPot (v : V) (hv : v ∈ P.block j) :
      (P.potentialRejectNeighbors label s.slots s.colors v).card ≤ potential :=
    Finset.le_sup (f := fun x => (P.potentialRejectNeighbors label s.slots s.colors x).card) hv
  obtain ⟨adjusted, ref, p, good, hRow, hCol, hPair, hMass, hGood⟩ :=
    P.exists_denseState_good_advance_law label j s baseline threshold t potential proper symmetric valid
      hThreshold hPadding hRows hCols hPot deviation deviation hDev hDev
  have hRows' (w : s.slots) : 16 * (roundForbiddenColors (U := s.colors) adjusted w).card ≤ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset s.colors))
      (fun c => c.val ∈ adjusted w.val)
    change (roundForbiddenColors (U := s.colors) adjusted w).card +
      (roundAllowedColors (U := s.colors) adjusted w).card = _ at h
    rw [hRow w, Finset.card_univ, Fintype.card_coe] at h
    change (roundForbiddenColors (U := s.colors) adjusted w).card + (n - 2 * t) = n at h
    omega
  have hCols' (c : s.colors) : 16 * (roundForbiddenSlots (W := s.slots) adjusted c).card ≤ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset s.slots))
      (fun w => c.val ∈ adjusted w.val)
    change (roundForbiddenSlots (W := s.slots) adjusted c).card +
      (roundAllowedSlots (W := s.slots) adjusted c).card = _ at h
    rw [hCol c, Finset.card_univ, Fintype.card_coe, valid.card_eq] at h
    change (roundForbiddenSlots (W := s.slots) adjusted c).card + (n - 2 * t) = n at h
    omega
  have hProb : (3 / 4 : ℝ) ≤ (roundLaw ref p).real good := by linarith
  let μ := cond (roundLaw ref p) good
  let : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_three_quarters (roundLaw ref p) good hProb
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let hue (e : P.InternalArc j) := label e.val.2 e.val.1
  let next := s.advance arcs source target hue threshold adjusted
  have hMeas : Measurable next := measurable_of_countable _
  refine ⟨μ.map next, Measure.isProbabilityMeasure_map hMeas.aemeasurable, ?_, ?_, ?_⟩
  · apply (ae_map_iff hMeas.aemeasurable (Set.to_countable _).measurableSet).mpr
    apply ae_cond_of_forall_mem (Set.to_countable good).measurableSet
    intro out hout
    obtain ⟨hValid, hPaint, hLow, hHigh, hNext⟩ := P.denseState_goodAdvance_preserves_envelope
      label j s baseline threshold κ valid hSize hκ hScale hInvariant adjusted out (hGood out hout)
    refine ⟨hValid, hNext, hLow, hHigh, Finset.sdiff_subset, Finset.sdiff_subset, hPaint, ?_⟩
    exact fun _ _ => s.paint_advance_new_color_mem arcs source target hue threshold adjusted out
  · intro w c
    rw [Measure.real, Measure.map_apply hMeas (Set.to_countable _).measurableSet]
    have hEvent : next ⁻¹' {next | next.paint w.val = some c.val} =
        {out | out.1 w = c ∧ w ∈ roundKeptSlots arcs source target hue s.recorded threshold adjusted out} := by
      ext out
      exact s.paint_advance_eq_some_iff_kept arcs source target hue threshold adjusted out w c
        ((valid.uncolored w.val).mpr w.property)
    rw [hEvent]
    exact measureReal_cond_roundKeptPair_le ref p arcs source target hue s.recorded threshold adjusted
      good hProb w c hPair
  · intro w c
    rw [Measure.real, Measure.map_apply hMeas (Set.to_countable _).measurableSet]
    exact measureReal_cond_roundPair_survives_le ref p arcs source target hue s.recorded threshold adjusted
      good hProb w c hSize (hRows' w) (hCols' c) hPair

end MolloyReed.RandomClassColors.InitialClassPartition
