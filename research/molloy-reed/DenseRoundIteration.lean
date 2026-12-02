import DenseRoundState
import InitialDenseRound

/-! Choose a round in which the size and degree estimates all hold. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory MolloyReed.DenseColoring
open scoped MolloyReed.DenseColoring

attribute [local instance] InitialClassPartition.groupDecidableEq

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

abbrev DenseState (P : InitialClassPartition G d) (j : P.Group) :=
  RoundState (P.Slot j) (Fin (d + 1)) (P.InternalArc j)

def denseStateForbidden (P : InitialClassPartition G d) (label : V → V → Fin (d + 1)) (j : P.Group)
    (s : P.DenseState j) : P.Slot j → Finset (Fin (d + 1)) :=
  rejectTargetForbiddenColors Finset.univ (P.internalArcSource j) (fun (e : P.InternalArc j) => e.val.2)
    (fun e => label e.val.2 e.val.1) s.recorded

noncomputable def initialDenseState (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (j : P.Group) : P.DenseState j where
  slots := P.uncoloredGroupClasses label gap limit F seed sample j
  colors := P.unusedSampledColors label gap limit F seed sample j
  paint w := P.initialClassPaintAfterRejects label gap limit F seed sample ⟨j, w⟩
  recorded := ∅

theorem initialDenseState_valid (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (j : P.Group) (threshold : ℕ) (hThreshold : 0 < threshold) :
    let s := P.initialDenseState label gap limit F seed sample j
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let source := P.internalArcSource j
    let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
    let baseline := arcs.filter fun e => s.paint (source e) = some (arcColor e)
    s.Valid arcs baseline source (fun e => e.val.2) arcColor threshold := by
  let s := P.initialDenseState label gap limit F seed sample j
  have hCard : s.slots.card = s.colors.card := by
    change (P.uncoloredGroupClasses label gap limit F seed sample j).card =
      (P.unusedSampledColors label gap limit F seed sample j).card
    simpa only [Fintype.card_coe] using Fintype.card_congr (P.initialDenseMatching label gap limit F seed sample j)
  obtain ⟨hUncolored, hInj, hUnused⟩ := P.initialDensePaint_ready label gap limit F seed sample j
  dsimp only
  refine ⟨hCard, hUncolored, (fun {_ _ _} => hInj _ _ _), (fun {_ _} => hUnused _ _), ?_, ?_⟩
  · simp only [initialDenseState, Finset.union_empty]
  · intro v
    simpa only [initialDenseState, Finset.filter_empty, Finset.card_empty] using hThreshold

theorem initialDenseState_forbidden_empty (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (j : P.Group) (w : P.Slot j) :
    P.denseStateForbidden label j (P.initialDenseState label gap limit F seed sample j) w = ∅ := by
  simp [denseStateForbidden, initialDenseState, rejectTargetForbiddenColors, rejectTargetShadow]

noncomputable def denseRoundTail (n : ℕ) (matchingCost coinVariance x y : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / (2 * (n : ℝ) * matchingCost ^ 2)) +
    Real.exp (-(y ^ 2) / (2 * ((n : ℝ) * coinVariance)))

noncomputable def denseRoundFailureBudget (n vertices threshold : ℕ) (x y : ℝ) : ℝ :=
  2 * denseRoundTail n (2 + 4 * (threshold - 1) : ℕ) (1 / 4) x y +
    (vertices : ℝ) * denseRoundTail n (3 * (2 + 4 * (threshold - 1)) + 2 : ℕ) ((3 / 2) ^ 2) x y +
    (2 * (n : ℝ)) * (denseRoundTail n (4 + 4 * (threshold - 1) : ℕ) (1 / 4) x y +
      denseRoundTail n ((4 + 4 * (threshold - 1)) * 2 * 2 : ℕ) (2 ^ 2) x y)

/-- A single scale controls all the failure terms in the round. -/
theorem denseRoundFailureBudget_le_exp (n vertices threshold : ℕ) (x y L : ℝ)
    (hn : 0 < n) (hThreshold : 0 < threshold) (hL : 0 ≤ L)
    (hx : 2 * (n : ℝ) * (16 * (threshold : ℝ)) ^ 2 * L ≤ x ^ 2)
    (hy : 8 * (n : ℝ) * L ≤ y ^ 2) :
    denseRoundFailureBudget n vertices threshold x y ≤
      2 * (2 + (vertices : ℝ) + 4 * (n : ℝ)) * Real.exp (-L) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hTail (k : ℕ) (q : ℝ) (hk : 0 < k) (hMax : k ≤ 16 * threshold) (hq : 0 < q) (hqMax : q ≤ 4) :
      denseRoundTail n k q x y ≤ 2 * Real.exp (-L) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hMax' : (k : ℝ) ≤ 16 * (threshold : ℝ) := by exact_mod_cast hMax
    have hSquare : (k : ℝ) ^ 2 ≤ (16 * (threshold : ℝ)) ^ 2 := by gcongr
    let matchDen := 2 * (n : ℝ) * (k : ℝ) ^ 2
    let coinDen := 2 * ((n : ℝ) * q)
    have hMatchDen : 0 < matchDen := by dsimp [matchDen]; positivity
    have hCoinDen : 0 < coinDen := by dsimp [coinDen]; positivity
    have hx' : L ≤ x ^ 2 / matchDen := by
      apply (le_div_iff₀ hMatchDen).mpr
      calc
        _ = 2 * (n : ℝ) * (k : ℝ) ^ 2 * L := by dsimp [matchDen]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSquare (by positivity)) hL).trans hx
    have hy' : L ≤ y ^ 2 / coinDen := by
      apply (le_div_iff₀ hCoinDen).mpr
      calc
        _ = 2 * (n : ℝ) * q * L := by dsimp [coinDen]; ring
        _ ≤ 2 * (n : ℝ) * 4 * L := by gcongr
        _ = 8 * (n : ℝ) * L := by ring
        _ ≤ _ := hy
    have hFirst : Real.exp (-(x ^ 2) / matchDen) ≤ Real.exp (-L) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      exact neg_le_neg hx'
    have hSecond : Real.exp (-(y ^ 2) / coinDen) ≤ Real.exp (-L) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      exact neg_le_neg hy'
    change Real.exp (-(x ^ 2) / matchDen) + Real.exp (-(y ^ 2) / coinDen) ≤ _
    rw [two_mul]
    exact add_le_add hFirst hSecond
  have a := hTail (2 + 4 * (threshold - 1)) (1 / 4) (by omega) (by omega) (by norm_num) (by norm_num)
  have b := hTail (3 * (2 + 4 * (threshold - 1)) + 2) ((3 / 2) ^ 2)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have c := hTail (4 + 4 * (threshold - 1)) (1 / 4) (by omega) (by omega) (by norm_num) (by norm_num)
  have e := hTail ((4 + 4 * (threshold - 1)) * 2 * 2) (2 ^ 2)
    (by omega) (by omega) (by norm_num) (by norm_num)
  unfold denseRoundFailureBudget
  calc
    _ ≤ 2 * (2 * Real.exp (-L)) + (vertices : ℝ) * (2 * Real.exp (-L)) +
        (2 * (n : ℝ)) * (2 * Real.exp (-L) + 2 * Real.exp (-L)) := by
      gcongr
    _ = _ := by ring

/-- The logarithm of the number of events suffices for choosing both
deviations and obtaining a positive probability of a good round. -/
theorem denseRoundFailureBudget_lt_one_of_log_deviations (n vertices threshold : ℕ) (x y : ℝ)
    (hn : 0 < n) (hThreshold : 0 < threshold) :
    let L := Real.log (4 * (2 + (vertices : ℝ) + 4 * (n : ℝ)))
    2 * (n : ℝ) * (16 * (threshold : ℝ)) ^ 2 * L ≤ x ^ 2 →
    8 * (n : ℝ) * L ≤ y ^ 2 →
    denseRoundFailureBudget n vertices threshold x y < 1 := by
  let count := 2 + (vertices : ℝ) + 4 * (n : ℝ)
  let L := Real.log (4 * count)
  have hPos : 0 < count := by dsimp [count]; positivity
  have hL : 0 ≤ L := Real.log_nonneg (by
    dsimp [count]
    have hv : (0 : ℝ) ≤ vertices := Nat.cast_nonneg _
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith)
  dsimp only
  intro hx hy
  have h := denseRoundFailureBudget_le_exp n vertices threshold x y L hn hThreshold hL hx hy
  have hExp : Real.exp (-L) = (4 * count)⁻¹ := by
    dsimp only [L]
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 4 * count)]
  calc
    _ ≤ 2 * count * Real.exp (-L) := h
    _ = 1 / 2 := by
      rw [hExp]
      field_simp [hPos.ne']
      norm_num
    _ < 1 := by norm_num

private theorem real_iUnion_le_card_mul {Ω I : Type*} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (event : I → Set Ω) (b : ℝ) (h : ∀ i, μ.real (event i) ≤ b) :
    μ.real (⋃ i, event i) ≤ (Fintype.card I : ℝ) * b := by
  classical
  rw [show (⋃ i, event i) = ⋃ i ∈ (Finset.univ : Finset I), event i by simp]
  calc
    _ ≤ ∑ i : I, μ.real (event i) := measureReal_biUnion_finset_le Finset.univ event
    _ ≤ ∑ _ : I, b := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The internal inequalities required of a dense round. -/
def DenseStateGoodAdvance (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (j : P.Group) (s : P.DenseState j) (baseline : Finset (P.InternalArc j))
    (threshold t potentialCap : ℕ) (x y : ℝ) (adjusted : P.Slot j → Finset (Fin (d + 1)))
    (out : RoundOutcome s.slots s.colors) : Prop :=
    let m := s.colors.card - 2 * t
    let sizeMean := (s.slots.card : ℝ) - (199 / 200 : ℝ) * m
    let survival := 1 - (m : ℝ) * ((199 / 200 : ℝ) / s.colors.card)
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let source := P.internalArcSource j
    let target (e : P.InternalArc j) := e.val.2
    let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
    let next := s.advance arcs source target arcColor threshold adjusted out
    next.Valid arcs baseline source target arcColor threshold ∧
    (∀ w c, s.paint w = some c → next.paint w = some c) ∧
    sizeMean - (x + y) < (next.slots.card : ℝ) ∧
    (next.slots.card : ℝ) < sizeMean + (x + y) ∧
    (∀ v ∈ P.block j, ((P.potentialRejectNeighbors label next.slots next.colors v).card : ℝ) <
      ((P.potentialRejectNeighbors label s.slots s.colors v).card : ℝ) / 70 + (x + y)) ∧
    (∀ w : next.slots, ∃ old : s.slots, old.val = w.val ∧
      ((roundForbiddenColors (U := next.colors) (P.denseStateForbidden label j next) w).card : ℝ) <
        ((roundForbiddenColors (U := s.colors) (P.denseStateForbidden label j s) old).card : ℝ) *
          survival + (x + y) + ((199 / 100 : ℝ) * potentialCap + (x + y))) ∧
    (∀ c : next.colors, ∃ old : s.colors, old.val = c.val ∧
      ((roundForbiddenSlots (W := next.slots) (P.denseStateForbidden label j next) c).card : ℝ) <
        ((roundForbiddenSlots (W := s.slots) (P.denseStateForbidden label j s) old).card : ℝ) *
          survival + (x + y) + ((199 / 100 : ℝ) * potentialCap + (x + y)))

/-- The balanced round law comes with a set on which all the internal
inequalities hold, of mass at least one minus the internal failure budget. -/
theorem exists_denseState_good_advance_law (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (j : P.Group) (s : P.DenseState j) (baseline : Finset (P.InternalArc j)) (threshold t potentialCap : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (valid : s.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hThreshold : 1601 ≤ threshold) (hPadding : denseRoundPaddingAdmissible s.colors.card t)
    (hRows : ∀ w : s.slots, (roundForbiddenColors (U := s.colors) (P.denseStateForbidden label j s) w).card ≤ t)
    (hCols : ∀ c : s.colors, (roundForbiddenSlots (W := s.slots) (P.denseStateForbidden label j s) c).card ≤ t)
    (hPotential : ∀ v ∈ P.block j, (P.potentialRejectNeighbors label s.slots s.colors v).card ≤ potentialCap)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let m := s.colors.card - 2 * t
    ∃ (adjusted : P.Slot j → Finset (Fin (d + 1))) (ref : s.slots ≃ s.colors)
      (p : s.slots → s.colors → unitInterval) (good : Set (RoundOutcome s.slots s.colors)),
      let kept := roundKeptSlots (W := s.slots) (U := s.colors) (Finset.univ : Finset (P.InternalArc j))
        (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1) s.recorded threshold adjusted
      (∀ w : s.slots, (roundAllowedColors (U := s.colors) adjusted w).card = m) ∧
      (∀ c : s.colors, (roundAllowedSlots (W := s.slots) adjusted c).card = m) ∧
      (∀ (w : s.slots) (c : s.colors), c.val ∉ adjusted w.val →
        (roundLaw ref p).real {out | out.1 w = c ∧ w ∈ kept out} = (199 / 200 : ℝ) / s.colors.card) ∧
      1 - denseRoundFailureBudget s.slots.card (P.block j).card threshold x y ≤ (roundLaw ref p).real good ∧
      ∀ out ∈ good, P.DenseStateGoodAdvance label j s baseline threshold t potentialCap x y adjusted out := by
  classical
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  let old := P.denseStateForbidden label j s
  let m := s.colors.card - 2 * t
  let μSize := (s.slots.card : ℝ) - (199 / 200 : ℝ) * m
  let δ := 1 - (m : ℝ) * ((199 / 200 : ℝ) / s.colors.card)
  let ref : s.slots ≃ s.colors := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using valid.card_eq)
  have hSize := hPadding.card_lower
  have hRoom : 9 * t ≤ s.slots.card := valid.card_eq.symm ▸ hPadding.room
  obtain ⟨adjusted, hExtend, hRow, hCol⟩ := exists_balanced_forbidden ref old t hRoom hRows hCols
  have hOldTarget (e : P.InternalArc j) (he : target e ∈ s.recorded.image target) :
      arcColor e ∈ old (source e) :=
    mem_rejectTargetForbiddenColors_of_mem arcs source target arcColor s.recorded e (Finset.mem_univ _) he
  obtain ⟨p, hPair, _, _⟩ := P.exists_balanced_dense_round label j proper symmetric ref s.recorded threshold
    adjusted hThreshold (by omega) (fun e he => hExtend _ (hOldTarget e he)) m hRow
  let μ := roundLaw ref p
  let kept := roundKeptSlots (W := s.slots) (U := s.colors) arcs source target arcColor s.recorded threshold adjusted
  let next := s.advance arcs source target arcColor threshold adjusted
  let sizeBadLow : Set (RoundOutcome s.slots s.colors) := {out | ((next out).slots.card : ℝ) ≤ μSize - (x + y)}
  let sizeBadHigh : Set (RoundOutcome s.slots s.colors) := {out | μSize + (x + y) ≤ ((next out).slots.card : ℝ)}
  let potentialBad (v : ↥(P.block j)) : Set (RoundOutcome s.slots s.colors) :=
    {out | ((P.potentialRejectNeighbors label s.slots s.colors v.val).card : ℝ) / 70 + (x + y) ≤
      ((P.potentialRejectNeighbors label (next out).slots (next out).colors v.val).card : ℝ)}
  let rowBad (w : s.slots) : Set (RoundOutcome s.slots s.colors) :=
    {out | ((roundForbiddenColors (U := s.colors) old w).card : ℝ) * δ + (x + y) +
      ((199 / 100 : ℝ) * potentialCap + (x + y)) ≤
      ((rejectTargetShadow ((potentialRoundArcs (next out).slots (next out).colors arcs source arcColor).filter
        fun e => source e = w.val) target arcColor (next out).recorded).card : ℝ)}
  let colBad (c : s.colors) : Set (RoundOutcome s.slots s.colors) :=
    {out | ((roundForbiddenSlots (W := s.slots) old c).card : ℝ) * δ + (x + y) +
      ((199 / 100 : ℝ) * potentialCap + (x + y)) ≤
      ((rejectTargetShadow ((potentialRoundArcs (next out).slots (next out).colors arcs source arcColor).filter
        fun e => arcColor e = c.val) target source (next out).recorded).card : ℝ)}
  let a := denseRoundTail s.slots.card (2 + 4 * (threshold - 1) : ℕ) (1 / 4) x y
  let b := denseRoundTail s.slots.card (3 * (2 + 4 * (threshold - 1)) + 2 : ℕ) ((3 / 2) ^ 2) x y
  let c := denseRoundTail s.slots.card (4 + 4 * (threshold - 1) : ℕ) (1 / 4) x y +
    denseRoundTail s.slots.card ((4 + 4 * (threshold - 1)) * 2 * 2 : ℕ) (2 ^ 2) x y
  have hPairs (w : s.slots) (k : s.colors) :
      (arcs.filter fun e => source e = w.val ∧ arcColor e = k.val).card ≤ 2 :=
    P.card_internalArcs_from_class_color_le_two label j proper symmetric w.val k.val
  have hMean : (∫ out, ((kept out).card : ℝ) ∂μ) = (199 / 200 : ℝ) * m :=
    integral_card_roundKeptSlots_of_balanced_rows ref p arcs source target arcColor s.recorded threshold
      adjusted m (by omega) hRow hPair
  have hLow : μ.real sizeBadLow ≤ a := by
    have h := measureReal_roundKeptSlots_above_mean_le ref p arcs source target arcColor s.recorded threshold
      adjusted hPairs x y hx hy
    dsimp only at h
    rw [hMean] at h
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans h
    intro out hout
    change ((s.slots \ usedSlots (kept out)).card : ℝ) ≤ μSize - (x + y) at hout
    rw [RoundState.cast_card_slots_sdiff_usedSlots] at hout
    change x + y ≤ ((kept out).card : ℝ) - (199 / 200 : ℝ) * m
    dsimp only [μSize] at hout
    linarith
  have hHigh : μ.real sizeBadHigh ≤ a := by
    have h := measureReal_roundKeptSlots_below_mean_le ref p arcs source target arcColor s.recorded threshold
      adjusted hPairs x y hx hy
    dsimp only at h
    rw [hMean] at h
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans h
    intro out hout
    change μSize + (x + y) ≤ ((s.slots \ usedSlots (kept out)).card : ℝ) at hout
    rw [RoundState.cast_card_slots_sdiff_usedSlots] at hout
    change x + y ≤ (199 / 200 : ℝ) * m - ((kept out).card : ℝ)
    dsimp only [μSize] at hout
    linarith
  have hPot (v : ↥(P.block j)) : μ.real (potentialBad v) ≤ b :=
    P.measureReal_potentialRejectNeighbors_after_round_ge_le label j proper symmetric ref p s.recorded threshold
      adjusted t hPadding hRow hCol v.val v.property x y hx hy hPair
  have hCol' (k : s.colors) : (roundAllowedSlots (W := s.slots) adjusted k).card = m :=
    (hCol k).trans (by rw [valid.card_eq])
  have hRowsCols :=
    P.measureReal_internal_next_forbidden_degrees_ge_le label j proper symmetric ref p s.recorded threshold
      old adjusted potentialCap m (by omega) hPotential hOldTarget hRow hCol' x y hx hy hPair
  have hRows' (w : s.slots) : μ.real (rowBad w) ≤ c := hRowsCols.1 w
  have hCols' (k : s.colors) : μ.real (colBad k) ≤ c := hRowsCols.2 k
  let bad := sizeBadLow ∪ (sizeBadHigh ∪ ((⋃ v, potentialBad v) ∪ ((⋃ w, rowBad w) ∪ (⋃ k, colBad k))))
  have hPotUnion : μ.real (⋃ v, potentialBad v) ≤ ((P.block j).card : ℝ) * b := by
    simpa only [Fintype.card_coe] using real_iUnion_le_card_mul μ potentialBad b hPot
  have hRowUnion : μ.real (⋃ w, rowBad w) ≤ (s.slots.card : ℝ) * c := by
    simpa only [Fintype.card_coe] using real_iUnion_le_card_mul μ rowBad c hRows'
  have hColUnion : μ.real (⋃ k, colBad k) ≤ (s.slots.card : ℝ) * c := by
    simpa only [Fintype.card_coe, ← valid.card_eq] using real_iUnion_le_card_mul μ colBad c hCols'
  have hBad : μ.real bad ≤ denseRoundFailureBudget s.slots.card (P.block j).card threshold x y := by
    have h₁ := measureReal_union_le (μ := μ) sizeBadLow
      (sizeBadHigh ∪ ((⋃ v, potentialBad v) ∪ ((⋃ w, rowBad w) ∪ (⋃ k, colBad k))))
    have h₂ := measureReal_union_le (μ := μ) sizeBadHigh
      ((⋃ v, potentialBad v) ∪ ((⋃ w, rowBad w) ∪ (⋃ k, colBad k)))
    have h₃ := measureReal_union_le (μ := μ) (⋃ v, potentialBad v) ((⋃ w, rowBad w) ∪ (⋃ k, colBad k))
    have h₄ := measureReal_union_le (μ := μ) (⋃ w, rowBad w) (⋃ k, colBad k)
    change μ.real bad ≤ _ at h₁
    change μ.real bad ≤ 2 * a + ((P.block j).card : ℝ) * b + (2 * (s.slots.card : ℝ)) * c
    linarith
  refine ⟨adjusted, ref, p, badᶜ, hRow, hCol', hPair, ?_, ?_⟩
  · change _ ≤ μ.real badᶜ
    rw [measureReal_compl (Set.to_countable bad).measurableSet, probReal_univ]
    linarith
  intro out hOut
  change out ∉ bad at hOut
  have hV (v : ↥(P.block j)) : out ∉ potentialBad v :=
    fun h => hOut (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨v, h⟩))))
  have hW (w : s.slots) : out ∉ rowBad w :=
    fun h => hOut (Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨w, h⟩)))))
  have hU (k : s.colors) : out ∉ colBad k :=
    fun h => hOut (Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩)))))
  refine ⟨s.valid_advance arcs baseline source target arcColor threshold adjusted out valid,
    ?_, lt_of_not_ge (fun h => hOut (Or.inl h)), lt_of_not_ge (fun h => hOut (Or.inr (Or.inl h))),
    fun v hv => lt_of_not_ge (hV ⟨v, hv⟩), ?_, ?_⟩
  · exact fun _ _ h => s.paint_advance_extends arcs source target arcColor threshold adjusted out
      (fun w hw => (valid.uncolored w).mpr hw) h
  · intro w
    let w₀ : s.slots := ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩
    refine ⟨w₀, rfl, ?_⟩
    have hEq := card_roundForbiddenColors_rejectTargets_eq (U := (next out).colors)
      arcs source target arcColor (next out).recorded w
    change ((roundForbiddenColors (U := (next out).colors)
      (rejectTargetForbiddenColors arcs source target arcColor (next out).recorded) w).card : ℝ) < _
    rw [hEq]
    exact lt_of_not_ge (hW w₀)
  · intro k
    let k₀ : s.colors := ⟨k.val, (Finset.mem_sdiff.mp k.property).1⟩
    refine ⟨k₀, rfl, ?_⟩
    have hEq := card_roundForbiddenSlots_rejectTargets_eq (W := (next out).slots)
      arcs source target arcColor (next out).recorded k
    change ((roundForbiddenSlots (W := (next out).slots)
      (rejectTargetForbiddenColors arcs source target arcColor (next out).recorded) k).card : ℝ) < _
    rw [hEq]
    exact lt_of_not_ge (hU k₀)

/-- A sufficiently small internal failure budget gives a good round. -/
theorem exists_denseState_advance_good (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (j : P.Group) (s : P.DenseState j) (baseline : Finset (P.InternalArc j)) (threshold t potentialCap : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (valid : s.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hThreshold : 1601 ≤ threshold) (hPadding : denseRoundPaddingAdmissible s.colors.card t)
    (hRows : ∀ w : s.slots, (roundForbiddenColors (U := s.colors) (P.denseStateForbidden label j s) w).card ≤ t)
    (hCols : ∀ c : s.colors, (roundForbiddenSlots (W := s.slots) (P.denseStateForbidden label j s) c).card ≤ t)
    (hPotential : ∀ v ∈ P.block j, (P.potentialRejectNeighbors label s.slots s.colors v).card ≤ potentialCap)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hBudget : denseRoundFailureBudget s.slots.card (P.block j).card threshold x y < 1) :
    ∃ adjusted : P.Slot j → Finset (Fin (d + 1)), ∃ out : RoundOutcome s.slots s.colors,
      P.DenseStateGoodAdvance label j s baseline threshold t potentialCap x y adjusted out := by
  obtain ⟨adjusted, ref, p, good, _, _, _, hMass, hGood⟩ := P.exists_denseState_good_advance_law label j s
    baseline threshold t potentialCap proper symmetric valid hThreshold hPadding hRows hCols hPotential x y hx hy
  have hPos : 0 < (roundLaw ref p).real good := by linarith
  have hNonempty : good.Nonempty := by
    by_contra! h
    rw [h, measureReal_empty] at hPos
    exact (lt_irrefl _ hPos)
  obtain ⟨out, hout⟩ := hNonempty
  exact ⟨adjusted, out, hGood out hout⟩

end MolloyReed.RandomClassColors.InitialClassPartition
