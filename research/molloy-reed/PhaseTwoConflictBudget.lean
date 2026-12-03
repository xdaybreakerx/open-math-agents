import PhaseTwoExternalConflicts

/-! Amortize external conflict counts along a sequence of dense rounds
using the faster decay of active pairs than of the available pool. -/

namespace MolloyReed.DenseColoring

open MeasureTheory

section ExpectedCost

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Ignoring draws in which the new pool is too small, the expected
conflict-pair density contracts by a factor of at least 35/8. -/
theorem integral_conflictDensity_on_good_round_le (good : Set Ω) (pool pairs : ℕ)
    (newPool newPairs : Ω → ℕ) (hPool : 0 < pool)
    (hLower : ∀ out ∈ good, (pool : ℝ) / 16 ≤ (newPool out : ℝ))
    (hPairs : (∫ out, (newPairs out : ℝ) ∂μ) ≤ (pairs : ℝ) / 70) :
    (∫ out, good.indicator (fun o => (newPairs o : ℝ) / newPool o) out ∂μ) ≤
      (8 / 35 : ℝ) * ((pairs : ℝ) / pool) := by
  let density (out : Ω) : ℝ := (newPairs out : ℝ) / newPool out
  have hPoolR : (0 : ℝ) < pool := by exact_mod_cast hPool
  have hPoint (out : Ω) : good.indicator density out ≤
      (16 / (pool : ℝ)) * (newPairs out : ℝ) := by
    by_cases h : out ∈ good
    · rw [Set.indicator_of_mem h]
      calc
        density out ≤ (newPairs out : ℝ) / ((pool : ℝ) / 16) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hLower out h)
        _ = _ := by field_simp [hPoolR.ne']
    · rw [Set.indicator_of_notMem h]
      positivity
  calc
    _ ≤ ∫ out, (16 / (pool : ℝ)) * (newPairs out : ℝ) ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite hPoint
    _ = (16 / (pool : ℝ)) * (∫ out, (newPairs out : ℝ) ∂μ) := integral_const_mul _ _
    _ ≤ (16 / (pool : ℝ)) * ((pairs : ℝ) / 70) :=
      mul_le_mul_of_nonneg_left hPairs (by positivity)
    _ = _ := by ring

/-- Some successful draw pays for the weighted temporary vertices and
remaining density across all the external conflict tests. -/
theorem exists_good_round_weightedConflictCost_le {ι : Type*} (tests : Finset ι) (weight : ι → ℝ)
    (hWeight : ∀ i ∈ tests, 0 ≤ weight i) (good : Set Ω) (pool : ℕ) (pairs : ι → ℕ)
    (newPool : Ω → ℕ) (newPairs : ι → Ω → ℕ) (hits : ι → Ω → ℝ) (hPool : 0 < pool)
    (hGood : (3 / 4 : ℝ) ≤ μ.real good)
    (hLower : ∀ out ∈ good, (pool : ℝ) / 16 ≤ (newPool out : ℝ))
    (hHits_nonneg : ∀ i ∈ tests, ∀ out, 0 ≤ hits i out)
    (hHits : ∀ i ∈ tests, (∫ out, hits i out ∂μ) ≤ (199 / 200 : ℝ) * ((pairs i : ℝ) / pool))
    (hPairs : ∀ i ∈ tests, (∫ out, (newPairs i out : ℝ) ∂μ) ≤ (pairs i : ℝ) / 70) :
    ∃ out ∈ good, (∑ i ∈ tests, weight i * (hits i out + 2 * ((newPairs i out : ℝ) / newPool out))) ≤
      2 * ∑ i ∈ tests, weight i * ((pairs i : ℝ) / pool) := by
  let base (i : ι) : ℝ := (pairs i : ℝ) / pool
  let density (i : ι) (out : Ω) : ℝ := (newPairs i out : ℝ) / newPool out
  let cost (out : Ω) : ℝ := ∑ i ∈ tests, weight i * (hits i out + 2 * density i out)
  let bound : ℝ := ∑ i ∈ tests, weight i * base i
  let score (i : ι) (out : Ω) : ℝ := hits i out + 2 * good.indicator (density i) out
  have hGoodPos : 0 < μ.real good := by linarith
  have hNonempty : good.Nonempty := by
    by_contra! h
    rw [h, measureReal_empty] at hGoodPos
    exact (lt_irrefl _ hGoodPos)
  obtain ⟨best, hBest, hMin⟩ := good.exists_min_image cost (Set.toFinite _) hNonempty
  have hPoint (out : Ω) : good.indicator (fun _ => cost best) out ≤
      ∑ i ∈ tests, weight i * score i out := by
    by_cases h : out ∈ good
    · simpa only [score, cost, Set.indicator_of_mem h] using hMin out h
    · simp only [score, Set.indicator_of_notMem h, mul_zero, add_zero]
      exact Finset.sum_nonneg fun i hi => mul_nonneg (hWeight i hi) (hHits_nonneg i hi out)
  have hInt := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hPoint
  rw [integral_indicator_const _ (Set.to_countable good).measurableSet, smul_eq_mul,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at hInt
  have hScore (i : ι) (hi : i ∈ tests) :
      (∫ out, weight i * score i out ∂μ) ≤ (3 / 2 : ℝ) * (weight i * base i) := by
    have hDensity := integral_conflictDensity_on_good_round_le μ good pool (pairs i) newPool
      (newPairs i) hPool hLower (hPairs i hi)
    have hHit := hHits i hi
    have hBase : 0 ≤ base i := by dsimp [base]; positivity
    change (∫ out, good.indicator (density i) out ∂μ) ≤ (8 / 35 : ℝ) * base i at hDensity
    change (∫ out, hits i out ∂μ) ≤ (199 / 200 : ℝ) * base i at hHit
    rw [integral_const_mul, show (∫ out, score i out ∂μ) =
      (∫ out, hits i out ∂μ) + 2 * ∫ out, good.indicator (density i) out ∂μ by
        unfold score
        rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]]
    calc
      _ ≤ weight i * ((3 / 2 : ℝ) * base i) :=
        mul_le_mul_of_nonneg_left (by linarith only [hDensity, hHit, hBase]) (hWeight i hi)
      _ = _ := by ring
  have hBound : μ.real good * cost best ≤ (3 / 4 : ℝ) * (2 * bound) := by
    refine (hInt.trans (Finset.sum_le_sum hScore)).trans_eq ?_
    rw [← Finset.mul_sum]
    dsimp only [bound]
    ring
  have hBoundNonneg : 0 ≤ bound := by
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hWeight i hi) (by dsimp [base]; positivity)
  exact ⟨best, hBest, le_of_mul_le_mul_left
    (hBound.trans (mul_le_mul_of_nonneg_right hGood (by positivity))) hGoodPos⟩

end ExpectedCost

/-- When each round pays for its hits and remaining density from its
old density, the total conflict count is bounded by the initial density. -/
theorem sum_roundExternalConflictCosts_le (rounds : ℕ) (density hits : ℕ → ℝ)
    (hLast : 0 ≤ density rounds)
    (hRound : ∀ i < rounds, hits i + 2 * density (i + 1) ≤ 2 * density i) :
    (∑ i ∈ Finset.range rounds, hits i) ≤ 2 * density 0 := by
  calc
    _ ≤ ∑ i ∈ Finset.range rounds, 2 * (density i - density (i + 1)) := by
      apply Finset.sum_le_sum
      intro i hi
      linarith only [hRound i (Finset.mem_range.mp hi)]
    _ = 2 * (density 0 - density rounds) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := by linarith

/-- The per-round pair bound and the lower bound on the new pool size
give a contracting recurrence for the number of conflict pairs per color.
Summing the recurrence bounds the total number of new temporary vertices. -/
theorem sum_roundExternalConflicts_le (rounds : ℕ) (pool pairs conflicts : ℕ → ℕ)
    (pairError conflictError : ℕ → ℝ)
    (hPool : ∀ i < rounds, 0 < pool i)
    (hPoolStep : ∀ i < rounds, (pool i : ℝ) / 16 ≤ (pool (i + 1) : ℝ))
    (hPairs : ∀ i < rounds, (pairs (i + 1) : ℝ) ≤ (pairs i : ℝ) / 70 + pairError i)
    (hConflicts : ∀ i < rounds, (conflicts i : ℝ) ≤
      (199 / 200 : ℝ) * ((pairs i : ℝ) / pool i) + conflictError i) :
    (∑ i ∈ Finset.range rounds, (conflicts i : ℝ)) ≤
      (199 / 200 : ℝ) * (35 / 27) *
        ((pairs 0 : ℝ) / pool 0 + ∑ i ∈ Finset.range rounds, 16 * pairError i / pool i) +
        ∑ i ∈ Finset.range rounds, conflictError i := by
  let density (i : ℕ) : ℝ := (pairs i : ℝ) / pool i
  let error (i : ℕ) : ℝ := 16 * pairError i / pool i
  let indices := Finset.range rounds
  have hStep (i : ℕ) (hi : i ∈ indices) :
      density (i + 1) ≤ (8 / 35 : ℝ) * density i + error i := by
    have hlt := Finset.mem_range.mp hi
    have hPos : 0 < (pool i : ℝ) := by exact_mod_cast hPool i hlt
    calc
      density (i + 1) ≤ (pairs (i + 1) : ℝ) / ((pool i : ℝ) / 16) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hPoolStep i hlt)
      _ = 16 * ((pairs (i + 1) : ℝ) / pool i) := by
        field_simp [hPos.ne']
      _ ≤ 16 * (((pairs i : ℝ) / 70 + pairError i) / pool i) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hPairs i hlt) hPos.le) (by norm_num)
      _ = _ := by
        dsimp [density, error]
        rw [add_div]
        ring
  have hLocal (i : ℕ) (hi : i ∈ indices) :
      (27 / 35 : ℝ) * density i ≤ (density i - density (i + 1)) + error i := by
    linarith only [hStep i hi]
  have hSumStep := Finset.sum_le_sum hLocal
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hSumStep
  have hTel : (∑ i ∈ indices, (density i - density (i + 1))) = density 0 - density rounds :=
    Finset.sum_range_sub' density rounds
  rw [hTel] at hSumStep
  have hLast : 0 ≤ density rounds := by dsimp [density]; positivity
  have hDensity : (∑ i ∈ indices, density i) ≤ (35 / 27 : ℝ) * (density 0 + ∑ i ∈ indices, error i) := by
    linarith only [hSumStep, hLast]
  calc
    _ ≤ ∑ i ∈ indices, ((199 / 200 : ℝ) * density i + conflictError i) :=
      Finset.sum_le_sum fun i hi => hConflicts i (Finset.mem_range.mp hi)
    _ = (199 / 200 : ℝ) * (∑ i ∈ indices, density i) + ∑ i ∈ indices, conflictError i := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      simpa only [density, error, mul_assoc] using add_le_add
        (mul_le_mul_of_nonneg_left hDensity (by norm_num : 0 ≤ (199 / 200 : ℝ)))
        (le_refl (∑ i ∈ indices, conflictError i))

end MolloyReed.DenseColoring

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory MolloyReed.DenseColoring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- A dense round controls the weighted costs of the tested degree
cutoffs while satisfying the same internal requirements. -/
theorem exists_good_round_weightedExternalConflictCost_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U) (p : W → U → unitInterval)
    (priorRejects : Finset (P.InternalArc j)) (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (paint : V → Option (Fin (d + 1))) (cutoffs : Finset ℕ) (weight : ℕ → ℝ)
    (hWeight : ∀ a ∈ cutoffs, 0 ≤ weight a) (good : Set (RoundOutcome W U))
    (hSize : 10000 ≤ U.card)
    (hRows : ∀ w : W, 16 * (roundForbiddenColors (U := U) forbidden w).card ≤ U.card)
    (hCols : ∀ c : U, 16 * (roundForbiddenSlots (W := W) forbidden c).card ≤ U.card)
    (hGood : (3 / 4 : ℝ) ≤ (roundLaw reference p).real good) :
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let kept := roundKeptSlots (W := W) (U := U) arcs
      (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden
    let marks (a : ℕ) := P.roundExternalConflictPairs label paint j W U a
    let hits (a : ℕ) := roundListHitCount arcs (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden (marks a) Sigma.fst
    let newPool (out : RoundOutcome W U) := U \ usedColors out.1 (kept out)
    let newMarks (a : ℕ) (out : RoundOutcome W U) :=
      P.roundExternalConflictPairs label paint j (W \ usedSlots (kept out)) (newPool out) a
    (∀ out ∈ good, (U.card : ℝ) / 16 ≤ ((newPool out).card : ℝ)) →
    (∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧ w ∈ kept out} = (199 / 200 : ℝ) / U.card) →
    ∃ out ∈ good, (∑ a ∈ cutoffs, weight a * (hits a out + 2 * (((newMarks a out).card : ℝ) /
      (newPool out).card))) ≤ 2 * ∑ a ∈ cutoffs, weight a * (((marks a).card : ℝ) / U.card) := by
  dsimp only
  intro hLower keptPair
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  let kept := roundKeptSlots (W := W) (U := U) arcs source target arcColor priorRejects threshold forbidden
  let marks (a : ℕ) := P.roundExternalConflictPairs label paint j W U a
  let hits (a : ℕ) :=
    roundListHitCount arcs source target arcColor priorRejects threshold forbidden (marks a) Sigma.fst
  let newPool (out : RoundOutcome W U) := U \ usedColors out.1 (kept out)
  let newMarks (a : ℕ) (out : RoundOutcome W U) :=
    P.roundExternalConflictPairs label paint j (W \ usedSlots (kept out)) (newPool out) a
  refine exists_good_round_weightedConflictCost_le (roundLaw reference p) cutoffs weight hWeight good U.card
    (fun a => (marks a).card) (fun out => (newPool out).card) (fun a out => (newMarks a out).card)
    hits (by omega) hGood hLower (by intro a _ out; unfold hits roundListHitCount; positivity) ?_ ?_
  · intro a _
    calc
      _ ≤ ((marks a).card : ℝ) * ((199 / 200 : ℝ) / U.card) :=
        integral_roundListHitCount_le reference p arcs source target arcColor priorRejects threshold forbidden
          keptPair (marks a) Sigma.fst
      _ = _ := by ring
  · intro a _
    exact P.integral_card_roundExternalConflictPairs_after_round_le label j reference p priorRejects threshold
      forbidden paint a hSize hRows hCols keptPair

/-- The number of active external conflict pairs per unused color. -/
noncomputable def denseStateExternalConflictDensity (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (s : P.DenseState j) (cutoff : ℕ) : ℝ :=
  ((P.roundExternalConflictPairs label paint j s.slots s.colors cutoff).card : ℝ) / s.colors.card

/-- The number of temporary colors assigned in an actual dense-state advance. -/
noncomputable def denseStateRoundExternalConflicts (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (s : P.DenseState j) (cutoff threshold : ℕ) (adjusted : P.Slot j → Finset (Fin (d + 1)))
    (out : RoundOutcome s.slots s.colors) : ℝ :=
  roundListHitCount (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
    (fun e => e.val.2) (fun e => label e.val.2 e.val.1) s.recorded threshold adjusted
    (P.roundExternalConflictPairs label paint j s.slots s.colors cutoff) Sigma.fst out

/-- The internal reject bounds and the external conflict-cost bound
can be met by the same outcome of a dense-state advance. -/
theorem exists_denseState_advance_good_weightedExternal (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group) (s : P.DenseState j)
    (baseline : Finset (P.InternalArc j)) (cutoffs : Finset ℕ) (weight : ℕ → ℝ)
    (hWeight : ∀ a ∈ cutoffs, 0 ≤ weight a) (threshold potentialCap : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (valid : s.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hThreshold : 1601 ≤ threshold) (hSize : 10000 ≤ s.colors.card)
    (hRows : ∀ w : s.slots,
      (roundForbiddenColors (U := s.colors) (P.denseStateForbidden label j s) w).card ≤ s.colors.card / 32)
    (hCols : ∀ c : s.colors,
      (roundForbiddenSlots (W := s.slots) (P.denseStateForbidden label j s) c).card ≤ s.colors.card / 32)
    (hPotential : ∀ v ∈ P.block j, (P.potentialRejectNeighbors label s.slots s.colors v).card ≤ potentialCap)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hBudget : denseRoundFailureBudget s.slots.card (P.block j).card threshold x y ≤ 1 / 4)
    (hMargin : (s.colors.card : ℝ) / 16 ≤ (s.slots.card : ℝ) -
      (199 / 200 : ℝ) * ((s.colors.card - 2 * (s.colors.card / 32) : ℕ) : ℝ) - (x + y)) :
    ∃ (adjusted : P.Slot j → Finset (Fin (d + 1))) (out : RoundOutcome s.slots s.colors),
      let next := s.advance (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
        (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold adjusted out
      P.DenseStateGoodAdvance label j s baseline threshold (s.colors.card / 32) potentialCap x y adjusted out ∧
      (∑ a ∈ cutoffs, weight a * (P.denseStateRoundExternalConflicts label paint j s a threshold adjusted out +
        2 * P.denseStateExternalConflictDensity label paint j next a)) ≤
          2 * ∑ a ∈ cutoffs, weight a * P.denseStateExternalConflictDensity label paint j s a := by
  let n := s.colors.card
  let t := n / 32
  have hPadding : denseRoundPaddingAdmissible n t := Or.inr ⟨hSize, by omega⟩
  obtain ⟨adjusted, ref, p, good, hRow, hCol, hPair, hMass, hGood⟩ :=
    P.exists_denseState_good_advance_law label j s baseline threshold t potentialCap proper symmetric valid
      hThreshold hPadding hRows hCols hPotential x y hx hy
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
  have hChoose := P.exists_good_round_weightedExternalConflictCost_le label j ref p s.recorded threshold adjusted
    paint cutoffs weight hWeight good hSize hRows' hCols' hProb
  dsimp only at hChoose
  obtain ⟨out, hout, hCost⟩ := hChoose (by
    intro out hout
    have hValid := (hGood out hout).1
    have hLower := (hGood out hout).2.2.1
    rw [hValid.card_eq] at hLower
    exact hMargin.trans hLower.le) hPair
  exact ⟨adjusted, out, hGood out hout, hCost⟩

/-- For a fixed external coloring and weighted degree cutoffs, the dense-round
envelope and the external conflict budget advance together. -/
theorem exists_denseState_advance_with_weighted_external_envelope (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group) (s : P.DenseState j)
    (baseline : Finset (P.InternalArc j)) (cutoffs : Finset ℕ) (weight : ℕ → ℝ)
    (hWeight : ∀ a ∈ cutoffs, 0 ≤ weight a) (threshold : ℕ) (κ : ℝ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (valid : s.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hThreshold : 1601 ≤ threshold) (hSize : 10000 ≤ s.colors.card)
    (hκ : 0 ≤ κ) (hScale : 400000 * κ ≤ Real.sqrt s.colors.card)
    (hInvariant : P.DenseStateEnvelope label j s κ)
    (hBudget : denseRoundFailureBudget s.slots.card (P.block j).card threshold
      (κ * Real.sqrt s.colors.card / 2) (κ * Real.sqrt s.colors.card / 2) ≤ 1 / 4) :
    ∃ (adjusted : P.Slot j → Finset (Fin (d + 1))) (out : RoundOutcome s.slots s.colors),
      let next := s.advance (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
        (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold adjusted out
      next.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
        (fun e => label e.val.2 e.val.1) threshold ∧
      (∀ w c, s.paint w = some c → next.paint w = some c) ∧
      ((s.colors.card : ℝ) / 16 ≤ (next.colors.card : ℝ)) ∧
      ((next.colors.card : ℝ) ≤ (s.colors.card : ℝ) / 8) ∧
      P.DenseStateEnvelope label j next κ ∧
      (∑ a ∈ cutoffs, weight a * (P.denseStateRoundExternalConflicts label paint j s a threshold adjusted out +
        2 * P.denseStateExternalConflictDensity label paint j next a)) ≤
          2 * ∑ a ∈ cutoffs, weight a * P.denseStateExternalConflictDensity label paint j s a := by
  let n := s.colors.card
  let f := P.denseStateForbiddenCap label j s
  let p := P.denseStatePotentialCap label j s
  let deviation := κ * Real.sqrt n / 2
  have hDev : 0 ≤ deviation := by dsimp [deviation]; positivity
  have hForbidden : f ≤ n / 32 := denseForbiddenCap_le_padding n f p κ hSize hScale hInvariant
  have hRows (w : s.slots) :
      (roundForbiddenColors (U := s.colors) (P.denseStateForbidden label j s) w).card ≤ n / 32 :=
    (P.roundForbiddenColors_le_denseStateForbiddenCap label j s w).trans hForbidden
  have hCols (c : s.colors) :
      (roundForbiddenSlots (W := s.slots) (P.denseStateForbidden label j s) c).card ≤ n / 32 :=
    (P.roundForbiddenSlots_le_denseStateForbiddenCap label j s c).trans hForbidden
  have hPot (v : V) (hv : v ∈ P.block j) :
      (P.potentialRejectNeighbors label s.slots s.colors v).card ≤ p :=
    Finset.le_sup (f := fun x => (P.potentialRejectNeighbors label s.slots s.colors x).card) hv
  have hMargin : (s.colors.card : ℝ) / 16 ≤ (s.slots.card : ℝ) -
      (199 / 200 : ℝ) * ((s.colors.card - 2 * (s.colors.card / 32) : ℕ) : ℝ) -
      (deviation + deviation) := by
    have hn : 0 < n := by omega
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    have hError : κ * Real.sqrt n ≤ (n : ℝ) / 1000 := by
      have h := mul_le_mul_of_nonneg_right hScale (Real.sqrt_nonneg (n : ℝ))
      nlinarith only [h, Real.sq_sqrt hn0]
    have hLow := mul_le_mul_of_nonneg_right (densePoolSurvival_bounds n hSize).1 hn0
    rw [valid.card_eq]
    change (n : ℝ) / 16 ≤ (n : ℝ) -
      (199 / 200 : ℝ) * ((n - 2 * (n / 32) : ℕ) : ℝ) - (deviation + deviation)
    rw [← densePoolSurvival_mul_card n hn]
    dsimp only [deviation]
    linarith only [hLow, hError, hn0]
  obtain ⟨adjusted, out, hGood, hCost⟩ := P.exists_denseState_advance_good_weightedExternal label paint j s baseline
    cutoffs weight hWeight threshold p proper symmetric valid hThreshold hSize hRows hCols hPot deviation deviation
    hDev hDev hBudget hMargin
  obtain ⟨hValid, hPaint, hLow, hHigh, hNext⟩ := P.denseState_goodAdvance_preserves_envelope label j s
    baseline threshold κ valid hSize hκ hScale hInvariant adjusted out hGood
  exact ⟨adjusted, out, hValid, hPaint, hLow, hHigh, hNext, hCost⟩

end MolloyReed.RandomClassColors.InitialClassPartition
