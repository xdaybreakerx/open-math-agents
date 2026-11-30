import InitialClassSelectionConcentration
import InitialPhaseRepeatedColors

/-! Combine random class omission with independent palette assignments
and the subsequent initial reject removal. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory

/-- A uniform bound on the failure probability after conditioning,
plus the probability of excluded first samples, bounds joint failure. -/
theorem measureReal_prod_le_of_conditional {D E : Type*} [Finite D] [Finite E]
    [MeasurableSpace D] [MeasurableSpace E] [MeasurableSingletonClass D] [MeasurableSingletonClass E]
    (μ : Measure D) (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (bad : Set D) (failure : Set (D × E)) (β : ℝ) (hβ : 0 ≤ β)
    (conditional : ∀ x ∉ bad, ν.real (Prod.mk x ⁻¹' failure) ≤ β) :
    (μ.prod ν).real failure ≤ μ.real bad + β := by
  classical
  let failAt (x : D) := ν.real (Prod.mk x ⁻¹' failure)
  let badIndicator := bad.indicator (1 : D → ℝ)
  let failureIndicator := failure.indicator (1 : D × E → ℝ)
  have hIntegral (x : D) : (∫ y, failureIndicator (x, y) ∂ν) = failAt x := by
    let fiber := Prod.mk x ⁻¹' failure
    have hIndicator : (fun y => failureIndicator (x, y)) = fiber.indicator (1 : E → ℝ) := by
      funext y
      simp only [failureIndicator, fiber, Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
    rw [hIndicator]
    exact integral_indicator_one (Set.to_countable fiber).measurableSet
  have hFailure : (μ.prod ν).real failure = ∫ x, failAt x ∂μ := by
    rw [← integral_indicator_one (Set.to_countable failure).measurableSet]
    change (∫ p, failureIndicator p ∂μ.prod ν) = _
    rw [integral_prod failureIndicator Integrable.of_finite]
    simp only [hIntegral]
  rw [hFailure]
  calc
    _ ≤ ∫ x, badIndicator x + β ∂μ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro x
      by_cases hx : x ∈ bad
      · have hCap : failAt x ≤ 1 := by
          change ν.real (Prod.mk x ⁻¹' failure) ≤ 1
          exact (measureReal_mono (Set.subset_univ _) (measure_ne_top ν _)).trans_eq (by simp)
        simpa only [badIndicator, Set.indicator_of_mem hx, Pi.one_apply] using hCap.trans (by linarith)
      · simpa only [badIndicator, Set.indicator_of_notMem hx, zero_add] using conditional x hx
    _ = μ.real bad + β := by
      rw [integral_add Integrable.of_finite (integrable_const β)]
      change (∫ x, bad.indicator (1 : D → ℝ) x ∂μ) + (∫ _ : D, β ∂μ) = _
      rw [integral_indicator_one (Set.to_countable bad).measurableSet]
      simp

variable {J V P : Type*} {A C : J → Type*} [Fintype J] [DecidableEq J]
variable [Fintype V] [DecidableEq V] [DecidableEq P] [Inhabited P]
variable [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
variable [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)] [∀ j, Nonempty (C j)]
variable [∀ j, Fintype (A j ↪ A j)] [∀ j, Nonempty (A j ↪ A j)]
variable [∀ j, MeasurableSpace (A j ↪ A j)] [∀ j, MeasurableSingletonClass (A j ↪ A j)]
variable [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
variable [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]

set_option maxHeartbeats 1000000 in
/-- Under independent class omission and palette assignment, the event
of too few surviving true repeated colors is bounded by the omission,
clean-color, and erasure tails. The pair count is measured before any
randomness is drawn. -/
theorem measureReal_few_trueRepeated_after_initial_selection_and_pruning_le
    (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ w v, v ∈ vertices w → classOf v = w) (cover : ∀ v, v ∈ vertices (classOf v))
    (classSize : ∀ w, (vertices w).card ≤ 2) (independent : ∀ w, ¬ ClassAdjacent G vertices w w)
    (label : V → V → P)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (color : ∀ j, C j ↪ P) (N : Finset V) (U : Finset P) (pairs : Finset (Sigma A × Sigma A))
    (seed : ∀ j, Finset (A j)) (common : (Sigma A × Sigma A) → Finset P)
    (d F n t : ℕ) (hd : 0 < d) (hF : 0 < F) (degree : ∀ v, G.degree v ≤ d) (neighborCount : N.card ≤ d)
    (omissionLimit : ∀ j, (seed j).card ≤ d / 5000)
    (dense : ∀ j, (seed j).Nonempty → d ≤ 2 * Fintype.card (A j))
    (palette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (C j) : ℝ))
    (enough : ∀ j, Fintype.card (A j) ≤ Fintype.card (C j))
    (hasPair : pairs.Nonempty) (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (strong : ∀ p ∈ pairs, ¬ ClassAdjacent G vertices p.1 p.2)
    (inNeighbors : ∀ p ∈ pairs, p.1 ∈ N.image classOf ∧ p.2 ∈ N.image classOf)
    (inPalette : ∀ p ∈ pairs, common p ⊆ U) (paletteCount : U.card ≤ 2 * d) (fraction : U.card ≤ F * n)
    (available : ∀ p ∈ pairs, ∀ a ∈ common p,
      (∃ ci : C p.1.1, color p.1.1 ci = a) ∧ ∃ cj : C p.2.1, color p.2.1 cj = a)
    (lower upper : ℕ) (hLower : ∀ p ∈ pairs, lower ≤ (common p).card)
    (hUpper : ∀ j, Fintype.card (C j) ≤ upper)
    (slack : ℝ) (hSlack : 0 < slack) (half : slack ≤ 1 / 2)
    (keptSize : ∀ j, ((Fintype.card (A j) - (seed j).card : ℕ) : ℝ) ≤
      (1 - slack) * (Fintype.card (C j) : ℝ))
    (targetBound : 4 * (t : ℝ) ≤
      (pairs.card : ℝ) * ((lower : ℝ) * (Real.exp (20 * Real.log slack) / (upper : ℝ) ^ 2)) / 2) :
    let limit := 2 * (101 + F) * (20000 * F ^ 2)
    ((uniformGroups A A).prod (uniformGroups A C)).real {sample | (InitialRejects.repeatedColorsIn
      (fun v => truePaintAfterInitialPruning G vertices classOf label
        (classesAfterOmission seed sample.1) color limit sample.2 (classOf v)) N U).card < t - n} ≤
      Real.exp (-((pairs.card : ℝ) ^ 2) / (512 * (d : ℝ) ^ 3)) +
        (Real.exp (-((t : ℝ) ^ 2) / (131144 * (d : ℝ))) + 2 * (3 / 4 : ℝ) ^ n) := by
  let limit := 2 * (101 + F) * (20000 * F ^ 2)
  let fail (perm : ∀ j, A j ↪ A j) (f : ∀ j, A j ↪ C j) :=
    (InitialRejects.repeatedColorsIn (fun v => truePaintAfterInitialPruning G vertices classOf label
      (classesAfterOmission seed perm) color limit f (classOf v)) N U).card < t - n
  let bad := {perm | 2 * (pairsAfterOmission seed pairs perm).card < pairs.card}
  let β := Real.exp (-((t : ℝ) ^ 2) / (131144 * (d : ℝ))) + 2 * (3 / 4 : ℝ) ^ n
  let factor := (lower : ℝ) * (Real.exp (20 * Real.log slack) / (upper : ℝ) ^ 2)
  change ((uniformGroups A A).prod (uniformGroups A C)).real {sample | fail sample.1 sample.2} ≤ _
  refine (measureReal_prod_le_of_conditional (uniformGroups A A) (uniformGroups A C) bad _ β
    (by dsimp only [β]; positivity) ?_).trans ?_
  · intro perm hGood
    change (uniformGroups A C).real {f | fail perm f} ≤ β
    let kept := classesAfterOmission seed perm
    let retained := pairsAfterOmission seed pairs perm
    have hHalf : pairs.card ≤ 2 * retained.card := Nat.le_of_not_gt hGood
    have hNonempty : retained.Nonempty := Finset.card_pos.mp (by
      have hPos := Finset.card_pos.mpr hasPair
      omega)
    have hMem (p : Sigma A × Sigma A) (hp : p ∈ retained) :
        p ∈ pairs ∧ p.1.2 ∈ kept p.1.1 ∧ p.2.2 ∈ kept p.2.1 := Finset.mem_filter.mp hp
    have hSlackKept (j : J) : ((kept j).card : ℝ) ≤ (1 - slack) * (Fintype.card (C j) : ℝ) := by
      rw [show kept j = classesAfterOmission seed perm j from rfl, card_classesAfterOmission]
      exact keptSize j
    have hTarget : 2 * (t : ℝ) ≤ (retained.card : ℝ) * factor / 2 := by
      have hHalfReal : (pairs.card : ℝ) ≤ 2 * (retained.card : ℝ) := by exact_mod_cast hHalf
      have hFactor : 0 ≤ factor := by dsimp only [factor]; positivity
      change 4 * (t : ℝ) ≤ (pairs.card : ℝ) * factor / 2 at targetBound
      linarith [mul_le_mul_of_nonneg_right hHalfReal hFactor]
    exact measureReal_few_trueRepeated_after_initial_pruning_le G vertices classOf belongs cover classSize independent
      label proper symmetric color N U retained kept common d F n t hd hF degree neighborCount palette enough hNonempty
      (fun p hp => different p (hMem p hp).1) (fun p hp => strong p (hMem p hp).1)
      (fun p hp => inNeighbors p (hMem p hp).1) (fun p hp => (hMem p hp).2)
      (fun p hp => inPalette p (hMem p hp).1) paletteCount fraction
      (fun p hp => available p (hMem p hp).1) lower upper (fun p hp => hLower p (hMem p hp).1) hUpper
      slack hSlack half hSlackKept hTarget
  · exact add_le_add (measureReal_pairsAfterOmission_fewer_than_half_le seed pairs (N.image classOf)
      d hd hasPair inNeighbors (Finset.card_image_le.trans neighborCount) omissionLimit dense) (le_refl β)

end MolloyReed.RandomClassColors
