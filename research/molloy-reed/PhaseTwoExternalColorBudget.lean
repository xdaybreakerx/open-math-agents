import PhaseTwoExternalColorLoad
import LocalLemma

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory MolloyReed.DenseColoring
open scoped MolloyReed.DenseColoring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

/-- A Phase 2 outcome meets the internal bounds, preserves the Phase 1 raw
assignments, and uses colors from its starting palette. -/
def PhaseTwoGroupOutcome (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (threshold : ℕ) (j : P.Group) (s : P.DenseState j) : Prop :=
  let initial := P.initialDenseState label gap limit F seed sample j
  s.Valid Finset.univ (P.phaseOneInternalRejects label gap limit F seed sample j)
    (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold ∧
  (∀ w c, initial.paint w = some c → s.paint w = some c) ∧
  (P.dense j → s.slots.card <
    denseRoundStoppingSize initial.colors.card (P.block j).card threshold) ∧
  s.rawPalette ⊆ initial.rawPalette

/-- Choose the same group laws for all external targets and colors. Outside the dense
groups, Phase 2 leaves the Phase 1 state unchanged. -/
theorem exists_phaseTwo_placement_laws (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 10000 ≤ d)
    (hSeed : ∀ j, P.dense j → (seed j).card = d / 5000)
    (hCap : ∀ j, P.dense j → ∀ v ∈ P.block j,
      ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
        3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ)) :
    let initial := P.initialDenseState label gap limit F seed sample
    ∃ μ : ∀ j, Measure (P.DenseState j), (∀ j, IsProbabilityMeasure (μ j)) ∧
      (∀ j, ∀ᵐ s ∂μ j, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j s) ∧
      ∀ j (w : (initial j).slots) (c : Fin (d + 1)),
        (μ j).real {s | s.paint w.val = some c} ≤ (20000 : ℝ) / d := by
  classical
  let initial := P.initialDenseState label gap limit F seed sample
  have hLaw (j : P.Group) :
      ∃ μ : Measure (P.DenseState j), IsProbabilityMeasure μ ∧
        (∀ᵐ s ∂μ, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j s) ∧
        ∀ (w : (initial j).slots) (c : Fin (d + 1)),
          μ.real {s | s.paint w.val = some c} ≤ (20000 : ℝ) / d := by
    by_cases hDense : P.dense j
    · obtain ⟨μ, hProb, hSupport, hMarginal⟩ :=
        P.exists_denseState_from_initial_placement_distribution label gap limit F seed sample j
          threshold proper symmetric hThreshold hd (hSeed j hDense) (hCap j hDense)
      refine ⟨μ, hProb, hSupport.mono ?_, hMarginal⟩
      intro s ⟨hValid, hExtends, hCutoff, hPalette⟩
      exact ⟨hValid, hExtends, fun _ => hValid.card_eq ▸ hCutoff, hPalette⟩
    · have hValid := P.initialDenseState_valid label gap limit F seed sample j threshold (by omega)
      have hOutcome : P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j (initial j) :=
        ⟨hValid, fun _ _ h => h, fun h => (hDense h).elim, Set.Subset.rfl⟩
      refine ⟨Measure.dirac (initial j), inferInstance, ?_, ?_⟩
      · simpa using hOutcome
      · intro w c
        have hNone : (initial j).paint w.val = none := (hValid.uncolored w.val).mpr w.property
        have hNot : initial j ∉ {s : P.DenseState j | s.paint w.val = some c} := by simp [hNone]
        rw [Measure.real, Measure.dirac_apply, Set.indicator_of_notMem hNot, ENNReal.toReal_zero]
        positivity
  choose μ hProb hSupport hMarginal using hLaw
  exact ⟨μ, hProb, hSupport, hMarginal⟩

/-- Target vertices with a neighbor of the given color among the chosen sources. -/
noncomputable def externalColorNeighbors (G : SimpleGraph V) (target sources : Finset V)
    (paint : V → Option (Fin (d + 1))) (c : Fin (d + 1)) : Finset V :=
  open Classical in
  target.filter fun v => ∃ w ∈ sources, G.Adj v w ∧ paint w = some c

/-- Any reached target vertex is already covered in Phase 1 or is reached by a
newly painted raw class. External conflict cleanup can only remove the latter coverage. -/
theorem card_phaseTwoTruePaint_externalColorNeighbors_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (target sources : Finset V) (c : Fin (d + 1)) (state : ∀ j, P.DenseState j) :
    let initial := P.initialDenseState label gap limit F seed sample
    let before := P.initialPrunedVertexPaint label gap limit F seed sample
    let oldTrue := P.initialTruePaint label gap limit F seed sample
    let paint := phaseTwoTruePaint G (fun v => (P.classOf v).1) label oldTrue before
      (P.assembledDensePaint state)
    (externalColorNeighbors G target sources paint c).card ≤
      (externalColorNeighbors G target sources oldTrue c).card +
        (P.newExternalColorNeighbors target sources (fun j => (initial j).slots) c state).card := by
  classical
  let initial := P.initialDenseState label gap limit F seed sample
  let before := P.initialPrunedVertexPaint label gap limit F seed sample
  let oldTrue := P.initialTruePaint label gap limit F seed sample
  let paint := phaseTwoTruePaint G (fun v => (P.classOf v).1) label oldTrue before
    (P.assembledDensePaint state)
  let oldNeighbors := externalColorNeighbors G target sources oldTrue c
  let newNeighbors := P.newExternalColorNeighbors target sources (fun j => (initial j).slots) c state
  have hSubset : externalColorNeighbors G target sources paint c ⊆ oldNeighbors ∪ newNeighbors := by
    intro v hv
    simp only [externalColorNeighbors, Finset.mem_filter] at hv
    obtain ⟨hTarget, w, hSource, hAdj, hColor⟩ := hv
    change phaseTwoTruePaint G (fun v => (P.classOf v).1) label oldTrue before
      (P.assembledDensePaint state) w = some c at hColor
    apply Finset.mem_union.mpr
    by_cases hOld : before w = none
    · right
      rw [phaseTwoTruePaint, if_pos hOld, Option.filter_eq_some_iff] at hColor
      have hValid := P.initialDenseState_valid label gap limit F seed sample (P.classOf w).1 1 (by omega)
      have hSlot := (hValid.uncolored (P.classOf w).2).mp hOld
      exact Finset.mem_filter.mpr ⟨hTarget, w, hSource, hAdj, hSlot, hColor.1⟩
    · left
      rw [phaseTwoTruePaint, if_neg hOld] at hColor
      change v ∈ externalColorNeighbors G target sources oldTrue c
      simp only [externalColorNeighbors, Finset.mem_filter]
      exact ⟨hTarget, w, hSource, hAdj, hColor⟩
  exact (Finset.card_le_card hSubset).trans (Finset.card_union_le oldNeighbors newNeighbors)

/-- For a fixed Phase 1 sample, the product of the Phase 2 group laws controls the
increase in external coverage for every target, source set, and color. -/
theorem exists_phaseTwo_externalColorTail (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 10000 ≤ d)
    (hSeed : ∀ j, P.dense j → (seed j).card = d / 5000)
    (hCap : ∀ j, P.dense j → ∀ v ∈ P.block j,
      ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
        3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ)) :
    let before := P.initialPrunedVertexPaint label gap limit F seed sample
    let oldTrue := P.initialTruePaint label gap limit F seed sample
    ∃ μ : ∀ j, Measure (P.DenseState j), (∀ j, IsProbabilityMeasure (μ j)) ∧
      (∀ᵐ state ∂Measure.pi μ,
        ∀ j, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j (state j)) ∧
      ∀ (target sources : Finset V), Disjoint target sources → ∀ (b : ℕ), 0 < b →
        (∀ v ∈ sources, insideDegree G target v ≤ b) → ∀ (c : Fin (d + 1)) (t : ℝ),
        (Measure.pi μ).real {state |
          let paint := phaseTwoTruePaint G (fun v => (P.classOf v).1) label oldTrue before
            (P.assembledDensePaint state)
          ((externalColorNeighbors G target sources oldTrue c).card : ℝ) + t ≤
            (externalColorNeighbors G target sources paint c).card} ≤
          Real.exp (((Real.exp 1 - 1) * (((20000 : ℝ) / d) * (cutSize G target : ℝ)) - t) /
            (2 * (b : ℝ))) := by
  classical
  let initial := P.initialDenseState label gap limit F seed sample
  let slots := fun j => (initial j).slots
  let before := P.initialPrunedVertexPaint label gap limit F seed sample
  let oldTrue := P.initialTruePaint label gap limit F seed sample
  obtain ⟨μ, hProb, hSupport, hMarginal⟩ := P.exists_phaseTwo_placement_laws
    label gap limit F seed sample threshold proper symmetric hThreshold hd hSeed hCap
  let : ∀ j, IsProbabilityMeasure (μ j) := hProb
  refine ⟨μ, hProb, Filter.eventually_all.mpr (fun j =>
    Measure.tendsto_eval_ae_ae.eventually (hSupport j)), ?_⟩
  intro target sources hApart b hb hLight c t
  have hInj (j : P.Group) : ∀ᵐ s ∂μ j, ∀ w w' a,
      s.paint w = some a → s.paint w' = some a → w = w' :=
    (hSupport j).mono fun s hs _ _ _ h h' => hs.1.injective h h'
  have hTail := P.measureReal_newExternalColorNeighbors_ge_le target sources hApart b hb
    hLight slots c ((20000 : ℝ) / d) t (by positivity) μ hInj
    (fun j w hw => hMarginal j ⟨w, hw⟩ c)
  refine (measureReal_mono ?_ (measure_ne_top (Measure.pi μ) _)).trans hTail
  intro state h
  let paint := phaseTwoTruePaint G (fun v => (P.classOf v).1) label oldTrue before
    (P.assembledDensePaint state)
  let oldCount := (externalColorNeighbors G target sources oldTrue c).card
  let finalCount := (externalColorNeighbors G target sources paint c).card
  let newCount := (P.newExternalColorNeighbors target sources slots c state).card
  change (oldCount : ℝ) + t ≤ (finalCount : ℝ) at h
  change t ≤ (newCount : ℝ)
  have hCount : finalCount ≤ oldCount + newCount :=
    P.card_phaseTwoTruePaint_externalColorNeighbors_le label gap limit F seed sample target sources c state
  have hCountReal : (finalCount : ℝ) ≤ (oldCount : ℝ) + (newCount : ℝ) := by exact_mod_cast hCount
  linarith only [h, hCountReal]

/-- Select a single Phase 2 outcome for a family of external color tests
whose bounds fit the local lemma. All group outcomes retain the internal guarantees. -/
theorem exists_phaseTwo_simultaneous_externalColorBounds (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 10000 ≤ d)
    (hSeed : ∀ j, P.dense j → (seed j).card = d / 5000)
    (hCap : ∀ j, P.dense j → ∀ v ∈ P.block j,
      ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
        3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ))
    {ι : Type*} [Fintype ι] (target sources : ι → Finset V)
    (b : ι → ℕ) (color : ι → Fin (d + 1)) (increase : ι → ℝ)
    (hApart : ∀ i, Disjoint (target i) (sources i)) (hb : ∀ i, 0 < b i)
    (hLight : ∀ i v, v ∈ sources i → insideDegree G (target i) v ≤ b i)
    (neighbors : ι → Finset ι) (D : ℕ) (hDegree : ∀ i, (neighbors i).card ≤ D)
    (hSep : ∀ i j, i ≠ j → j ∉ neighbors i →
      Disjoint (P.externalColorGroups (target i) (sources i))
        (P.externalColorGroups (target j) (sources j)))
    (hTail : ∀ i,
      Real.exp (((Real.exp 1 - 1) * (((20000 : ℝ) / d) * (cutSize G (target i) : ℝ)) -
        increase i) / (2 * (b i : ℝ))) ≤ 1 / (4 * ((D : ℝ) + 1))) :
    ∃ state : ∀ j, P.DenseState j,
      (∀ j, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j (state j)) ∧
      ∀ i,
        let before := P.initialPrunedVertexPaint label gap limit F seed sample
        let oldTrue := P.initialTruePaint label gap limit F seed sample
        let paint := phaseTwoTruePaint G (fun v => (P.classOf v).1) label oldTrue before
          (P.assembledDensePaint state)
        ((externalColorNeighbors G (target i) (sources i) paint (color i)).card : ℝ) <
          ((externalColorNeighbors G (target i) (sources i) oldTrue (color i)).card : ℝ) + increase i := by
  classical
  let initial := P.initialDenseState label gap limit F seed sample
  let slots := fun j => (initial j).slots
  let count (i : ι) (state : ∀ j, P.DenseState j) :=
    (P.newExternalColorNeighbors (target i) (sources i) slots (color i) state).card
  let A (i : ι) : Set (∀ j, P.DenseState j) := {state | increase i ≤ (count i state : ℝ)}
  let groups i := P.externalColorGroups (target i) (sources i)
  let valid (state : ∀ j, P.DenseState j) :=
    ∀ j, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j (state j)
  obtain ⟨μ, hProb, hSupport, hMarginal⟩ := P.exists_phaseTwo_placement_laws
    label gap limit F seed sample threshold proper symmetric hThreshold hd hSeed hCap
  let : ∀ j, IsProbabilityMeasure (μ j) := hProb
  have hValid : ∀ᵐ state ∂Measure.pi μ, valid state :=
    Filter.eventually_all.mpr (fun j => Measure.tendsto_eval_ae_ae.eventually (hSupport j))
  have hInj (j : P.Group) : ∀ᵐ s ∂μ j, ∀ w w' a,
      s.paint w = some a → s.paint w' = some a → w = w' :=
    (hSupport j).mono fun s hs _ _ _ h h' => hs.1.injective h h'
  have hLocal (i : ι) : DependsOn (fun state => state ∈ A i) (groups i : Set P.Group) := by
    intro s t agree
    have hEq := P.newExternalColorNeighbors_dependsOn (target i) (sources i) slots (color i) agree
    exact congrArg (fun reached : Finset V => increase i ≤ (reached.card : ℝ)) hEq
  have hSmall (i : ι) : (Measure.pi μ).real (A i) ≤ 1 / (4 * ((D : ℝ) + 1)) :=
    (P.measureReal_newExternalColorNeighbors_ge_le (target i) (sources i) (hApart i) (b i) (hb i)
      (hLight i) slots (color i) ((20000 : ℝ) / d) (increase i) (by positivity) μ hInj
      (fun j w hw => hMarginal j ⟨w, hw⟩ (color i))).trans (hTail i)
  obtain ⟨state, hsValid, hAvoid⟩ :=
    MolloyReed.exists_avoid_pi_of_local_lemma μ A groups neighbors hLocal hSep D hDegree hSmall valid hValid
  refine ⟨state, hsValid, fun i => ?_⟩
  let before := P.initialPrunedVertexPaint label gap limit F seed sample
  let oldTrue := P.initialTruePaint label gap limit F seed sample
  let paint := phaseTwoTruePaint G (fun v => (P.classOf v).1) label oldTrue before
    (P.assembledDensePaint state)
  let oldCount := (externalColorNeighbors G (target i) (sources i) oldTrue (color i)).card
  let finalCount := (externalColorNeighbors G (target i) (sources i) paint (color i)).card
  change (finalCount : ℝ) < (oldCount : ℝ) + increase i
  have hCount : finalCount ≤ oldCount + count i state :=
    P.card_phaseTwoTruePaint_externalColorNeighbors_le label gap limit F seed sample
      (target i) (sources i) (color i) state
  have hReal : (finalCount : ℝ) ≤ (oldCount : ℝ) + (count i state : ℝ) := by exact_mod_cast hCount
  exact hReal.trans_lt (add_lt_add_right (lt_of_not_ge (hAvoid i)) _)

/-- The cut and dependency contributions to the Phase 2 coverage allowance. -/
noncomputable def phaseTwoBlockExternalAllowance (G : SimpleGraph V) [DecidableRel G.Adj]
    (d b : ℕ) (target : Finset V) : ℝ :=
  (Real.exp 1 - 1) * (((20000 : ℝ) / d) * (cutSize G target : ℝ)) +
    2 * (b : ℝ) * Real.log (4 * ((((d + 1) ^ 9 : ℕ) : ℝ) + 1))

/-- For all block targets and colors, bound the increase in external coverage
by the cut contribution and a logarithmic allowance for the dependency degree. -/
theorem exists_phaseTwo_block_externalColorBounds (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 10000 ≤ d) (hDegree : ∀ v, G.degree v ≤ d)
    (hSeed : ∀ j, P.dense j → (seed j).card = d / 5000)
    (hCap : ∀ j, P.dense j → ∀ v ∈ P.block j,
      ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
        3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ))
    (b : V → ℕ) (hb : ∀ v, 0 < b v) :
    let target (v : V) := P.block (P.classOf v).1
    let sources (v : V) := (Finset.univ \ target v).filter (fun w => insideDegree G (target v) w ≤ b v)
    let increase (v : V) := phaseTwoBlockExternalAllowance G d (b v) (target v)
    ∃ state : ∀ j, P.DenseState j,
      (∀ j, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j (state j)) ∧
      ∀ v c,
        let before := P.initialPrunedVertexPaint label gap limit F seed sample
        let oldTrue := P.initialTruePaint label gap limit F seed sample
        let paint := phaseTwoTruePaint G (fun v => (P.classOf v).1) label oldTrue before
          (P.assembledDensePaint state)
        ((externalColorNeighbors G (target v) (sources v) paint c).card : ℝ) <
          ((externalColorNeighbors G (target v) (sources v) oldTrue c).card : ℝ) + increase v := by
  classical
  let target (v : V) := P.block (P.classOf v).1
  let sources (v : V) := (Finset.univ \ target v).filter (fun w => insideDegree G (target v) w ≤ b v)
  let D := (d + 1) ^ 9
  let scale := 4 * ((D : ℝ) + 1)
  let cutContribution (v : V) :=
    (Real.exp 1 - 1) * (((20000 : ℝ) / d) * (cutSize G (target v) : ℝ))
  let increase (v : V) := cutContribution v + 2 * (b v : ℝ) * Real.log scale
  let ι := V × Fin (d + 1)
  let neighbors (i : ι) :=
    (MolloyReed.Sparsification.closedBall G 8 i.1) ×ˢ (Finset.univ : Finset (Fin (d + 1)))
  have hNeighbors (i : ι) : (neighbors i).card ≤ (d + 1) ^ 9 := by
    simp only [neighbors, Finset.card_product, Finset.card_univ, Fintype.card_fin, pow_succ _ 8]
    exact Nat.mul_le_mul_right (d + 1)
      (MolloyReed.Sparsification.closedBall_card_le G d hDegree 8 i.1)
  have hSep (i j : ι) (_ : i ≠ j) (hFar : j ∉ neighbors i) :
      Disjoint (P.externalColorGroups (target i.1) (sources i.1))
        (P.externalColorGroups (target j.1) (sources j.1)) := by
    apply P.externalColorGroups_disjoint_of_edist_gt hd _ (sources i.1) (sources j.1)
    apply lt_of_not_ge
    intro hClose
    exact hFar (Finset.mem_product.mpr
      ⟨(MolloyReed.Sparsification.mem_closedBall G).mpr hClose, Finset.mem_univ _⟩)
  have hApart (v : V) : Disjoint (target v) (sources v) :=
    Finset.disjoint_left.mpr fun w hTarget hSource =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hSource).1).2 hTarget
  have hTail (v : V) :
      Real.exp ((cutContribution v - increase v) / (2 * (b v : ℝ))) ≤ 1 / scale := by
    have hPos : 0 < (b v : ℝ) := Nat.cast_pos.mpr (hb v)
    have hScale : 0 < scale := by dsimp [scale]; positivity
    have hArg : (cutContribution v - increase v) / (2 * (b v : ℝ)) = -Real.log scale := by
      dsimp only [increase]
      field_simp [hPos.ne']
      ring
    rw [hArg, Real.exp_neg, Real.exp_log hScale, one_div]
  obtain ⟨state, hValid, hBound⟩ := P.exists_phaseTwo_simultaneous_externalColorBounds
    label gap limit F seed sample threshold proper symmetric hThreshold hd hSeed hCap
    (fun i : ι => target i.1) (fun i => sources i.1) (fun i => b i.1) Prod.snd (fun i => increase i.1)
    (fun i => hApart i.1) (fun i => hb i.1) (fun _ _ hw => (Finset.mem_filter.mp hw).2)
    neighbors D hNeighbors hSep (fun i => hTail i.1)
  exact ⟨state, hValid, fun v c => hBound (v, c)⟩

end MolloyReed.RandomClassColors.InitialClassPartition
