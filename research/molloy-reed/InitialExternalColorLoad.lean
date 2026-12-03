import PhaseTwoExternalColorBudget

/-! External color coverage in the independent raw assignments of Phase 1. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory

/-- A fixed slot of a uniform injection is uniform on the palette. -/
theorem measureReal_uniformInjection_apply {A C : Type*} [Fintype C]
    [Fintype (A ↪ C)] [Nonempty (A ↪ C)]
    [MeasurableSpace (A ↪ C)] [MeasurableSingletonClass (A ↪ C)] (w : A) (c : C) :
    (uniformInjection A C).real {f | f w = c} = 1 / (Fintype.card C : ℝ) := by
  classical
  let sites : Unit ↪ A := ⟨fun _ => w, fun _ _ _ => Subsingleton.elim _ _⟩
  let color : Unit ↪ C := ⟨fun _ => c, fun _ _ _ => Subsingleton.elim _ _⟩
  have hEvent : {f : A ↪ C | ∀ u, f (sites u) = color u} = {f | f w = c} := by
    ext f
    exact ⟨fun h => h (), fun h _ => h⟩
  simpa only [hEvent, Fintype.card_unit, Nat.descFactorial_one] using
    measureReal_prescribed_injection sites color

namespace InitialClassPartition

open MolloyReed.DenseColoring
open scoped MolloyReed.RandomClassColors.InitialClassPartition MolloyReed.DenseColoring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

/-- The raw Phase 1 color of a slot has probability at most the reciprocal
of its palette size, including colors excluded by that palette. -/
theorem measureReal_groupSampleLaw_color_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ)
    (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j))
    (j : P.Group) (w : P.Slot j) (c : Fin (d + 1)) :
    (P.groupSampleLaw label gap limit fit j).real {s | P.paletteEmbedding label gap limit j (s.2 w) = c} ≤
      1 / (Fintype.card (P.Palette label gap limit j) : ℝ) := by
  classical
  let color := P.paletteEmbedding label gap limit j
  let : Nonempty (P.Slot j ↪ P.Slot j) := ⟨Function.Embedding.refl _⟩
  let : Nonempty (P.Slot j ↪ P.Palette label gap limit j) :=
    Function.Embedding.nonempty_of_card_le (fit j)
  let μ := uniformInjection (P.Slot j) (P.Slot j)
  let ν := uniformInjection (P.Slot j) (P.Palette label gap limit j)
  change (μ.prod ν).real {s | color (s.2 w) = c} ≤ _
  by_cases hc : c ∈ Set.range color
  · obtain ⟨a, rfl⟩ := hc
    let event : Set (P.Slot j ↪ P.Palette label gap limit j) := {f | f w = a}
    have hEvent :
        {s : P.GroupSample label gap limit j | color (s.2 w) = color a} = Set.univ ×ˢ event := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, event, color.injective.eq_iff]
    rw [hEvent, Measure.real, Measure.prod_prod, measure_univ, one_mul]
    exact (measureReal_uniformInjection_apply w a).le
  · have hEmpty : {s : P.GroupSample label gap limit j | color (s.2 w) = c} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun s hs => hc ⟨s.2 w, hs⟩
    rw [hEmpty, measureReal_empty]
    positivity

/-- Conflict and reject removal in Phase 1 can only erase a raw color. -/
theorem assignedClassColor_of_initialTruePaint (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit) (v : V)
    {c : Fin (d + 1)} (hPaint : P.initialTruePaint label gap limit F seed sample v = some c) :
    assignedClassColor (P.paletteEmbedding label gap limit) sample.2 (P.classOf v) = c := by
  unfold initialTruePaint truePaintAfterInitialPruning InitialRejects.prunePaint initialClassPaint at hPaint
  split_ifs at hPaint
  exact Option.some.inj hPaint

/-- Store the unpruned Phase 1 assignments as slot colors for the external load calculation. -/
def initialRawGroupColors (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (j : P.Group) (s : P.GroupSample label gap limit j) : P.DenseState j :=
  ⟨∅, ∅, fun w => some (P.paletteEmbedding label gap limit j (s.2 w)), ∅⟩

/-- The raw color coverage event is local even when pruning decisions use more groups. -/
theorem initialRawExternalColorNeighbors_dependsOn (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) (target sources : Finset V) (c : Fin (d + 1)) :
    DependsOn (fun s : ∀ j, P.GroupSample label gap limit j =>
      P.newExternalColorNeighbors target sources (fun _ => Finset.univ) c
        (fun j => P.initialRawGroupColors label gap limit j (s j)))
      (P.externalColorGroups target sources : Set P.Group) := by
  intro left right agree
  exact P.newExternalColorNeighbors_dependsOn target sources _ c fun j hj =>
    congrArg (P.initialRawGroupColors label gap limit j) (agree j hj)

/-- The Phase 1 raw coverage of a prescribed external color is controlled by
the target cut and the smallest palette size. -/
theorem measureReal_initialRawExternalColorNeighbors_ge_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ)
    (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j))
    (lower : ℕ) (hLower : 0 < lower)
    (hPalette : ∀ j, lower ≤ Fintype.card (P.Palette label gap limit j))
    (target sources : Finset V) (hApart : Disjoint target sources)
    (b : ℕ) (hb : 0 < b) (hLight : ∀ v ∈ sources, insideDegree G target v ≤ b)
    (c : Fin (d + 1)) (t : ℝ) :
    (Measure.pi (P.groupSampleLaw label gap limit fit)).real
      {s | t ≤ (P.newExternalColorNeighbors target sources (fun _ => Finset.univ) c
        (fun j => P.initialRawGroupColors label gap limit j (s j))).card} ≤
      Real.exp (((Real.exp 1 - 1) * ((1 / (lower : ℝ)) * (cutSize G target : ℝ)) - t) /
        (2 * (b : ℝ))) := by
  classical
  let old := P.groupSampleLaw label gap limit fit
  let raw := P.initialRawGroupColors label gap limit
  let μ (j : P.Group) := (old j).map (raw j)
  have hMeas (j : P.Group) : Measurable (raw j) := measurable_of_countable _
  let : ∀ j, IsProbabilityMeasure (μ j) := fun j =>
    Measure.isProbabilityMeasure_map (hMeas j).aemeasurable
  have hInj (j : P.Group) : ∀ᵐ s ∂μ j, ∀ w w' a,
      s.paint w = some a → s.paint w' = some a → w = w' := by
    dsimp only [μ]
    rw [ae_map_iff (hMeas j).aemeasurable (Set.to_countable _).measurableSet]
    exact Filter.Eventually.of_forall fun s w w' _ h h' =>
      s.2.injective ((P.paletteEmbedding label gap limit j).injective
        ((Option.some.inj h).trans (Option.some.inj h').symm))
  have hPlacement (j : P.Group) (w : P.Slot j) :
      (μ j).real {s | s.paint w = some c} ≤ 1 / (lower : ℝ) := by
    dsimp only [μ, Measure.real]
    rw [Measure.map_apply (hMeas j) (Set.to_countable _).measurableSet]
    have hEvent : (raw j) ⁻¹' {s : P.DenseState j | s.paint w = some c} =
        {s : P.GroupSample label gap limit j | P.paletteEmbedding label gap limit j (s.2 w) = c} := by
      ext s
      simp [raw, initialRawGroupColors]
    rw [hEvent]
    exact (P.measureReal_groupSampleLaw_color_le label gap limit fit j w c).trans
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr hLower) (Nat.cast_le.mpr (hPalette j)))
  have hMap : (Measure.pi old).map (fun (s : ∀ j, P.GroupSample label gap limit j) j => raw j (s j)) =
      Measure.pi μ := Measure.pi_map_pi (fun j => (hMeas j).aemeasurable)
  let event : Set (∀ j, P.DenseState j) :=
    {state | t ≤ (P.newExternalColorNeighbors target sources (fun _ => Finset.univ) c state).card}
  have hEventMap : (Measure.pi old).real
      ((fun (s : ∀ j, P.GroupSample label gap limit j) j => raw j (s j)) ⁻¹' event) =
      (Measure.pi μ).real event := by
    simp only [Measure.real]
    rw [← Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    rw [hMap]
  change (Measure.pi old).real (_ ⁻¹' event) ≤ _
  rw [hEventMap]
  exact P.measureReal_newExternalColorNeighbors_ge_le target sources hApart b hb hLight
    (fun _ => Finset.univ) c (1 / (lower : ℝ)) t (by positivity) μ hInj (fun j w _ => hPlacement j w)

/-- Coverage by any retained subset of the Phase 1 assignments is bounded by raw coverage. -/
theorem card_externalColorNeighbors_le_initialRaw (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ)
    (s : ∀ j, P.GroupSample label gap limit j) (paint : V → Option (Fin (d + 1)))
    (hAssigned : ∀ v c, paint v = some c →
      assignedClassColor (P.paletteEmbedding label gap limit) (fun j => (s j).2) (P.classOf v) = c)
    (target sources : Finset V) (c : Fin (d + 1)) :
    (externalColorNeighbors G target sources paint c).card ≤
    (P.newExternalColorNeighbors target sources (fun _ => Finset.univ) c
      (fun j => P.initialRawGroupColors label gap limit j (s j))).card := by
  classical
  apply Finset.card_le_card
  intro v hv
  simp only [externalColorNeighbors, Finset.mem_filter] at hv
  obtain ⟨hTarget, w, hSource, hAdj, hColor⟩ := hv
  apply Finset.mem_filter.mpr
  refine ⟨hTarget, w, hSource, hAdj, Finset.mem_univ _, ?_⟩
  exact congrArg some (hAssigned w c hColor)

/-- The Phase 1 true coverage is bounded pointwise by the raw coverage. -/
theorem card_initialTrueExternalColorNeighbors_le_raw (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (s : ∀ j, P.GroupSample label gap limit j) (target sources : Finset V) (c : Fin (d + 1)) :
    (externalColorNeighbors G target sources
      (P.initialTruePaint label gap limit F seed (P.groupSampleEquiv label gap limit s)) c).card ≤
    (P.newExternalColorNeighbors target sources (fun _ => Finset.univ) c
      (fun j => P.initialRawGroupColors label gap limit j (s j))).card :=
  P.card_externalColorNeighbors_le_initialRaw label gap limit s _
    (fun v _ h => P.assignedClassColor_of_initialTruePaint label gap limit F seed
      (P.groupSampleEquiv label gap limit s) v h) target sources c

end InitialClassPartition
end MolloyReed.RandomClassColors
