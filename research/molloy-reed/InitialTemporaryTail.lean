import InitialVertexTruePaint
import InitialColorLocality
import Mathlib.Data.Nat.Log

/-! Tail bounds for counting temporary vertices in Phase 1. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory

/-- A fixed set of marked slot–color pairs has the binomial witness bound
under a uniform injection. -/
theorem measureReal_markedInjectionHits_ge_le {A C : Type*} [DecidableEq A] [DecidableEq C]
    [Fintype C] [Fintype (A ↪ C)] [Nonempty (A ↪ C)]
    [MeasurableSpace (A ↪ C)] [MeasurableSingletonClass (A ↪ C)]
    (marks : Finset (A × C)) (k lower : ℕ) (hLower : 0 < lower) (hPalette : lower ≤ Fintype.card C) :
    (uniformInjection A C).real {f | k ≤ (marks.filter fun q => f q.1 = q.2).card} ≤
      (marks.card.choose k : ℝ) * (3 / (lower : ℝ)) ^ k := by
  classical
  let μ := uniformInjection A C
  let witness (B : Finset (A × C)) : Set (A ↪ C) := {f | ∀ q ∈ B, f q.1 = q.2}
  let families := marks.powersetCard k
  have hCover : {f : A ↪ C | k ≤ (marks.filter fun q => f q.1 = q.2).card} ⊆
      ⋃ B ∈ families, witness B := by
    intro f hf
    obtain ⟨B, hB, hCard⟩ := Finset.exists_subset_card_eq hf
    exact Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hB.trans (Finset.filter_subset _ _), hCard⟩,
        fun q hq => (Finset.mem_filter.mp (hB hq)).2⟩⟩
  have hSmall (B : Finset (A × C)) (hB : B ∈ families) :
      μ.real (witness B) ≤ (3 / (lower : ℝ)) ^ k := by
    have hCard := (Finset.mem_powersetCard.mp hB).2
    by_cases hSlot : Set.InjOn (Prod.fst : A × C → A) (B : Set (A × C))
    · let sites : B ↪ A := ⟨fun q => q.val.1, fun q z h => Subtype.ext (hSlot q.property z.property h)⟩
      have hEvent : witness B = {f | ∀ q : B, f (sites q) = q.val.2} := by
        ext f
        exact ⟨fun h q => h q.val q.property, fun h q hq => h ⟨q, hq⟩⟩
      rw [hEvent, ← hCard, ← Fintype.card_coe B]
      exact measureReal_prescribed_le sites (fun q => q.val.2) lower hLower hPalette
    · have hEmpty : witness B = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro f hf
        apply hSlot
        intro q hq z hz he
        exact Prod.ext he ((hf q hq).symm.trans (congrArg f he |>.trans (hf z hz)))
      rw [hEmpty, measureReal_empty]
      positivity
  calc
    _ ≤ μ.real (⋃ B ∈ families, witness B) := measureReal_mono hCover (measure_ne_top _ _)
    _ ≤ ∑ B ∈ families, μ.real (witness B) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ families, (3 / (lower : ℝ)) ^ k := Finset.sum_le_sum hSmall
    _ = _ := by simp only [families, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Turn the binomial witness bound into a geometric bound when the number of
witnesses exceeds the expected scale by a fixed constant factor. -/
theorem markedInjectionFactorialBound (marks k lower : ℕ) (hLower : 0 < lower)
    (hScale : 18 * marks ≤ lower * k) :
    (marks.choose k : ℝ) * (3 / (lower : ℝ)) ^ k ≤ (1 / 2 : ℝ) ^ k := by
  by_cases hk : k = 0
  · simp [hk]
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hlR : 0 < (lower : ℝ) := Nat.cast_pos.mpr hLower
  have hExp : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := calc
    _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hFact : ((k : ℝ) / 3) ^ k ≤ (k.factorial : ℝ) := by
    rw [div_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
      ((Real.pow_div_factorial_le_exp (k : ℝ) hkR.le k).trans hExp)
  calc
    _ ≤ ((marks : ℝ) ^ k / (k.factorial : ℝ)) * (3 / (lower : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k marks) (by positivity)
    _ = ((marks : ℝ) * (3 / (lower : ℝ))) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ ((marks : ℝ) * (3 / (lower : ℝ))) ^ k / (((k : ℝ) / 3) ^ k) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hFact
    _ = (((marks : ℝ) * (3 / (lower : ℝ))) / ((k : ℝ) / 3)) ^ k := (div_pow _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      apply (div_le_iff₀ (by positivity)).mpr
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hlR).mpr
      have hScaleR : 18 * (marks : ℝ) ≤ (lower : ℝ) * (k : ℝ) := by exact_mod_cast hScale
      nlinarith only [hScaleR]

/-- A uniform bound on sections of an event in one coordinate of a
finite product also bounds the probability of the event itself. -/
theorem measureReal_pi_le_of_update {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Finite (X j)] [∀ j, MeasurableSpace (X j)]
    [∀ j, MeasurableSingletonClass (X j)] (μ : ∀ j, Measure (X j))
    [∀ j, IsProbabilityMeasure (μ j)] (j : J) (event : Set (∀ i, X i)) (r : ℝ) (hr : 0 ≤ r)
    (hSlice : ∀ s : ∀ i, X i, (μ j).real {x | Function.update s j x ∈ event} ≤ r) :
    (Measure.pi μ).real event ≤ r := by
  classical
  let outside := {i : J // i ≠ j}
  let ν := Measure.pi (fun i : outside => μ i.val)
  let join (p : (∀ i : outside, X i.val) × X j) (i : J) : X i :=
    if h : i = j then h.symm ▸ p.2 else p.1 ⟨i, h⟩
  have hMeas : Measurable join := measurable_of_countable _
  have hJoin : (ν.prod (μ j)).map join = Measure.pi μ := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hMeas (MeasurableSet.univ_pi hs)]
    have hRect : join ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun i : outside => s i.val) ×ˢ s j := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      constructor
      · intro h
        exact ⟨fun i => by simpa [join, i.property] using h i.val, by simpa [join] using h j⟩
      · intro h i
        by_cases hi : i = j
        · subst i
          simpa [join] using h.2
        · simpa [join, hi] using h.1 ⟨i, hi⟩
    rw [hRect, Measure.prod_prod, Measure.pi_pi]
    change (∏ i : {i : J // i ≠ j}, μ i.val (s i.val)) * μ j (s j) = _
    rw [← Finset.prod_subtype (Finset.univ.erase j) (by simp) (fun i => μ i (s i)),
      Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  let lifted := join ⁻¹' event
  have hMass : (ν.prod (μ j)) lifted ≤ ENNReal.ofReal r := by
    rw [Measure.prod_apply (hMeas (Set.to_countable event).measurableSet)]
    have hConst : (∫⁻ _ : ∀ i : outside, X i.val, ENNReal.ofReal r ∂ν) = ENNReal.ofReal r := by
      rw [lintegral_const, measure_univ, mul_one]
    refine (lintegral_mono fun s => ?_).trans_eq hConst
    let slice := (fun x => (s, x)) ⁻¹' lifted
    have hSliceBound : (μ j).real slice ≤ r := by
      by_cases hempty : slice.Nonempty
      · obtain ⟨x₀, _⟩ := hempty
        have hEq : slice = {x | Function.update (join (s, x₀)) j x ∈ event} := by
          ext x
          have hUpdate : join (s, x) = Function.update (join (s, x₀)) j x := by
            funext i
            by_cases hi : i = j
            · subst i
              simp [join]
            · simp [join, hi]
          exact Iff.of_eq (congrArg (fun u => u ∈ event) hUpdate)
        exact hEq ▸ hSlice (join (s, x₀))
      · rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty]
        exact hr
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal hSliceBound
  rw [← hJoin, Measure.real, Measure.map_apply hMeas (Set.to_countable event).measurableSet,
    ← ENNReal.toReal_ofReal hr]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass

namespace InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification
open scoped MolloyReed.RandomClassColors.InitialClassPartition

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

abbrev InitialGroupChoices (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) :=
  ∀ j, P.GroupSample label gap limit j

/-- Mark each distinct class–color pair that conflicts at an eligible vertex. -/
noncomputable def initialTemporaryMarks (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (paint : V → Option (Fin (d + 1))) (j : P.Group) (a : ℕ) :
    Finset (P.Slot j × P.Palette label gap limit j) :=
  (P.roundExternalConflictPairs label paint j Finset.univ (P.allowedColors label gap limit j) a).image
    fun q => (q.1.1.val, q.2)

noncomputable def initialTemporaryHits (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (s : P.InitialGroupChoices label gap limit) (j : P.Group) (a : ℕ) :
    Finset (P.Slot j × P.Palette label gap limit j) :=
  (P.initialTemporaryMarks label gap limit
    (P.assembledDensePaint fun i => P.initialRawGroupColors label gap limit i (s i)) j a).filter
      fun q => (s j).2 q.1 = q.2

/-- Temporary vertices counted at their own external degree, among those that
kept a raw color after Phase 1 reject removal. -/
noncomputable def initialVertexTemporary (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) (a : ℕ) : Finset V :=
  open Classical in
  (P.block j).filter fun v => outsideDegree G (P.block j) v ≤ a ∧
    P.initialPrunedVertexPaint label gap limit F seed sample v ≠ none ∧
    P.initialVertexTruePaint label gap limit F seed sample v = none

/-- Each raw hit accounts for at most two temporary vertices. -/
theorem card_initialVertexTemporary_le_hits (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (s : P.InitialGroupChoices label gap limit)
    (j : P.Group) (a : ℕ) :
    (P.initialVertexTemporary label gap limit F seed (P.groupSampleEquiv label gap limit s) j a).card ≤
      2 * (P.initialTemporaryHits label gap limit s j a).card := by
  classical
  let hits := P.initialTemporaryHits label gap limit s j a
  let sample := P.groupSampleEquiv label gap limit s
  let paint := P.assembledDensePaint fun i => P.initialRawGroupColors label gap limit i (s i)
  let covered (q : P.Slot j × P.Palette label gap limit j) := P.vertices ⟨j, q.1⟩
  have hCover : P.initialVertexTemporary label gap limit F seed sample j a ⊆ hits.biUnion covered := by
    intro v hv
    simp only [initialVertexTemporary, Finset.mem_filter] at hv
    obtain ⟨hBlock, hDegree, hPruned, hTemp⟩ := hv
    obtain ⟨w, hAdj, hOther, hColor⟩ := P.exists_external_raw_conflict_of_initialVertexTemporary
      label gap limit F seed sample v hPruned hTemp
    have hClassGroup := (P.memBlock j v).mp hBlock
    generalize hClass : P.classOf v = q at hClassGroup
    obtain ⟨i, slot⟩ := q
    change i = j at hClassGroup
    subst i
    let u : P.RoundVertex j Finset.univ := ⟨⟨slot, Finset.mem_univ _⟩, ⟨v, hClass ▸ P.cover v⟩⟩
    let c := (s j).2 slot
    have hRaw : paint w = some c.val := by
      change some (assignedClassColor (P.paletteEmbedding label gap limit) sample.2 (P.classOf w)) = some c.val
      rw [← hColor, hClass]
      rfl
    have hPair : (u, c) ∈ P.roundExternalConflictPairs label paint j Finset.univ
        (P.allowedColors label gap limit j) a := by
      apply (P.mem_roundExternalConflictPairs_iff_unsafe label paint j a u c).mpr
      exact ⟨hDegree, fun h => (h w hAdj hOther).1 hRaw⟩
    have hHit : (slot, c) ∈ hits := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(u, c), hPair, rfl⟩, rfl⟩
    have hvCovered : v ∈ P.vertices ⟨j, slot⟩ := hClass ▸ P.cover v
    exact Finset.mem_biUnion.mpr ⟨(slot, c), hHit, hvCovered⟩
  calc
    _ ≤ (hits.biUnion covered).card := Finset.card_le_card hCover
    _ ≤ hits.card * 2 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun q _ => (P.class_properties ⟨j, q.1⟩).1
    _ = _ := Nat.mul_comm _ _

/-- On every exterior assignment, the Phase 1 class permutation has a
geometric tail for the temporary-color test at the given cutoff. -/
theorem measureReal_initialTemporaryHits_ge_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ)
    (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j))
    (j : P.Group) (a : ℕ) (hPalette : 0 < Fintype.card (P.Palette label gap limit j)) :
    (Measure.pi (P.groupSampleLaw label gap limit fit)).real
      {s | 72 * a ≤ (P.initialTemporaryHits label gap limit s j a).card} ≤ (1 / 2 : ℝ) ^ (72 * a) := by
  classical
  let μ := P.groupSampleLaw label gap limit fit
  let Ω := P.InitialGroupChoices label gap limit
  let event : Set Ω := {s | 72 * a ≤ (P.initialTemporaryHits label gap limit s j a).card}
  let raw (s : Ω) := P.assembledDensePaint fun i => P.initialRawGroupColors label gap limit i (s i)
  apply measureReal_pi_le_of_update μ j event _ (by positivity)
  intro s
  let marks := P.initialTemporaryMarks label gap limit (raw s) j a
  let embEvent : Set (P.Slot j ↪ P.Palette label gap limit j) :=
    {f | 72 * a ≤ (marks.filter fun q => f q.1 = q.2).card}
  have hSlice : {x | Function.update s j x ∈ event} = Set.univ ×ˢ embEvent := by
    ext x
    have hSame : P.initialTemporaryMarks label gap limit (raw (Function.update s j x)) j a = marks := by
      have hAgree (v : V) (hv : v ∉ P.block j) : raw (Function.update s j x) v = raw s v := by
        have hNe : (P.classOf v).1 ≠ j := fun he => hv ((P.memBlock j v).mpr he)
        simp only [raw, assembledDensePaint, Function.update_of_ne hNe]
      unfold initialTemporaryMarks marks
      rw [P.roundExternalConflictPairs_eq_of_eq_outside label _ _ j _ _ a hAgree]
      rfl
    change (72 * a ≤ (P.initialTemporaryHits label gap limit (Function.update s j x) j a).card) ↔
      (x ∈ Set.univ ×ˢ embEvent)
    change (72 * a ≤ ((P.initialTemporaryMarks label gap limit (raw (Function.update s j x)) j a).filter
      fun q => (Function.update s j x j).2 q.1 = q.2).card) ↔ (x ∈ Set.univ ×ˢ embEvent)
    simp only [Function.update_self, hSame, embEvent, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  let : Nonempty (P.Slot j ↪ P.Slot j) := ⟨Function.Embedding.refl _⟩
  let : Nonempty (P.Slot j ↪ P.Palette label gap limit j) :=
    Function.Embedding.nonempty_of_card_le (fit j)
  let omissions := uniformInjection (P.Slot j) (P.Slot j)
  let colors := uniformInjection (P.Slot j) (P.Palette label gap limit j)
  rw [hSlice]
  change (omissions.prod colors).real (Set.univ ×ˢ embEvent) ≤ _
  rw [Measure.real, Measure.prod_prod, measure_univ, one_mul]
  refine (measureReal_markedInjectionHits_ge_le marks (72 * a)
    (Fintype.card (P.Palette label gap limit j)) hPalette le_rfl).trans ?_
  apply markedInjectionFactorialBound _ _ _ hPalette
  have hCount : marks.card ≤ Fintype.card (P.Slot j) * (4 * a) := by
    exact Finset.card_image_le.trans (by simpa only [Finset.card_univ] using
      (P.card_roundExternalConflictPairs_le_pool label (raw s) j Finset.univ
        (P.allowedColors label gap limit j) a))
  calc
    _ ≤ 18 * (Fintype.card (P.Slot j) * (4 * a)) := Nat.mul_le_mul_left _ hCount
    _ ≤ 18 * (Fintype.card (P.Palette label gap limit j) * (4 * a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (fit j))
    _ = _ := by ring

/-- A block's temporary-color test uses only assignments in its Phase 1
dependency neighborhood. -/
theorem initialTemporaryHits_dependsOn (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (hd : 10000 ≤ d) (x : V) (a : ℕ) :
    DependsOn (fun s : P.InitialGroupChoices label gap limit =>
      P.initialTemporaryHits label gap limit s (P.classOf x).1 a) (P.initialEventGroups x : Set P.Group) := by
  classical
  intro left right agree
  let j := (P.classOf x).1
  let raw (s : P.InitialGroupChoices label gap limit) :=
    P.assembledDensePaint fun i => P.initialRawGroupColors label gap limit i (s i)
  have hOwn : left j = right j :=
    agree j (Finset.mem_image_of_mem _ ((mem_closedBall G).mpr (by simp)))
  have hRaw (v : V) (hv : v ∈ P.block j) (w : V) (hAdj : G.Adj v w) :
      raw left w = raw right w := by
    have hNear : G.edist x v ≤ 2 :=
      P.edist_le_two_of_same_group hd ((P.memBlock j v).mp hv).symm
    have hEdge : G.edist v w ≤ 1 := (G.edist_eq_one_iff_adj.mpr hAdj).le
    have hDist : G.edist x w ≤ 2 + 1 := G.edist_triangle.trans (add_le_add hNear hEdge)
    have hBall : w ∈ closedBall G 5 x := (mem_closedBall G).mpr (hDist.trans (by decide))
    have hMem : (P.classOf w).1 ∈ P.initialEventGroups x := Finset.mem_image_of_mem _ hBall
    exact congrArg (fun s => (P.initialRawGroupColors label gap limit (P.classOf w).1 s).paint (P.classOf w).2)
      (agree _ hMem)
  have hPairs : P.roundExternalConflictPairs label (raw left) j Finset.univ
      (P.allowedColors label gap limit j) a = P.roundExternalConflictPairs label (raw right) j Finset.univ
        (P.allowedColors label gap limit j) a := by
    ext q
    obtain ⟨v, c⟩ := q
    have hLists := externalColorList_eq_of_external_eq G (fun w => (P.classOf w).1)
      label (raw left) (raw right) v.2.val
      (fun w hAdj _ => hRaw _ (P.roundVertex_mem_block j v) w hAdj)
    simp only [mem_roundExternalConflictPairs, roundExternalColors, Finset.mem_filter, Finset.mem_univ,
      true_and, hLists]
  change ((P.initialTemporaryMarks label gap limit (raw left) j a).filter
      fun q => (left j).2 q.1 = q.2) =
    ((P.initialTemporaryMarks label gap limit (raw right) j a).filter fun q => (right j).2 q.1 = q.2)
  rw [initialTemporaryMarks, initialTemporaryMarks, hPairs, hOwn]

/-- The local event that some cutoff in the tested interval has too many
Phase 1 temporary-color hits. -/
def badInitialTemporaryHits (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit minimum : ℕ) (x : V) : Set (P.InitialGroupChoices label gap limit) :=
  ⋃ a ∈ Finset.Icc minimum d, {s | 72 * a ≤ (P.initialTemporaryHits label gap limit s (P.classOf x).1 a).card}

theorem badInitialTemporaryHits_dependsOn (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit minimum : ℕ) (hd : 10000 ≤ d) (x : V) :
    DependsOn (fun s => s ∈ P.badInitialTemporaryHits label gap limit minimum x)
      (P.initialEventGroups x : Set P.Group) := by
  intro left right agree
  simp only [badInitialTemporaryHits, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact congrArg Exists (funext fun a => congrArg (fun p : Prop => ∃ _ : a ∈ Finset.Icc minimum d, p)
    (congrArg (fun q : Finset _ => 72 * a ≤ q.card)
      (P.initialTemporaryHits_dependsOn label gap limit hd x a agree)))

/-- The union bound for all tested Phase 1 cutoffs at a block. -/
theorem measureReal_badInitialTemporaryHits_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ)
    (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j))
    (minimum : ℕ) (x : V) (hPalette : 0 < Fintype.card (P.Palette label gap limit (P.classOf x).1)) :
    (Measure.pi (P.groupSampleLaw label gap limit fit)).real
      (P.badInitialTemporaryHits label gap limit minimum x) ≤
        ((d + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (72 * minimum) := by
  let μ := Measure.pi (P.groupSampleLaw label gap limit fit)
  let event (a : ℕ) : Set (P.InitialGroupChoices label gap limit) :=
    {s | 72 * a ≤ (P.initialTemporaryHits label gap limit s (P.classOf x).1 a).card}
  calc
    _ ≤ ∑ a ∈ Finset.Icc minimum d, μ.real (event a) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.Icc minimum d, (1 / 2 : ℝ) ^ (72 * minimum) :=
      Finset.sum_le_sum fun a ha =>
        (P.measureReal_initialTemporaryHits_ge_le label gap limit fit (P.classOf x).1 a hPalette).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp ha).1))
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

/-- The logarithmic minimum cutoff leaves room in the Phase 1 local-lemma budget. -/
theorem initialTemporaryTail_fits_budget (d : ℕ) (hd : 0 < d) :
    ((d + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (72 * Nat.clog 2 (d + 1)) ≤
      1 / (16 * ((((d + 1) ^ 12 : ℕ) : ℝ) + 1)) := by
  let x := ((d + 1 : ℕ) : ℝ)
  have hx : 2 ≤ x := by
    dsimp only [x]
    exact_mod_cast (show 2 ≤ d + 1 by omega)
  have hxPos : 0 < x := by linarith
  have hPow : x ^ 72 ≤ (2 : ℝ) ^ (72 * Nat.clog 2 (d + 1)) := by
    rw [Nat.mul_comm, pow_mul]
    have h := Nat.le_pow_clog (by decide : 1 < 2) (d + 1)
    have hR : x ≤ (2 : ℝ) ^ Nat.clog 2 (d + 1) := by
      dsimp only [x]
      exact_mod_cast h
    exact pow_le_pow_left₀ hxPos.le hR _
  have hSmall : 1 ≤ x ^ 12 := one_le_pow₀ (by linarith)
  have hLarge : (32 : ℝ) ≤ x ^ 59 := calc
    _ = (2 : ℝ) ^ 5 := by norm_num
    _ ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx _
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hBound : x * (16 * (x ^ 12 + 1)) ≤ x ^ 72 := by
    calc
      _ ≤ x * (16 * (x ^ 12 + x ^ 12)) := mul_le_mul_of_nonneg_left (by linarith) hxPos.le
      _ = x ^ 13 * 32 := by ring
      _ ≤ x ^ 13 * x ^ 59 := mul_le_mul_of_nonneg_left hLarge (by positivity)
      _ = _ := by rw [← pow_add]
  simp only [Nat.cast_pow]
  change x * (1 / 2 : ℝ) ^ (72 * Nat.clog 2 (d + 1)) ≤ 1 / (16 * (x ^ 12 + 1))
  rw [one_div_pow, mul_one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
    rw [one_mul]
    exact hBound.trans hPow)

end InitialClassPartition
end MolloyReed.RandomClassColors
