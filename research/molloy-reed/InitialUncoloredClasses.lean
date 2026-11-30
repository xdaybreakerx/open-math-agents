import InitialRepeatedColorLaw

/-! The classes left uncolored for the next dense-group coloring step
are the omitted classes and the classes erased by reject removal. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupFintype InitialClassPartition.groupDecidableEq

/-- The classes erased because a reject target reached the threshold. -/
noncomputable def prunedByInitialRejects (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit) :
    Finset (Sigma P.Slot) :=
  InitialRejects.prunedClasses
    (initialClassPaint (classesAfterOmission seed sample.1) (P.paletteEmbedding label gap limit))
    (InitialRejects.graphRejectArcs G) (P.classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2)
    (2 * (101 + F) * (20000 * F ^ 2)) sample.2

/-- The classes that will need a color in the next step. A retained
class with a conflict can still carry its temporary color. -/
noncomputable def uncoloredGroupClasses (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) : Finset (P.Slot j) :=
  (Finset.univ \ classesAfterOmission seed sample.1 j) ∪
    priorInGroup (P.prunedByInitialRejects label gap limit F seed sample) j

/-- The initial class colors after reject removal, including temporarily
colored classes in dense groups. -/
noncomputable def initialClassPaintAfterRejects (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (q : Sigma P.Slot) : Option (Fin (d + 1)) :=
  if q ∈ P.prunedByInitialRejects label gap limit F seed sample then none
  else initialClassPaint (classesAfterOmission seed sample.1) (P.paletteEmbedding label gap limit) sample.2 q

theorem mem_uncoloredGroupClasses (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) (w : P.Slot j) :
    w ∈ P.uncoloredGroupClasses label gap limit F seed sample j ↔
      P.initialClassPaintAfterRejects label gap limit F seed sample ⟨j, w⟩ = none := by
  classical
  simp only [uncoloredGroupClasses, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_priorInGroup, initialClassPaintAfterRejects, initialClassPaint]
  by_cases hPruned : (⟨j, w⟩ : Sigma P.Slot) ∈ P.prunedByInitialRejects label gap limit F seed sample
  · simp [hPruned]
  · by_cases hKept : w ∈ classesAfterOmission seed sample.1 j <;> simp [hPruned, hKept]

/-- The sampled color corresponding to a class slot, including slots
whose color was omitted or erased in Phase 1. -/
def sampledColorEmbedding (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (sample : P.InitialSample label gap limit) (j : P.Group) :
    P.Slot j ↪ Fin (d + 1) :=
  (sample.2 j).trans (P.paletteEmbedding label gap limit j)

/-- The sampled colors available for the next step in this group. -/
noncomputable def unusedSampledColors (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) : Finset (Fin (d + 1)) :=
  (P.uncoloredGroupClasses label gap limit F seed sample j).map (P.sampledColorEmbedding label gap limit sample j)

theorem card_unusedSampledColors (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) :
    (P.unusedSampledColors label gap limit F seed sample j).card =
      (P.uncoloredGroupClasses label gap limit F seed sample j).card :=
  Finset.card_map _

/-- The next step has precisely the sampled colors that Phase 1 left
unused, including any color hidden by the omission permutation. -/
theorem unusedSampledColors_eq_sdiff (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) :
    let color := P.sampledColorEmbedding label gap limit sample j
    let W := P.uncoloredGroupClasses label gap limit F seed sample j
    P.unusedSampledColors label gap limit F seed sample j =
      Finset.univ.map color \ (Finset.univ \ W).map color := by
  dsimp only
  rw [← Finset.map_sdiff, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  rfl

def groupSlots (P : InitialClassPartition G d) (j : P.Group) : Finset (Sigma P.Slot) :=
  Finset.univ.map (Function.Embedding.sigmaMk j)

private theorem map_priorInGroup (P : InitialClassPartition G d) (removed : Finset (Sigma P.Slot))
    (j : P.Group) :
    (priorInGroup removed j).map (Function.Embedding.sigmaMk j) = P.groupSlots j ∩ removed := by
  ext q
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨w, Finset.mem_univ _, rfl⟩, mem_priorInGroup.mp hw⟩
  · intro h
    obtain ⟨hSlot, hPruned⟩ := Finset.mem_inter.mp h
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hSlot
    exact Finset.mem_map.mpr ⟨w, mem_priorInGroup.mpr hPruned, rfl⟩

private theorem mem_kept_of_mem_prunedByInitialRejects (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) {q : Sigma P.Slot}
    (hq : q ∈ P.prunedByInitialRejects label gap limit F seed sample) :
    q.2 ∈ classesAfterOmission seed sample.1 q.1 := by
  classical
  unfold prunedByInitialRejects InitialRejects.prunedClasses at hq
  obtain ⟨e, he, hc⟩ := Finset.mem_image.mp hq
  have hHit := (Finset.mem_filter.mp he).1
  have hPaint := (InitialRejects.mem_realizedRejects _ _ _ _ _ _).mp hHit |>.2
  change P.classOf e.1 = q at hc
  rw [show (P.classOf ∘ Prod.fst) e = q from hc] at hPaint
  unfold initialClassPaint at hPaint
  split_ifs at hPaint with hKept
  exact hKept

/-- The two contributions to the uncolored class count are disjoint. -/
theorem card_uncoloredGroupClasses (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) :
    (P.uncoloredGroupClasses label gap limit F seed sample j).card =
      (seed j).card + (P.groupSlots j ∩ P.prunedByInitialRejects label gap limit F seed sample).card := by
  classical
  let omitted := Finset.univ \ classesAfterOmission seed sample.1 j
  let removed := P.prunedByInitialRejects label gap limit F seed sample
  have hDisjoint : Disjoint omitted (priorInGroup removed j) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hOmitted hPruned
    exact (Finset.mem_sdiff.mp hOmitted).2
      (P.mem_kept_of_mem_prunedByInitialRejects label gap limit F seed sample (mem_priorInGroup.mp hPruned))
  have hOmitted : omitted.card = (seed j).card := by
    have hSub : (seed j).map (sample.1 j) ⊆ Finset.univ := Finset.subset_univ _
    simp only [omitted, classesAfterOmission, Finset.sdiff_sdiff_eq_self hSub, Finset.card_map]
  have hRemoved : (priorInGroup removed j).card = (P.groupSlots j ∩ removed).card := by
    rw [← P.map_priorInGroup removed j, Finset.card_map]
  change (omitted ∪ priorInGroup removed j).card = _
  rw [Finset.card_union_of_disjoint hDisjoint, hOmitted, hRemoved]

theorem card_uncoloredGroupClasses_eq_add_pruned (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (j : P.Group) :
    (P.uncoloredGroupClasses label gap limit F seed sample j).card = (seed j).card +
      (priorInGroup (P.prunedByInitialRejects label gap limit F seed sample) j).card := by
  rw [P.card_uncoloredGroupClasses, ← P.map_priorInGroup, Finset.card_map]

/-- For a fixed group, the probability that at least `n` more classes
are uncolored than were omitted is exponentially small in `n`. -/
theorem measureReal_many_uncoloredGroupClasses_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F n : ℕ) (hd : 0 < d) (hF : 0 < F)
    (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j))
    (palette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (P.Palette label gap limit j) : ℝ))
    (degree : ∀ v, G.degree v ≤ d) (fraction : d + 1 ≤ F * n)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (seed : ∀ j, Finset (P.Slot j)) (j : P.Group) :
    (P.initialLaw label gap limit fit).real
      {s | (seed j).card + n ≤ (P.uncoloredGroupClasses label gap limit F seed s j).card} ≤
        2 * (3 / 4 : ℝ) ^ n := by
  classical
  let permutationNonempty (k : P.Group) : Nonempty (P.Slot k ↪ P.Slot k) := ⟨Function.Embedding.refl _⟩
  let assignmentNonempty (k : P.Group) : Nonempty (P.Slot k ↪ P.Palette label gap limit k) :=
    Function.Embedding.nonempty_of_card_le (fit k)
  let μ := uniformGroups P.Slot P.Slot
  let ν := uniformGroups P.Slot (P.Palette label gap limit)
  let event : Set (P.InitialSample label gap limit) :=
    {s | (seed j).card + n ≤ (P.uncoloredGroupClasses label gap limit F seed s j).card}
  have hGroupSize : (P.groupSlots j).card ≤ d + 1 := by
    simp only [groupSlots, Finset.card_map, Finset.card_univ, Fintype.card_coe]
    by_cases hj : P.dense j
    · obtain ⟨data, hClasses⟩ := P.denseData j hj
      rw [hClasses]
      exact data.classUpper
    · obtain ⟨_, _, hClasses⟩ := P.sparseData j hj
      rw [hClasses, Finset.card_singleton]
      omega
  have hClassSize (q : Sigma P.Slot) : ((Finset.univ : Finset V).filter fun v => P.classOf v = q).card ≤ 2 := by
    refine (Finset.card_le_card ?_).trans (P.class_properties q).1
    intro v hv
    exact (Finset.mem_filter.mp hv).2 ▸ P.cover v
  have hConditional (perm : ∀ k, P.Slot k ↪ P.Slot k) :
      ν.real (Prod.mk perm ⁻¹' event) ≤ 2 * (3 / 4 : ℝ) ^ n := by
    let kept := classesAfterOmission seed perm
    let color := P.paletteEmbedding label gap limit
    have hPreimage : Prod.mk perm ⁻¹' event =
        {f | n ≤ (P.groupSlots j ∩ P.prunedByInitialRejects label gap limit F seed (perm, f)).card} := by
      ext f
      change (seed j).card + n ≤ (P.uncoloredGroupClasses label gap limit F seed (perm, f) j).card ↔ _
      rw [P.card_uncoloredGroupClasses]
      exact Nat.add_le_add_iff_left
    rw [hPreimage]
    exact InitialRejects.measureReal_graph_many_classes_pruned_le G ν (initialClassPaint kept color)
      P.classOf label hClassSize proper (P.groupSlots j) d F n hd hF degree (hGroupSize.trans (by omega))
      (hGroupSize.trans fraction) (prescriptionBound_initialClassPaint kept color d hd palette)
  change (μ.prod ν).real event ≤ _
  simpa only [measureReal_empty, zero_add] using
    measureReal_prod_le_of_conditional μ ν ∅ event (2 * (3 / 4 : ℝ) ^ n) (by positivity) (fun p _ => hConditional p)

end MolloyReed.RandomClassColors.InitialClassPartition
