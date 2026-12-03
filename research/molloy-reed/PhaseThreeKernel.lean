import PhaseThreeSmallDegree
import Phase3ReserveHandoff

/-! Singleton kernels for the swaps in Section 6.1 of
Molloy and Reed's total-coloring proof. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

/-- A near-full dense block has a large kernel of singleton classes. -/
theorem exists_nearFull_singleton_kernel (P : InitialClassPartition G d) (hd : 0 < d)
    (reg : G.IsRegularOfDegree d) (j : P.Group) (hDense : P.dense j)
    (k : ℕ) (hGap : 2000000 * k ≤ d) (hFull : d + 1 ≤ (P.classes j).card + k) :
    ∃ kernel : Finset V, kernel ⊆ P.block j ∧
      (∀ v ∈ kernel, P.vertices (P.classOf v) = {v} ∧ outsideDegree G (P.block j) v ≤ k) ∧
      d + 1 ≤ kernel.card + 13 * k ∧ (P.block j \ kernel).card ≤ 12 * k ∧
      cutSize G (P.block j) ≤ 14 * k * d := by
  obtain ⟨data, hClasses⟩ := P.denseData j hDense
  rw [hClasses] at hFull
  obtain ⟨kernel, hSub, hDegree, _, _, hRest, hCut, hSingleton⟩ :=
    denseCluster_near_full_unmatched_kernel G d k hd reg data.denseCenter data.cluster data.isMatching
      data.cap data.cappedOrMaximum data.classUpper hFull hGap
  refine ⟨kernel, hSub, fun v hv => ⟨?_, (hDegree v hv).1⟩, ?_, hRest, hCut⟩
  · have hSingle : ({v} : Finset V) ∈ P.classes j := by
      rw [hClasses, matchingClasses]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hSingleton hv, rfl⟩)
    let q : Sigma P.Slot := ⟨j, ⟨{v}, hSingle⟩⟩
    have hClass := P.belongs q v (by change v ∈ ({v} : Finset V); simp)
    exact congrArg P.vertices hClass
  · have hCard := Finset.card_sdiff_add_card_eq_card hSub
    have hClasses := data.isMatching.card_classes
    omega

/-- No other vertex in the block has the raw color of a singleton class. -/
theorem classAssignmentVertexColor_inj_of_singleton (P : InitialClassPartition G d)
    (full : ∀ j, P.Slot j ↪ Fin (d + 1)) {v w : V}
    (hSingle : P.vertices (P.classOf v) = {v}) (hGroup : (P.classOf v).1 = (P.classOf w).1)
    (hColor : P.classAssignmentVertexColor full v = P.classAssignmentVertexColor full w) : v = w := by
  generalize hV : P.classOf v = q at hGroup
  generalize hW : P.classOf w = z at hGroup
  obtain ⟨i, s⟩ := q
  obtain ⟨j, t⟩ := z
  change i = j at hGroup
  subst j
  have hSameColor : full i s = full i t := by
    let read (q : Sigma P.Slot) := full q.1 q.2
    change read (P.classOf v) = read (P.classOf w) at hColor
    rw [hV, hW] at hColor
    exact hColor
  have hClass : P.classOf v = P.classOf w :=
    hV.trans ((congrArg (Sigma.mk i) ((full i).injective hSameColor)).trans hW.symm)
  have hMem : w ∈ P.vertices (P.classOf v) := hClass.symm ▸ P.cover w
  rw [hSingle] at hMem
  exact (Finset.mem_singleton.mp hMem).symm

/-- A possible donor has a true color that can move to the target and can
itself receive the target's raw color without an external conflict. -/
noncomputable def kernelSwapDonors (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint exterior : V → Option (Fin (d + 1)))
    (kernel : Finset V) (target : V) (c : Fin (d + 1)) : Finset V :=
  open Classical in
  kernel.filter fun v => ∃ b, paint v = some b ∧
    c ∉ externalColorList G (fun w => (P.classOf w).1) label exterior v ∧
    b ∉ externalColorList G (fun w => (P.classOf w).1) label exterior target

open scoped Classical in
/-- The donor pool loses uncolored vertices, vertices that cannot take the
target color, and donors whose colors are forbidden at the target. -/
theorem card_kernelSwapDonors_add_losses (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (paint exterior : V → Option (Fin (d + 1))) (hRaw : Extends paint (some ∘ P.classAssignmentVertexColor full))
    (j : P.Group) (kernel : Finset V) (hKernel : kernel ⊆ P.block j)
    (hSingle : ∀ v ∈ kernel, P.vertices (P.classOf v) = {v})
    (target : V) (ht : target ∈ P.block j) (c : Fin (d + 1)) :
    let sources := Finset.univ \ P.block j
    let edgeBlocked := kernel.filter fun v => ∃ w ∉ P.block j, G.Adj v w ∧ label w v = c
    kernel.card ≤
      (P.kernelSwapDonors label paint exterior kernel target c).card +
        (kernel.filter (fun v => paint v = none)).card +
        (externalColorNeighbors G kernel sources exterior c).card + edgeBlocked.card +
        2 * outsideDegree G (P.block j) target := by
  classical
  let groups := fun v => (P.classOf v).1
  let sources := Finset.univ \ P.block j
  let donors := P.kernelSwapDonors label paint exterior kernel target c
  let uncolored := kernel.filter fun v => paint v = none
  let neighbors := externalColorNeighbors G kernel sources exterior c
  let edgeBlocked := kernel.filter fun v => ∃ w ∉ P.block j, G.Adj v w ∧ label w v = c
  let blocked := externalColorList G groups label exterior target
  let cannotGive := kernel.filter fun v => ∃ b ∈ blocked, paint v = some b
  have hCover : kernel ⊆ donors ∪ uncolored ∪ neighbors ∪ edgeBlocked ∪ cannotGive := by
    intro v hv
    cases hc : paint v with
    | none =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hc⟩))))
    | some b =>
      by_cases hGive : b ∈ blocked
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, b, hGive, hc⟩)
      by_cases hReceive : c ∈ externalColorList G groups label exterior v
      · obtain ⟨w, hAdj, hDiff, hColor⟩ := (mem_externalColorList G groups label exterior v c).mp hReceive
        have hBlock : w ∉ P.block j := fun hw =>
          hDiff (((P.memBlock j v).mp (hKernel hv)).trans ((P.memBlock j w).mp hw).symm)
        rcases hColor with he | hp
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hv, w, hBlock, hAdj, he.symm⟩))
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          apply Finset.mem_union_right
          change v ∈ externalColorNeighbors G kernel sources exterior c
          simp only [externalColorNeighbors, Finset.mem_filter]
          exact ⟨hv, w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBlock⟩, hAdj, hp⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, b, hc, hReceive, hGive⟩))))
  have hGiveCount : cannotGive.card ≤ blocked.card := by
    refine (Finset.card_le_card_of_injOn (t := blocked.image some) paint ?_ ?_).trans Finset.card_image_le
    · intro v hv
      obtain ⟨_, b, hb, hc⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_image.mpr ⟨b, hb, hc.symm⟩
    · intro v hv w hw he
      obtain ⟨hV, b, _, hb⟩ := Finset.mem_filter.mp hv
      have hW := (Finset.mem_filter.mp hw).1
      exact P.classAssignmentVertexColor_inj_of_singleton full (hSingle v hV)
        (((P.memBlock j v).mp (hKernel hV)).trans ((P.memBlock j w).mp (hKernel hW)).symm)
        (Option.some.inj ((hRaw v b hb).trans (hRaw w b (he.symm.trans hb)).symm))
  have hList : blocked.card ≤ 2 * outsideDegree G (P.block j) target := by
    rw [Nat.mul_comm]
    exact P.card_externalColorList_le_outsideDegree label exterior j target ht
  have hCards := Finset.card_le_card hCover
  have hUnion₁ := Finset.card_union_le donors uncolored
  have hUnion₂ := Finset.card_union_le (donors ∪ uncolored) neighbors
  have hUnion₃ := Finset.card_union_le (donors ∪ uncolored ∪ neighbors) edgeBlocked
  have hUnion₄ := Finset.card_union_le (donors ∪ uncolored ∪ neighbors ∪ edgeBlocked) cannotGive
  change kernel.card ≤ donors.card + uncolored.card + neighbors.card + edgeBlocked.card +
    2 * outsideDegree G (P.block j) target
  omega

end MolloyReed.RandomClassColors.InitialClassPartition
