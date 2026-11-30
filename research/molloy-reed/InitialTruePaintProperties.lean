import InitialRepeatedColorLaw
import SparsificationRounds

/-! The true colors chosen in Phase 1 form a proper partial
coloring with bounded incoming rejects. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

set_option maxHeartbeats 900000 in
/-- True colors pass every conflict test and every initial reject test. -/
theorem initialTruePaint_proper_and_bounded (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (hF : 0 < F)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit) :
    let paint := P.initialTruePaint label gap limit F seed sample
    Proper G paint ∧ ∀ v, (incomingRejects G label paint v).card < 2 * (101 + F) * (20000 * F ^ 2) := by
  classical
  let paint := P.initialTruePaint label gap limit F seed sample
  let kept := classesAfterOmission seed sample.1
  let color := P.paletteEmbedding label gap limit
  let assigned := assignedClassColor color sample.2
  let E := InitialRejects.graphRejectArcs G
  let src : V × V → Sigma P.Slot := P.classOf ∘ Prod.fst
  let edgeLabel (e : V × V) := label e.1 e.2
  let threshold := 2 * (101 + F) * (20000 * F ^ 2)
  let pruned := InitialRejects.prunePaint (initialClassPaint kept color) E src Prod.snd edgeLabel threshold
  let conflictFree (v : V) := ∀ q : Sigma P.Slot,
    q.2 ∈ kept q.1 → ClassAdjacent G P.vertices (P.classOf v) q → assigned q ≠ assigned (P.classOf v)
  have hAccepted (v : V) (a : Fin (d + 1)) (h : paint v = some a) :
      conflictFree v ∧ pruned sample.2 (P.classOf v) = some a := by
    change (if conflictFree v then pruned sample.2 (P.classOf v) else none) = some a at h
    split_ifs at h with hv
    exact ⟨hv, h⟩
  have hOriginal (v : V) (a : Fin (d + 1)) (h : paint v = some a) :
      (P.classOf v).2 ∈ kept (P.classOf v).1 ∧ assigned (P.classOf v) = a := by
    have hPruned := (hAccepted v a h).2
    unfold pruned InitialRejects.prunePaint initialClassPaint at hPruned
    split_ifs at hPruned with _ hv
    exact ⟨hv, Option.some.inj hPruned⟩
  change Proper G paint ∧ ∀ v, (incomingRejects G label paint v).card < threshold
  constructor
  · intro v w a hEdge hv hw
    have hw' := hOriginal w a hw
    have hv' := hOriginal v a hv
    exact (hAccepted v a hv).1 (P.classOf w) hw'.1
      ⟨v, P.cover v, w, P.cover w, hEdge⟩ (hw'.2.trans hv'.2.symm)
  · intro v
    let hits := (InitialRejects.realizedRejects E src edgeLabel pruned sample.2).filter fun e => e.2 = v
    have hBound : hits.card < threshold := InitialRejects.rejects_after_pruning_lt
      (initialClassPaint kept color) E src Prod.snd edgeLabel threshold (by dsimp only [threshold]; positivity) sample.2 v
    refine (Finset.card_le_card_of_injOn (fun w => (w, v)) ?_ ?_).trans_lt hBound
    · intro w hw
      obtain ⟨hwNeighbor, hwColor⟩ := Finset.mem_filter.mp hw
      have hEdge := (G.mem_neighborFinset v w).mp hwNeighbor
      have hArc : (w, v) ∈ E := Finset.mem_filter.mpr ⟨by simp, hEdge.symm⟩
      have hMatch : pruned sample.2 (src (w, v)) = some (edgeLabel (w, v)) := by
        change pruned sample.2 (P.classOf w) = some (label w v)
        rw [← symmetric v w hEdge]
        exact (hAccepted w _ hwColor).2
      exact Finset.mem_filter.mpr ⟨(InitialRejects.mem_realizedRejects E src edgeLabel pruned _ _).mpr
        ⟨hArc, hMatch⟩, rfl⟩
    · intro u _ w _ h
      exact congrArg Prod.fst h

end MolloyReed.RandomClassColors.InitialClassPartition
