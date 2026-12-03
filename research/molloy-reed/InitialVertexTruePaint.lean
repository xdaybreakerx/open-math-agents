import InitialExternalColorLoad

/-! Test Phase 1 conflicts at each vertex, as in the temporary-color count
in Section 4 of Molloy and Reed's total-coloring proof. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

/-- The initial assignment with the sampled omissions, before reject removal. -/
def initialUnprunedVertexPaint (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (v : V) : Option (Fin (d + 1)) :=
  initialClassPaint (classesAfterOmission seed sample.1) (P.paletteEmbedding label gap limit)
    sample.2 (P.classOf v)

theorem initialPrunedVertexPaint_extends_to_unpruned (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit) :
    Extends (P.initialPrunedVertexPaint label gap limit F seed sample)
      (P.initialUnprunedVertexPaint label gap limit seed sample) := by
  intro v c h
  unfold initialPrunedVertexPaint initialClassPaintAfterRejects at h
  split_ifs at h
  exact h

theorem assignedClassColor_of_initialUnprunedVertexPaint (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) {v : V} {c : Fin (d + 1)}
    (h : P.initialUnprunedVertexPaint label gap limit seed sample v = some c) :
    (P.classOf v).2 ∈ classesAfterOmission seed sample.1 (P.classOf v).1 ∧
      assignedClassColor (P.paletteEmbedding label gap limit) sample.2 (P.classOf v) = c := by
  unfold initialUnprunedVertexPaint initialClassPaint at h
  split_ifs at h with hKept
  exact ⟨hKept, Option.some.inj h⟩

/-- Keep a retained Phase 1 color when the vertex has no conflict of its own. -/
noncomputable def initialVertexTruePaint (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit) (v : V) :
    Option (Fin (d + 1)) :=
  open Classical in
  (P.initialPrunedVertexPaint label gap limit F seed sample v).filter fun c =>
    decide (∀ w, G.Adj v w → (P.classOf v).1 ≠ (P.classOf w).1 →
      P.initialUnprunedVertexPaint label gap limit seed sample w ≠ some c)

theorem initialVertexTruePaint_extends_to_pruned (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit) :
    Extends (P.initialVertexTruePaint label gap limit F seed sample)
      (P.initialPrunedVertexPaint label gap limit F seed sample) := by
  intro v c h
  rw [initialVertexTruePaint, Option.filter_eq_some_iff] at h
  exact h.1

/-- Every previously certified true color survives the vertex-by-vertex test. -/
theorem initialTruePaint_extends_to_initialVertexTruePaint (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit) :
    Extends (P.initialTruePaint label gap limit F seed sample)
      (P.initialVertexTruePaint label gap limit F seed sample) := by
  classical
  intro v c hv
  have hPruned := P.initialTruePaint_extends_to_initialPrunedVertexPaint label gap limit F seed sample v c hv
  have hColor := P.assignedClassColor_of_initialTruePaint label gap limit F seed sample v hv
  rw [initialVertexTruePaint, Option.filter_eq_some_iff]
  refine ⟨hPruned, decide_eq_true fun w hAdj _ hw => ?_⟩
  have ⟨hKept, hwColor⟩ := P.assignedClassColor_of_initialUnprunedVertexPaint label gap limit seed sample hw
  unfold initialTruePaint truePaintAfterInitialPruning at hv
  split_ifs at hv with hSafe
  exact hSafe (P.classOf w) hKept ⟨v, P.cover v, w, P.cover w, hAdj⟩ (hwColor.trans hColor.symm)

/-- The vertex-by-vertex Phase 1 coloring is proper and inherits the
incoming reject bound of the pruned assignment. -/
theorem initialVertexTruePaint_proper_and_bounded (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (hF : 0 < F)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit) :
    let paint := P.initialVertexTruePaint label gap limit F seed sample
    Proper G paint ∧ ∀ v, (incomingRejects G label paint v).card < 2 * (101 + F) * (20000 * F ^ 2) := by
  classical
  let initial := P.initialDenseState label gap limit F seed sample
  let before := P.initialPrunedVertexPaint label gap limit F seed sample
  let paint := P.initialVertexTruePaint label gap limit F seed sample
  have hBefore := P.initialVertexTruePaint_extends_to_pruned label gap limit F seed sample
  have hUnpruned := P.initialPrunedVertexPaint_extends_to_unpruned label gap limit F seed sample
  have hInternal := P.assembledDensePaint_internal_proper initial
    (fun j _ _ _ h h' =>
      (P.initialDenseState_valid label gap limit F seed sample j 1 (by decide)).injective h h')
  constructor
  · intro v w c hAdj hv hw
    have hPrunedV := hBefore v c hv
    have hPrunedW := hBefore w c hw
    by_cases hSame : (P.classOf v).1 = (P.classOf w).1
    · exact hInternal v w c hAdj hSame hPrunedV hPrunedW
    · rw [initialVertexTruePaint, Option.filter_eq_some_iff] at hv
      exact (of_decide_eq_true hv.2) w hAdj hSame (hUnpruned w c hPrunedW)
  · intro v
    refine (Finset.card_le_card (t := incomingRejects G label before v) ?_).trans_lt
      (P.card_incomingRejects_initialPrunedVertexPaint_lt label gap limit F hF symmetric seed sample v)
    intro w hw
    obtain ⟨hAdj, hColor⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hAdj, hBefore w _ hColor⟩

/-- Temporary vertices at a cutoff conflict with a raw external assignment at
that vertex. In particular, the conflict does not need to be tested at its classmate. -/
theorem exists_external_raw_conflict_of_initialVertexTemporary (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit) (v : V)
    (hPruned : P.initialPrunedVertexPaint label gap limit F seed sample v ≠ none)
    (hTemporary : P.initialVertexTruePaint label gap limit F seed sample v = none) :
    ∃ w, G.Adj v w ∧ (P.classOf v).1 ≠ (P.classOf w).1 ∧
      assignedClassColor (P.paletteEmbedding label gap limit) sample.2 (P.classOf v) =
        assignedClassColor (P.paletteEmbedding label gap limit) sample.2 (P.classOf w) := by
  classical
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists.mp hPruned
  have hV := (P.assignedClassColor_of_initialUnprunedVertexPaint label gap limit seed sample
    (P.initialPrunedVertexPaint_extends_to_unpruned label gap limit F seed sample v c hc.symm)).2
  by_contra! hNo
  have hSafe (w : V) (hAdj : G.Adj v w) (hDiff : (P.classOf v).1 ≠ (P.classOf w).1) :
      P.initialUnprunedVertexPaint label gap limit seed sample w ≠ some c := by
    intro hw
    exact hNo w hAdj hDiff (hV.trans
      (P.assignedClassColor_of_initialUnprunedVertexPaint label gap limit seed sample hw).2.symm)
  have hTrue : P.initialVertexTruePaint label gap limit F seed sample v = some c := by
    rw [initialVertexTruePaint, Option.filter_eq_some_iff]
    exact ⟨hc.symm, decide_eq_true hSafe⟩
  rw [hTrue] at hTemporary
  cases hTemporary

end MolloyReed.RandomClassColors.InitialClassPartition
