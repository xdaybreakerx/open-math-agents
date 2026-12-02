import DenseRoundEnvelope
import InitialTruePaintProperties

/-! Assemble the group colorings and keep the colors that are safe
across groups. The Phase 1 true colors are protected. -/

namespace MolloyReed.DenseColoring

open MolloyReed.Sparsification

section External

variable {V J C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (group : V → J) (label : V → V → C)

def externalColorSafe (paint : V → Option C) (v : V) (c : C) : Prop :=
  ∀ w, G.Adj v w → group v ≠ group w → paint w ≠ some c ∧ label w v ≠ c

noncomputable def externalNeighborFinset (v : V) : Finset V :=
  open Classical in
  (G.neighborFinset v).filter fun w => group v ≠ group w

noncomputable def externalColorList (paint : V → Option C) (v : V) : Finset C :=
  open Classical in
  (externalNeighborFinset G group v).biUnion
    fun w => insert (label w v) ((paint w).toFinset)

omit [DecidableEq V] in
theorem mem_externalColorList (paint : V → Option C) (v : V) (c : C) :
    c ∈ externalColorList G group label paint v ↔
      ∃ w, G.Adj v w ∧ group v ≠ group w ∧ (c = label w v ∨ paint w = some c) := by
  classical
  simp only [externalColorList, externalNeighborFinset, Finset.mem_biUnion, Finset.mem_filter, G.mem_neighborFinset,
    Finset.mem_insert, Option.mem_toFinset, Option.mem_def]
  constructor
  · rintro ⟨w, ⟨hw, hg⟩, hc⟩
    exact ⟨w, hw, hg, hc⟩
  · rintro ⟨w, hw, hg, hc⟩
    exact ⟨w, ⟨hw, hg⟩, hc⟩

omit [DecidableEq V] in
theorem externalColorSafe_iff_notMem_externalColorList (paint : V → Option C) (v : V) (c : C) :
    externalColorSafe G group label paint v c ↔ c ∉ externalColorList G group label paint v := by
  rw [mem_externalColorList]
  constructor
  · rintro h ⟨w, hw, hg, hc | hc⟩
    · exact (h w hw hg).2 hc.symm
    · exact (h w hw hg).1 hc
  · intro h w hw hg
    exact ⟨fun hc => h ⟨w, hw, hg, Or.inr hc⟩, fun hc => h ⟨w, hw, hg, Or.inl hc.symm⟩⟩

omit [DecidableEq V] in
theorem externalColorList_eq_of_external_eq (first second : V → Option C) (v : V)
    (h : ∀ w, G.Adj v w → group v ≠ group w → first w = second w) :
    externalColorList G group label first v = externalColorList G group label second v := by
  ext c
  simp only [mem_externalColorList]
  constructor <;> rintro ⟨w, hw, hg, hc⟩ <;> refine ⟨w, hw, hg, ?_⟩
  · rwa [← h w hw hg]
  · rwa [h w hw hg]

omit [DecidableEq V] in
open Classical in
theorem card_externalColorList_le (paint : V → Option C) (v : V) :
    (externalColorList G group label paint v).card ≤
      (externalNeighborFinset G group v).card * 2 := by
  classical
  apply Finset.card_biUnion_le_card_mul
  intro w _
  cases h : paint w with
  | none => simp
  | some c => simpa only [h, Option.toFinset_some, Finset.card_singleton] using
      Finset.card_insert_le (label w v) ({c} : Finset C)

/-- Keep the old true colors and test each newly assigned color against
all external neighbors and incident external edges. -/
noncomputable def phaseTwoTruePaint (oldTrue before after : V → Option C) (v : V) : Option C :=
  open Classical in
  if before v = none then
    (after v).filter fun c => decide (externalColorSafe G group label after v c)
  else oldTrue v

omit [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
theorem phaseTwoTruePaint_extends (oldTrue before after : V → Option C)
    (hBefore : Extends oldTrue before) :
    Extends oldTrue (phaseTwoTruePaint G group label oldTrue before after) := by
  intro v c hv
  have hMem : before v ≠ none := by rw [hBefore v c hv]; simp
  simp only [phaseTwoTruePaint, if_neg hMem, hv]

omit [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
theorem phaseTwoTruePaint_assigns (oldTrue before after : V → Option C)
    (hBefore : Extends oldTrue before) (hAfter : Extends before after) {v : V} {c : C}
    (h : phaseTwoTruePaint G group label oldTrue before after v = some c) :
    after v = some c := by
  by_cases hv : before v = none
  · rw [phaseTwoTruePaint, if_pos hv, Option.filter_eq_some_iff] at h
    exact h.1
  · rw [phaseTwoTruePaint, if_neg hv] at h
    exact hAfter v c (hBefore v c h)

omit [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
theorem externalColorSafe_of_phaseTwoTruePaint (oldTrue before after : V → Option C)
    {v : V} {c : C} (hBefore : before v = none)
    (h : phaseTwoTruePaint G group label oldTrue before after v = some c) :
    externalColorSafe G group label after v c := by
  classical
  rw [phaseTwoTruePaint, if_pos hBefore, Option.filter_eq_some_iff] at h
  exact of_decide_eq_true h.2

omit [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
theorem phaseTwoTruePaint_proper (oldTrue before after : V → Option C)
    (hBefore : Extends oldTrue before) (hAfter : Extends before after) (hProper : Proper G oldTrue)
    (hInternal : ∀ v w c, G.Adj v w → group v = group w → after v = some c → after w ≠ some c) :
    Proper G (phaseTwoTruePaint G group label oldTrue before after) := by
  intro v w c hvw hv hw
  have hv' := phaseTwoTruePaint_assigns G group label oldTrue before after hBefore hAfter hv
  have hw' := phaseTwoTruePaint_assigns G group label oldTrue before after hBefore hAfter hw
  by_cases hGroup : group v = group w
  · exact hInternal v w c hvw hGroup hv' hw'
  by_cases hNewV : before v = none
  · exact ((externalColorSafe_of_phaseTwoTruePaint G group label oldTrue before after hNewV hv)
      w hvw hGroup).1 hw'
  by_cases hNewW : before w = none
  · exact ((externalColorSafe_of_phaseTwoTruePaint G group label oldTrue before after hNewW hw)
      v hvw.symm (Ne.symm hGroup)).1 hv'
  rw [phaseTwoTruePaint, if_neg hNewV] at hv
  rw [phaseTwoTruePaint, if_neg hNewW] at hw
  exact hProper v w c hvw hv hw

/-- Every reject added by a true color in Phase 2 is internal. -/
noncomputable def phaseTwoInternalNewRejects (before after : V → Option C) (v : V) : Finset V :=
  open Classical in
  (incomingRejects G label after v).filter fun w => before w = none ∧ group w = group v

omit [DecidableEq V] in
theorem mem_phaseTwoInternalNewRejects (before after : V → Option C) (v w : V) :
    w ∈ phaseTwoInternalNewRejects G group label before after v ↔
      w ∈ incomingRejects G label after v ∧ before w = none ∧ group w = group v := by
  classical
  simp only [phaseTwoInternalNewRejects, Finset.mem_filter]

theorem incomingRejects_phaseTwoTruePaint_subset (oldTrue before after : V → Option C)
    (hBefore : Extends oldTrue before) (hAfter : Extends before after) (v : V) :
    incomingRejects G label (phaseTwoTruePaint G group label oldTrue before after) v ⊆
      incomingRejects G label before v ∪ phaseTwoInternalNewRejects G group label before after v := by
  classical
  intro w hw
  obtain ⟨hwNear, hwSafe⟩ := Finset.mem_filter.mp hw
  by_cases hwNew : before w = none
  · have hwAfter := phaseTwoTruePaint_assigns G group label oldTrue before after hBefore hAfter hwSafe
    have hCheck := externalColorSafe_of_phaseTwoTruePaint G group label oldTrue before after hwNew hwSafe
    have hGroup : group w = group v := by
      by_contra hDifferent
      exact (hCheck v ((G.mem_neighborFinset _ _).mp hwNear).symm hDifferent).2 rfl
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hwNear, hwAfter⟩, hwNew, hGroup⟩)
  · rw [phaseTwoTruePaint, if_neg hwNew] at hwSafe
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwNear, hBefore w _ hwSafe⟩)

theorem card_incomingRejects_phaseTwoTruePaint_le (oldTrue before after : V → Option C)
    (hBefore : Extends oldTrue before) (hAfter : Extends before after) (v : V) :
    (incomingRejects G label (phaseTwoTruePaint G group label oldTrue before after) v).card ≤
      (incomingRejects G label before v).card + (phaseTwoInternalNewRejects G group label before after v).card :=
  (Finset.card_le_card (incomingRejects_phaseTwoTruePaint_subset G group label oldTrue before after
    hBefore hAfter v)).trans (Finset.card_union_le _ _)

end External

end MolloyReed.DenseColoring

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

attribute [local instance] InitialClassPartition.groupDecidableEq

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

noncomputable def initialPrunedVertexPaint (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (v : V) : Option (Fin (d + 1)) :=
  P.initialClassPaintAfterRejects label gap limit F seed sample (P.classOf v)

theorem initialTruePaint_extends_to_initialPrunedVertexPaint (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) :
    Extends (P.initialTruePaint label gap limit F seed sample)
      (P.initialPrunedVertexPaint label gap limit F seed sample) := by
  intro v c h
  unfold initialTruePaint truePaintAfterInitialPruning at h
  split_ifs at h
  exact h

/-- Phase 1 reject removal also bounds the raw paint, including classes
whose colors were marked temporary because of a conflict. -/
theorem card_incomingRejects_initialPrunedVertexPaint_lt (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (hF : 0 < F)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit) (v : V) :
    (incomingRejects G label (P.initialPrunedVertexPaint label gap limit F seed sample) v).card <
      2 * (101 + F) * (20000 * F ^ 2) := by
  let arcs := InitialRejects.graphRejectArcs G
  let source : V × V → Sigma P.Slot := P.classOf ∘ Prod.fst
  let arcColor (e : V × V) := label e.1 e.2
  let threshold := 2 * (101 + F) * (20000 * F ^ 2)
  let old := initialClassPaint (classesAfterOmission seed sample.1) (P.paletteEmbedding label gap limit)
  let pruned := InitialRejects.prunePaint old arcs source Prod.snd arcColor threshold
  let atVertex := (InitialRejects.realizedRejects arcs source arcColor pruned sample.2).filter fun e => e.2 = v
  have hCount : atVertex.card < threshold := InitialRejects.rejects_after_pruning_lt old arcs source Prod.snd
    arcColor threshold (by dsimp [threshold]; positivity) sample.2 v
  refine (Finset.card_le_card_of_injOn (t := atVertex) (fun w => (w, v)) ?_ ?_).trans_lt hCount
  · intro w hw
    obtain ⟨hwNear, hwColor⟩ := Finset.mem_filter.mp hw
    have hvw := (G.mem_neighborFinset v w).mp hwNear
    have hArc : (w, v) ∈ arcs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw.symm⟩
    have hReject : pruned sample.2 (source (w, v)) = some (arcColor (w, v)) := by
      change P.initialPrunedVertexPaint label gap limit F seed sample w = some (label w v)
      rw [← symmetric v w hvw]
      exact hwColor
    exact Finset.mem_filter.mpr ⟨(InitialRejects.mem_realizedRejects arcs source arcColor pruned _ _).mpr
      ⟨hArc, hReject⟩, rfl⟩
  · intro u _ w _ h
    exact congrArg Prod.fst h

def assembledDensePaint (P : InitialClassPartition G d) (state : ∀ j, P.DenseState j) (v : V) :
    Option (Fin (d + 1)) :=
  (state (P.classOf v).1).paint (P.classOf v).2

theorem assembledDensePaint_of_class (P : InitialClassPartition G d) (state : ∀ j, P.DenseState j)
    {v : V} {j : P.Group} {slot : P.Slot j} (h : Sigma.mk j slot = P.classOf v) :
    P.assembledDensePaint state v = (state j).paint slot :=
  congrArg (fun q : Sigma P.Slot => (state q.1).paint q.2) h.symm

open Classical in
/-- The unmatched vertices in a group lie in its unmatched classes,
each of which has at most two vertices. -/
theorem card_unpainted_assembledDensePaint_le (P : InitialClassPartition G d)
    (state : ∀ j, P.DenseState j) (j : P.Group)
    (hSlots : ∀ w : P.Slot j, (state j).paint w = none → w ∈ (state j).slots) :
    ((P.block j).filter fun v => P.assembledDensePaint state v = none).card ≤ (state j).slots.card * 2 := by
  classical
  let parts (w : P.Slot j) := P.vertices ⟨j, w⟩
  have hSub : ((P.block j).filter fun v => P.assembledDensePaint state v = none) ⊆
      (state j).slots.biUnion parts := by
    intro v hv
    obtain ⟨hvBlock, hvNone⟩ := Finset.mem_filter.mp hv
    rcases hClass : P.classOf v with ⟨k, w⟩
    have hGroup := (P.memBlock j v).mp hvBlock
    rw [hClass] at hGroup
    change k = j at hGroup
    subst k
    have hNone := (P.assembledDensePaint_of_class state hClass.symm).symm.trans hvNone
    refine Finset.mem_biUnion.mpr ⟨w, hSlots w hNone, ?_⟩
    have hvCover := P.cover v
    rw [hClass] at hvCover
    exact hvCover
  exact (Finset.card_le_card hSub).trans (Finset.card_biUnion_le_card_mul _ _ _
    (fun w _ => (P.class_properties ⟨j, w⟩).1))

theorem assembledDensePaint_internal_proper (P : InitialClassPartition G d) (state : ∀ j, P.DenseState j)
    (hInjective : ∀ j (a b : P.Slot j) c, (state j).paint a = some c → (state j).paint b = some c → a = b) :
    ∀ v w c, G.Adj v w → (P.classOf v).1 = (P.classOf w).1 →
      P.assembledDensePaint state v = some c → P.assembledDensePaint state w ≠ some c := by
  intro v w c hvw hGroup hv hw
  let j := (P.classOf v).1
  have hvBlock : v ∈ P.block j := (P.memBlock j v).mpr rfl
  have hwBlock : w ∈ P.block j := (P.memBlock j w).mpr hGroup.symm
  let forward : P.InternalArc j := ⟨(v, w), hvw, hvBlock, hwBlock⟩
  let reverse : P.InternalArc j := ⟨(w, v), hvw.symm, hwBlock, hvBlock⟩
  have heV := P.internalArcSource_eq_classOf j forward
  have heW := P.internalArcSource_eq_classOf j reverse
  have hv' := (P.assembledDensePaint_of_class state heV).symm.trans hv
  have hw' := (P.assembledDensePaint_of_class state heW).symm.trans hw
  have hClass : P.classOf v = P.classOf w :=
    heV.symm.trans ((congrArg (Sigma.mk j) (hInjective j _ _ c hv' hw')).trans heW)
  exact (P.class_properties (P.classOf v)).2 ⟨v, P.cover v, w, hClass.symm ▸ P.cover w, hvw⟩

noncomputable def phaseOneInternalRejects (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) : Finset (P.InternalArc j) :=
  Finset.univ.filter fun e =>
    (P.initialDenseState label gap limit F seed sample j).paint (P.internalArcSource j e) =
      some (label e.val.2 e.val.1)

theorem card_phaseTwoInternalNewRejects_assembledDensePaint_lt (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (state : ∀ j, P.DenseState j) (threshold : ℕ)
    (hValid : ∀ j, (state j).Valid Finset.univ (P.phaseOneInternalRejects label gap limit F seed sample j)
      (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold)
    (v : V) :
    (phaseTwoInternalNewRejects G (fun v => (P.classOf v).1) label
      (P.initialPrunedVertexPaint label gap limit F seed sample) (P.assembledDensePaint state) v).card < threshold := by
  classical
  let j := (P.classOf v).1
  let before := P.initialPrunedVertexPaint label gap limit F seed sample
  let after := P.assembledDensePaint state
  let hits := phaseTwoInternalNewRejects G (fun v => (P.classOf v).1) label before after v
  let recordedAt := (state j).recorded.filter fun (e : P.InternalArc j) => e.val.2 = v
  have hSub : ∀ u ∈ hits, ∃ e ∈ recordedAt, e.val.1 = u := by
    intro u hu
    obtain ⟨huReject, huBefore, huGroup⟩ :=
      (mem_phaseTwoInternalNewRejects G (fun v => (P.classOf v).1) label before after v u).mp hu
    obtain ⟨huNear, huColor⟩ := Finset.mem_filter.mp huReject
    have hvu := (G.mem_neighborFinset v u).mp huNear
    have huBlock : u ∈ P.block j := (P.memBlock j u).mpr huGroup
    have hvBlock : v ∈ P.block j := (P.memBlock j v).mpr rfl
    let e : P.InternalArc j := ⟨(u, v), hvu.symm, huBlock, hvBlock⟩
    have heClass := P.internalArcSource_eq_classOf j e
    have heAfter : (state j).paint (P.internalArcSource j e) = some (label e.val.2 e.val.1) :=
      (P.assembledDensePaint_of_class state heClass).symm.trans huColor
    have heBefore : (P.initialDenseState label gap limit F seed sample j).paint (P.internalArcSource j e) = none :=
      (P.assembledDensePaint_of_class (P.initialDenseState label gap limit F seed sample) heClass).symm.trans huBefore
    have heReject : e ∈ (Finset.univ : Finset (P.InternalArc j)).filter
        fun e => (state j).paint (P.internalArcSource j e) = some (label e.val.2 e.val.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heAfter⟩
    have heNotOld : e ∉ P.phaseOneInternalRejects label gap limit F seed sample j := by
      intro h
      have hWas := (Finset.mem_filter.mp h).2
      rw [heBefore] at hWas
      cases hWas
    have heRecorded : e ∈ (state j).recorded := by
      have hEq : (Finset.univ.filter fun e : P.InternalArc j =>
          (state j).paint (P.internalArcSource j e) = some (label e.val.2 e.val.1)) =
          P.phaseOneInternalRejects label gap limit F seed sample j ∪ (state j).recorded :=
        (hValid j).rejects_eq
      rw [hEq] at heReject
      exact (Finset.mem_union.mp heReject).resolve_left heNotOld
    exact ⟨e, Finset.mem_filter.mpr ⟨heRecorded, rfl⟩, rfl⟩
  have hCover : Set.SurjOn (fun e : P.InternalArc j => e.val.1)
      (recordedAt : Set (P.InternalArc j)) (hits : Set V) := by
    intro u hu
    exact hSub u hu
  exact (Finset.card_le_card_of_surjOn _ hCover).trans_lt ((hValid j).recorded_lt v)

open Classical in
/-- All groups can finish their internal rounds. Their assembled true
paint is proper, extends Phase 1, and has a constant incoming reject
bound. Dense groups have only logarithmically many unmatched classes
and vertices before the external checks. -/
theorem exists_phaseTwoTruePaint (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 0 < d) (hF : 0 < F)
    (hSeed : ∀ j, P.dense j → (seed j).card = d / 5000)
    (hCap : ∀ j, P.dense j → ∀ v ∈ P.block j,
      ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
        3 * ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ)) :
    ∃ state : ∀ j, P.DenseState j,
      let before := P.initialPrunedVertexPaint label gap limit F seed sample
      let after := P.assembledDensePaint state
      let oldTrue := P.initialTruePaint label gap limit F seed sample
      let paint := phaseTwoTruePaint G (fun v => (P.classOf v).1) label oldTrue before after
      Extends oldTrue paint ∧ Proper G paint ∧
      (∀ v, (incomingRejects G label paint v).card < 2 * (101 + F) * (20000 * F ^ 2) + threshold) ∧
      (∀ j, P.dense j → (state j).slots.card <
        denseRoundStoppingSize (P.initialDenseState label gap limit F seed sample j).colors.card
          (P.block j).card threshold) ∧
      (∀ j, P.dense j → ((P.block j).filter fun v => after v = none).card <
        denseRoundStoppingSize (P.initialDenseState label gap limit F seed sample j).colors.card
          (P.block j).card threshold * 2) := by
  classical
  let initial := P.initialDenseState label gap limit F seed sample
  let before := P.initialPrunedVertexPaint label gap limit F seed sample
  let oldTrue := P.initialTruePaint label gap limit F seed sample
  have hState (j : P.Group) :
      ∃ s : P.DenseState j, s.Valid Finset.univ (P.phaseOneInternalRejects label gap limit F seed sample j)
        (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold ∧
        (∀ w c, (initial j).paint w = some c → s.paint w = some c) ∧
        (P.dense j → s.slots.card <
          denseRoundStoppingSize (initial j).colors.card (P.block j).card threshold) := by
    by_cases hDense : P.dense j
    · have hCap' (v : V) (hv : v ∈ P.block j) :
          ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
            3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) := by
        rw [hSeed j hDense]
        exact hCap j hDense v hv
      obtain ⟨s, hValid, hPaint, hSize⟩ := P.exists_denseState_from_initial_below_logarithmic_cutoff
        label gap limit F seed sample j threshold proper symmetric hThreshold hd (hSeed j hDense) hCap'
      exact ⟨s, hValid, hPaint, fun _ => hValid.card_eq ▸ hSize⟩
    · exact ⟨initial j, P.initialDenseState_valid label gap limit F seed sample j threshold (by omega),
        fun _ _ h => h, fun h => (hDense h).elim⟩
  choose state hValid hPaint hSize using hState
  let after := P.assembledDensePaint state
  let groups := fun v => (P.classOf v).1
  have hBefore : Extends oldTrue before := P.initialTruePaint_extends_to_initialPrunedVertexPaint label gap limit F seed sample
  have hAfter : Extends before after := fun v c h => hPaint (P.classOf v).1 (P.classOf v).2 c h
  have hProper : Proper G oldTrue :=
    (P.initialTruePaint_proper_and_bounded label gap limit F hF symmetric seed sample).1
  have hInternal := P.assembledDensePaint_internal_proper state (fun j _ _ _ h h' => (hValid j).injective h h')
  refine ⟨state, phaseTwoTruePaint_extends G groups label oldTrue before after hBefore,
    phaseTwoTruePaint_proper G groups label oldTrue before after hBefore hAfter hProper hInternal, ?_, hSize, ?_⟩
  · intro v
    exact (card_incomingRejects_phaseTwoTruePaint_le G groups label oldTrue before after hBefore hAfter v).trans_lt
      (Nat.add_lt_add
        (P.card_incomingRejects_initialPrunedVertexPaint_lt label gap limit F hF symmetric seed sample v)
        (P.card_phaseTwoInternalNewRejects_assembledDensePaint_lt label gap limit F seed sample state threshold hValid v))
  · intro j hj
    have hUnpainted := P.card_unpainted_assembledDensePaint_le state j
      (fun w => (hValid j).uncolored w |>.mp)
    exact hUnpainted.trans_lt (Nat.mul_lt_mul_of_pos_right (hSize j hj) (by decide))

end MolloyReed.RandomClassColors.InitialClassPartition
