import InitialUncoloredClasses
import SparsificationRounds
import Mathlib.Logic.Function.DependsOn

/-! Locality of the Phase 1 true colors in the independent group
assignments. A reject test follows at most two edges from a member of
the class whose color is tested. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem edist_le_add_of_bounds {u v w : V} {a b : ℕ}
    (hu : G.edist u v ≤ (a : ℕ∞)) (hw : G.edist v w ≤ (b : ℕ∞)) :
    G.edist u w ≤ ((a + b : ℕ) : ℕ∞) := by
  rw [Nat.cast_add]
  exact G.edist_triangle.trans (add_le_add hu hw)

private theorem initialClassPaint_eq_of_group_agree (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (left right : P.InitialSample label gap limit) (q : Sigma P.Slot)
    (hPerm : left.1 q.1 = right.1 q.1) (hColor : left.2 q.1 = right.2 q.1) :
    initialClassPaint (classesAfterOmission seed left.1) (P.paletteEmbedding label gap limit) left.2 q =
      initialClassPaint (classesAfterOmission seed right.1) (P.paletteEmbedding label gap limit) right.2 q := by
  simp only [initialClassPaint, classesAfterOmission, assignedClassColor, hPerm, hColor]
  by_cases h : q.2 ∈ Finset.univ \ (seed q.1).map (right.1 q.1)
  · simp only [if_pos h]
    exact (if_pos h).symm
  · simp only [if_neg h]
    exact (if_neg h).symm

set_option maxHeartbeats 1200000 in
/-- The reject-removal decisions for an entire group are determined by
the groups met within distance four of any member. -/
theorem prunedByInitialRejects_mem_iff_of_agree (P : InitialClassPartition G d)
    (large : 10000 ≤ d) (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (v : V) (left right : P.InitialSample label gap limit)
    (agree : ∀ u, G.edist v u ≤ 4 →
      left.1 (P.classOf u).1 = right.1 (P.classOf u).1 ∧
        left.2 (P.classOf u).1 = right.2 (P.classOf u).1)
    (q : Sigma P.Slot) (sameGroup : q.1 = (P.classOf v).1) :
    q ∈ P.prunedByInitialRejects label gap limit F seed left ↔
      q ∈ P.prunedByInitialRejects label gap limit F seed right := by
  classical
  let color := P.paletteEmbedding label gap limit
  let kept (s : P.InitialSample label gap limit) := classesAfterOmission seed s.1
  let paint (s : P.InitialSample label gap limit) := initialClassPaint (kept s) color s.2
  let E := InitialRejects.graphRejectArcs G
  let src : V × V → Sigma P.Slot := P.classOf ∘ Prod.fst
  let edgeLabel (e : V × V) := label e.1 e.2
  let threshold := 2 * (101 + F) * (20000 * F ^ 2)
  let hits (s : P.InitialSample label gap limit) :=
    InitialRejects.realizedRejects E src edgeLabel paint s
  let incoming (s : P.InitialSample label gap limit) (w : V) := (hits s).filter fun e => e.2 = w
  have hOwn (u : V) (hu : P.classOf u = q) : G.edist v u ≤ 2 :=
    P.edist_le_two_of_same_group large (sameGroup.symm.trans (congrArg Sigma.fst hu).symm)
  have hNear (u : V) (hu : G.edist v u ≤ 4) :
      paint left (P.classOf u) = paint right (P.classOf u) :=
    P.initialClassPaint_eq_of_group_agree label gap limit seed left right _ (agree u hu).1 (agree u hu).2
  have hQ : paint left q = paint right q := by
    have h := agree v (by simp)
    rw [← sameGroup] at h
    exact P.initialClassPaint_eq_of_group_agree label gap limit seed left right q h.1 h.2
  have hAdjacent (e : V × V) (he : e ∈ E) : G.Adj e.1 e.2 := (Finset.mem_filter.mp he).2
  have hTarget (e : V × V) (he : e ∈ E) (hc : src e = q) : G.edist v e.2 ≤ 3 := by
    exact edist_le_add_of_bounds (a := 2) (b := 1) (hOwn e.1 hc)
      (G.edist_eq_one_iff_adj.mpr (hAdjacent e he)).le
  have hIncoming (w : V) (hw : G.edist v w ≤ 3) : incoming left w = incoming right w := by
    ext e
    simp only [incoming, Finset.mem_filter, hits, InitialRejects.mem_realizedRejects]
    by_cases he : e ∈ E
    · by_cases hEnd : e.2 = w
      · have hDist : G.edist v e.1 ≤ 4 :=
          edist_le_add_of_bounds (a := 3) (b := 1) hw
            (G.edist_eq_one_iff_adj.mpr (hEnd ▸ (hAdjacent e he).symm)).le
        simp only [src, Function.comp_apply, hNear e.1 hDist]
      · simp [hEnd]
    · simp [he]
  change q ∈ InitialRejects.prunedClasses paint E src Prod.snd edgeLabel threshold left ↔
    q ∈ InitialRejects.prunedClasses paint E src Prod.snd edgeLabel threshold right
  simp only [InitialRejects.prunedClasses, Finset.mem_image, Finset.mem_filter, InitialRejects.mem_realizedRejects]
  constructor
  · rintro ⟨e, ⟨⟨he, hColor⟩, hLimit⟩, hc⟩
    have hPaint : paint left (src e) = paint right (src e) := by rw [hc]; exact hQ
    have hCount := congrArg Finset.card (hIncoming e.2 (hTarget e he hc))
    exact ⟨e, ⟨⟨he, hPaint.symm.trans hColor⟩, hCount ▸ hLimit⟩, hc⟩
  · rintro ⟨e, ⟨⟨he, hColor⟩, hLimit⟩, hc⟩
    have hPaint : paint left (src e) = paint right (src e) := by rw [hc]; exact hQ
    have hCount := congrArg Finset.card (hIncoming e.2 (hTarget e he hc))
    exact ⟨e, ⟨⟨he, hPaint.trans hColor⟩, hCount.symm ▸ hLimit⟩, hc⟩

set_option maxHeartbeats 1200000 in
/-- A true-color decision at a vertex is determined by the groups
met within distance four of that vertex. -/
theorem initialTruePaint_eq_of_agree (P : InitialClassPartition G d)
    (large : 10000 ≤ d) (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (v : V) (left right : P.InitialSample label gap limit)
    (agree : ∀ u, G.edist v u ≤ 4 →
      left.1 (P.classOf u).1 = right.1 (P.classOf u).1 ∧
        left.2 (P.classOf u).1 = right.2 (P.classOf u).1) :
    P.initialTruePaint label gap limit F seed left v = P.initialTruePaint label gap limit F seed right v := by
  classical
  let q := P.classOf v
  let color := P.paletteEmbedding label gap limit
  let kept (s : P.InitialSample label gap limit) := classesAfterOmission seed s.1
  let paint (s : P.InitialSample label gap limit) := initialClassPaint (kept s) color s.2
  let assigned (s : P.InitialSample label gap limit) := assignedClassColor color s.2
  let E := InitialRejects.graphRejectArcs G
  let src : V × V → Sigma P.Slot := P.classOf ∘ Prod.fst
  let edgeLabel (e : V × V) := label e.1 e.2
  let threshold := 2 * (101 + F) * (20000 * F ^ 2)
  let check (s : P.InitialSample label gap limit) :=
    ∀ p : Sigma P.Slot, p.2 ∈ kept s p.1 → ClassAdjacent G P.vertices q p → assigned s p ≠ assigned s q
  have hOwn : ∀ u, P.classOf u = q → G.edist v u ≤ 2 := by
    intro u hu
    exact P.edist_le_two_of_same_group large (congrArg Sigma.fst hu.symm)
  have hQ : paint left q = paint right q := by
    have h := agree v (by simp)
    exact P.initialClassPaint_eq_of_group_agree label gap limit seed left right q h.1 h.2
  have hAssigned (u : V) (hu : G.edist v u ≤ 4) :
      assigned left (P.classOf u) = assigned right (P.classOf u) := by
    simp only [assigned, assignedClassColor, (agree u hu).2]
  have hAssignedQ : assigned left q = assigned right q := hAssigned v (by simp)
  have hPruned :
      q ∈ InitialRejects.prunedClasses paint E src Prod.snd edgeLabel threshold left ↔
        q ∈ InitialRejects.prunedClasses paint E src Prod.snd edgeLabel threshold right :=
    P.prunedByInitialRejects_mem_iff_of_agree large label gap limit F seed v left right agree q rfl
  have hConflict (p : Sigma P.Slot) (hAdj : ClassAdjacent G P.vertices q p) :
      kept left p.1 = kept right p.1 ∧ assigned left p = assigned right p := by
    obtain ⟨u, hu, w, hw, huw⟩ := hAdj
    have hU : P.classOf u = q := P.belongs q u hu
    have hW : P.classOf w = p := P.belongs p w hw
    have hDist : G.edist v w ≤ 4 :=
      (edist_le_add_of_bounds (a := 2) (b := 1) (hOwn u hU) (G.edist_eq_one_iff_adj.mpr huw).le).trans
        (by decide)
    have hPerm := (agree w hDist).1
    rw [hW] at hPerm
    exact ⟨by simp only [kept, classesAfterOmission, hPerm], hW ▸ hAssigned w hDist⟩
  have hCheck : check left ↔ check right := by
    constructor
    · intro h p hp hAdj
      obtain ⟨hKept, hColor⟩ := hConflict p hAdj
      rw [← hColor, ← hAssignedQ]
      exact h p (hKept.symm ▸ hp) hAdj
    · intro h p hp hAdj
      obtain ⟨hKept, hColor⟩ := hConflict p hAdj
      rw [hColor, hAssignedQ]
      exact h p (hKept ▸ hp) hAdj
  unfold initialTruePaint truePaintAfterInitialPruning
  change (if check left then InitialRejects.prunePaint paint E src Prod.snd edgeLabel
    threshold left q else none) =
    (if check right then InitialRejects.prunePaint paint E src Prod.snd edgeLabel
      threshold right q else none)
  by_cases h : check left
  · rw [if_pos h, if_pos (hCheck.mp h)]
    simp only [InitialRejects.prunePaint, hPruned, hQ]
  · rw [if_neg h, if_neg (fun hr => h (hCheck.mpr hr))]

open MolloyReed.Sparsification

/-- Group coordinates that can affect the Phase 1 events at a vertex. -/
noncomputable def initialEventGroups (P : InitialClassPartition G d) (x : V) : Finset P.Group :=
  (closedBall G 5 x).image fun u => (P.classOf u).1

/-- An eligible vertex has fewer than the required number of repeated
true colors in its neighborhood. -/
def badRepeatedColors (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (required : ℕ) (x : V) :
    Set (∀ j, P.GroupSample label gap limit j) :=
  {s | P.needsRepeatedColors x ∧ (InitialRejects.repeatedColorsIn
    (P.initialTruePaint label gap limit F seed (P.groupSampleEquiv label gap limit s))
      (G.neighborFinset x) Finset.univ).card < required}

theorem badRepeatedColors_dependsOn (P : InitialClassPartition G d) (large : 10000 ≤ d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (required : ℕ) (x : V) :
    DependsOn (fun s => s ∈ P.badRepeatedColors label gap limit F seed required x)
      (P.initialEventGroups x : Set P.Group) := by
  classical
  intro left right agree
  let leftPaint := P.initialTruePaint label gap limit F seed (P.groupSampleEquiv label gap limit left)
  let rightPaint := P.initialTruePaint label gap limit F seed (P.groupSampleEquiv label gap limit right)
  have hAt (v : V) (hv : v ∈ G.neighborFinset x) : leftPaint v = rightPaint v := by
    apply P.initialTruePaint_eq_of_agree large
    intro u hu
    have hx : G.edist x v ≤ 1 := (G.edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x v).mp hv)).le
    have hDist : G.edist x u ≤ 5 := edist_le_add_of_bounds (a := 1) (b := 4) hx hu
    have hMem : (P.classOf u).1 ∈ P.initialEventGroups x :=
      Finset.mem_image_of_mem _ ((mem_closedBall G).mpr hDist)
    have hEq := agree (P.classOf u).1 hMem
    exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  have hColors : InitialRejects.repeatedColorsIn leftPaint (G.neighborFinset x) (Finset.univ : Finset (Fin (d + 1))) =
      InitialRejects.repeatedColorsIn rightPaint (G.neighborFinset x) Finset.univ := by
    ext a
    simp only [InitialRejects.repeatedColorsIn, Finset.mem_filter]
    constructor
    · rintro ⟨ha, u, hu, v, hv, hNe, hU, hV⟩
      exact ⟨ha, u, hu, v, hv, hNe, (hAt u hu).symm.trans hU, (hAt v hv).symm.trans hV⟩
    · rintro ⟨ha, u, hu, v, hv, hNe, hU, hV⟩
      exact ⟨ha, u, hu, v, hv, hNe, (hAt u hu).trans hU, (hAt v hv).trans hV⟩
  change (P.needsRepeatedColors x ∧ (InitialRejects.repeatedColorsIn leftPaint
    (G.neighborFinset x) Finset.univ).card < required) =
    (P.needsRepeatedColors x ∧ (InitialRejects.repeatedColorsIn rightPaint
    (G.neighborFinset x) Finset.univ).card < required)
  rw [hColors]

/-- Radius-five supports can share a group only if the neighborhood
centers are within distance twelve. -/
theorem initialEventGroups_disjoint (P : InitialClassPartition G d) (large : 10000 ≤ d)
    {x y : V} (far : 12 < G.edist x y) :
    Disjoint (P.initialEventGroups x) (P.initialEventGroups y) := by
  refine Finset.disjoint_left.mpr ?_
  intro j hjx hjy
  obtain ⟨u, hu, huj⟩ := Finset.mem_image.mp hjx
  obtain ⟨v, hv, hvj⟩ := Finset.mem_image.mp hjy
  have hUV := P.edist_le_two_of_same_group large (huj.trans hvj.symm)
  have hVy : G.edist v y ≤ 5 := by rw [G.edist_comm]; exact (mem_closedBall G).mp hv
  exact far.not_ge (edist_le_add_of_bounds (a := 7) (b := 5)
    (edist_le_add_of_bounds (a := 5) (b := 2) ((mem_closedBall G).mp hu) hUV) hVy)

/-- A dense group lost at least `n` classes beyond its initial omissions. -/
def badUncoloredGroup (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (n : ℕ) (x : V) :
    Set (∀ j, P.GroupSample label gap limit j) :=
  let j := (P.classOf x).1
  {s | P.dense j ∧ (seed j).card + n ≤
    (P.uncoloredGroupClasses label gap limit F seed (P.groupSampleEquiv label gap limit s) j).card}

theorem badUncoloredGroup_dependsOn (P : InitialClassPartition G d) (large : 10000 ≤ d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (n : ℕ) (x : V) :
    DependsOn (fun s => s ∈ P.badUncoloredGroup label gap limit F seed n x)
      (P.initialEventGroups x : Set P.Group) := by
  classical
  intro left right agree
  let j := (P.classOf x).1
  let e := P.groupSampleEquiv label gap limit
  have hAgree (u : V) (hu : G.edist x u ≤ 4) :
      (e left).1 (P.classOf u).1 = (e right).1 (P.classOf u).1 ∧
        (e left).2 (P.classOf u).1 = (e right).2 (P.classOf u).1 := by
    have hGroup : (P.classOf u).1 ∈ P.initialEventGroups x :=
      Finset.mem_image_of_mem _ ((mem_closedBall G).mpr (hu.trans (by decide)))
    have h := agree (P.classOf u).1 hGroup
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hKept : classesAfterOmission seed (e left).1 j = classesAfterOmission seed (e right).1 j := by
    have hPerm : (e left).1 j = (e right).1 j := (hAgree x (by simp)).1
    simp only [classesAfterOmission, hPerm]
  have hClasses : P.uncoloredGroupClasses label gap limit F seed (e left) j =
      P.uncoloredGroupClasses label gap limit F seed (e right) j := by
    ext w
    have hPruned := P.prunedByInitialRejects_mem_iff_of_agree large label gap limit F seed x
      (e left) (e right) hAgree ⟨j, w⟩ rfl
    simp only [uncoloredGroupClasses, Finset.mem_union, mem_priorInGroup, hKept, hPruned]
  change (P.dense j ∧ (seed j).card + n ≤ (P.uncoloredGroupClasses label gap limit F seed (e left) j).card) =
    (P.dense j ∧ (seed j).card + n ≤ (P.uncoloredGroupClasses label gap limit F seed (e right) j).card)
  rw [hClasses]

end MolloyReed.RandomClassColors.InitialClassPartition
