import PhaseThreeDonorSelection

/-! Bounds on the number of proposals incompatible with a single kernel swap. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

private abbrev SwapProposal (targets : Finset V) := targets × V

private def swapProposals {targets : Finset V} (lists : targets → Finset V) :
    Finset (SwapProposal targets) :=
  Finset.univ.filter fun p => p.2 ∈ lists p.1

private theorem mem_swapProposals {targets : Finset V} {lists : targets → Finset V}
    {p : SwapProposal targets} : p ∈ swapProposals lists ↔ p.2 ∈ lists p.1 := by
  simp [swapProposals]

private def proposalAssignments (raw : V → Fin (d + 1)) {targets : Finset V}
    (p : SwapProposal targets) :=
  kernelSwapAssignments raw (fun _ => p.2) p.1.val

omit [Fintype V] in
private theorem mem_proposalAssignments {raw : V → Fin (d + 1)} {targets : Finset V}
    {p : SwapProposal targets} {q : V × Fin (d + 1)} :
    q ∈ proposalAssignments raw p ↔ q = (p.1.val, raw p.2) ∨ q = (p.2, raw p.1.val) := by
  simp [proposalAssignments, kernelSwapAssignments]

open scoped Classical in
private theorem card_proposals_clashing_at_le (P : InitialClassPartition G d)
    (full : ∀ j, P.Slot j ↪ Fin (d + 1)) {targets : Finset V} (lists : targets → Finset V)
    (hGroup : ∀ t : targets, ∀ w ∈ lists t, (P.classOf w).1 = (P.classOf t.val).1)
    (hTargetSingle : ∀ t : targets, P.vertices (P.classOf t.val) = {t.val})
    (hDonorSingle : ∀ t : targets, ∀ w ∈ lists t, P.vertices (P.classOf w) = {w})
    (q : V × Fin (d + 1)) :
    ((swapProposals lists).filter fun p =>
      ∃ r ∈ proposalAssignments (P.classAssignmentVertexColor full) p,
        G.Adj q.1 r.1 ∧ (P.classOf q.1).1 ≠ (P.classOf r.1).1 ∧ q.2 = r.2).card ≤
      2 * outsideDegree G (P.block (P.classOf q.1).1) q.1 := by
  classical
  let raw := P.classAssignmentVertexColor full
  let outside := G.neighborFinset q.1 \ P.block (P.classOf q.1).1
  let targetClashes := (swapProposals lists).filter fun p =>
    p.1.val ∈ outside ∧ raw p.2 = q.2
  let donorClashes := (swapProposals lists).filter fun p =>
    p.2 ∈ outside ∧ raw p.1.val = q.2
  have hTargetCount : targetClashes.card ≤ outside.card := by
    refine Finset.card_le_card_of_injOn (fun p : SwapProposal targets => p.1.val) ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.1
    · intro p hp p' hp' hSame
      have hT : p.1 = p'.1 := Subtype.ext hSame
      obtain ⟨hpList, _, hpColor⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp'List, _, hp'Color⟩ := Finset.mem_filter.mp hp'
      have hGroups := (hGroup p.1 p.2 (mem_swapProposals.mp hpList)).trans
        ((congrArg (fun t : targets => (P.classOf t.val).1) hT).trans
          (hGroup p'.1 p'.2 (mem_swapProposals.mp hp'List)).symm)
      exact Prod.ext hT (P.classAssignmentVertexColor_inj_of_singleton full
        (hDonorSingle p.1 p.2 (mem_swapProposals.mp hpList)) hGroups (hpColor.trans hp'Color.symm))
  have hDonorCount : donorClashes.card ≤ outside.card := by
    refine Finset.card_le_card_of_injOn (fun p : SwapProposal targets => p.2) ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.1
    · intro p hp p' hp' hSame
      obtain ⟨hpList, _, hpColor⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp'List, _, hp'Color⟩ := Finset.mem_filter.mp hp'
      have hGroups := (hGroup p.1 p.2 (mem_swapProposals.mp hpList)).symm.trans
        ((congrArg (fun v => (P.classOf v).1) hSame).trans
          (hGroup p'.1 p'.2 (mem_swapProposals.mp hp'List)))
      exact Prod.ext (Subtype.ext (P.classAssignmentVertexColor_inj_of_singleton full
        (hTargetSingle p.1) hGroups (hpColor.trans hp'Color.symm))) hSame
  have hOutside {w : V} (hAdj : G.Adj q.1 w) (hDiff : (P.classOf q.1).1 ≠ (P.classOf w).1) :
      w ∈ outside :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset q.1 w).mpr hAdj,
      fun hw => hDiff ((P.memBlock _ _).mp hw).symm⟩
  calc
    _ ≤ (targetClashes ∪ donorClashes).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpList, r, hr, hAdj, hDiff, hColor⟩ := Finset.mem_filter.mp hp
      rcases mem_proposalAssignments.mp hr with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpList, hOutside hAdj hDiff, hColor.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpList, hOutside hAdj hDiff, hColor.symm⟩)
    _ ≤ targetClashes.card + donorClashes.card := Finset.card_union_le _ _
    _ ≤ outside.card + outside.card := Nat.add_le_add hTargetCount hDonorCount
    _ = _ := (two_mul outside.card).symm

open scoped Classical in
private theorem card_proposals_rejecting_at_le (P : InitialClassPartition G d)
    (full : ∀ j, P.Slot j ↪ Fin (d + 1)) {targets : Finset V} (lists : targets → Finset V)
    (hGroup : ∀ t : targets, ∀ w ∈ lists t, (P.classOf w).1 = (P.classOf t.val).1)
    (hDonorSingle : ∀ t : targets, ∀ w ∈ lists t, P.vertices (P.classOf w) = {w})
    (label : V → V → Fin (d + 1))
    (hProperLabel : ∀ u, Set.InjOn (label u) (G.neighborSet u))
    (u : V)
    (hInternal : ∀ p ∈ swapProposals lists, ∀ r ∈ proposalAssignments (P.classAssignmentVertexColor full) p,
      G.Adj u r.1 → r.2 = label u r.1 → (P.classOf p.1.val).1 = (P.classOf u).1) :
    ((swapProposals lists).filter fun p =>
      ∃ r ∈ proposalAssignments (P.classAssignmentVertexColor full) p,
        G.Adj u r.1 ∧ r.2 = label u r.1).card ≤ 2 * (P.block (P.classOf u).1 ∩ targets).card := by
  classical
  let raw := P.classAssignmentVertexColor full
  let groupTargets := P.block (P.classOf u).1 ∩ targets
  let targetRejects := (swapProposals lists).filter fun p =>
    G.Adj u p.1.val ∧ raw p.2 = label u p.1.val
  let donorRejects := (swapProposals lists).filter fun p =>
    G.Adj u p.2 ∧ raw p.1.val = label u p.2
  have hInGroup (p : SwapProposal targets) (hp : p ∈ swapProposals lists)
      (r : V × Fin (d + 1)) (hr : r ∈ proposalAssignments raw p)
      (hAdj : G.Adj u r.1) (hColor : r.2 = label u r.1) : p.1.val ∈ groupTargets :=
    Finset.mem_inter.mpr ⟨(P.memBlock _ _).mpr (hInternal p hp r hr hAdj hColor), p.1.property⟩
  have hTargetCount : targetRejects.card ≤ groupTargets.card := by
    refine Finset.card_le_card_of_injOn (fun p : SwapProposal targets => p.1.val) ?_ ?_
    · intro p hp
      obtain ⟨hpList, hAdj, hColor⟩ := Finset.mem_filter.mp hp
      exact hInGroup p hpList (p.1.val, raw p.2) (mem_proposalAssignments.mpr (Or.inl rfl)) hAdj hColor
    · intro p hp p' hp' hSame
      have hT : p.1 = p'.1 := Subtype.ext hSame
      obtain ⟨hpList, _, hpColor⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp'List, _, hp'Color⟩ := Finset.mem_filter.mp hp'
      have hGroups := (hGroup p.1 p.2 (mem_swapProposals.mp hpList)).trans
        ((congrArg (fun t : targets => (P.classOf t.val).1) hT).trans
          (hGroup p'.1 p'.2 (mem_swapProposals.mp hp'List)).symm)
      have hColors := hpColor.trans ((congrArg (label u) hSame).trans hp'Color.symm)
      exact Prod.ext hT (P.classAssignmentVertexColor_inj_of_singleton full
        (hDonorSingle p.1 p.2 (mem_swapProposals.mp hpList)) hGroups hColors)
  have hDonorCount : donorRejects.card ≤ groupTargets.card := by
    refine Finset.card_le_card_of_injOn (fun p : SwapProposal targets => p.1.val) ?_ ?_
    · intro p hp
      obtain ⟨hpList, hAdj, hColor⟩ := Finset.mem_filter.mp hp
      exact hInGroup p hpList (p.2, raw p.1.val) (mem_proposalAssignments.mpr (Or.inr rfl)) hAdj hColor
    · intro p hp p' hp' hSame
      obtain ⟨_, hpAdj, hpColor⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hp'Adj, hp'Color⟩ := Finset.mem_filter.mp hp'
      exact Prod.ext (Subtype.ext hSame) (hProperLabel u hpAdj hp'Adj
        (hpColor.symm.trans ((congrArg raw hSame).trans hp'Color)))
  calc
    _ ≤ (targetRejects ∪ donorRejects).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpList, r, hr, hAdj, hColor⟩ := Finset.mem_filter.mp hp
      rcases mem_proposalAssignments.mp hr with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpList, hAdj, hColor⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpList, hAdj, hColor⟩)
    _ ≤ targetRejects.card + donorRejects.card := Finset.card_union_le _ _
    _ ≤ groupTargets.card + groupTargets.card := Nat.add_le_add hTargetCount hDonorCount
    _ = _ := (two_mul groupTargets.card).symm

open scoped Classical in
private theorem card_proposals_sharing_reject_le (P : InitialClassPartition G d)
    (full : ∀ j, P.Slot j ↪ Fin (d + 1)) {targets : Finset V} (lists : targets → Finset V)
    (hGroup : ∀ t : targets, ∀ w ∈ lists t, (P.classOf w).1 = (P.classOf t.val).1)
    (hDonorSingle : ∀ t : targets, ∀ w ∈ lists t, P.vertices (P.classOf w) = {w})
    (label : V → V → Fin (d + 1))
    (hProperLabel : ∀ u, Set.InjOn (label u) (G.neighborSet u))
    (hSymm : ∀ u v, G.Adj u v → label u v = label v u)
    (hInternal : ∀ u, ∀ p ∈ swapProposals lists, ∀ r ∈ proposalAssignments (P.classAssignmentVertexColor full) p,
      G.Adj u r.1 → r.2 = label u r.1 → (P.classOf p.1.val).1 = (P.classOf u).1)
    (perBlock : ℕ) (hPerBlock : ∀ j, (P.block j ∩ targets).card ≤ perBlock)
    (q : V × Fin (d + 1)) :
    ((swapProposals lists).filter fun p =>
      ∃ r ∈ proposalAssignments (P.classAssignmentVertexColor full) p,
        ∃ u, G.Adj u q.1 ∧ G.Adj u r.1 ∧ q.2 = label u q.1 ∧ r.2 = label u r.1).card ≤
      2 * perBlock := by
  classical
  by_cases hCenter : ∃ u, G.Adj u q.1 ∧ q.2 = label u q.1
  · obtain ⟨u, hAdj, hColor⟩ := hCenter
    refine (Finset.card_le_card (t := (swapProposals lists).filter fun p =>
        ∃ r ∈ proposalAssignments (P.classAssignmentVertexColor full) p,
          G.Adj u r.1 ∧ r.2 = label u r.1) ?_).trans
      ((P.card_proposals_rejecting_at_le full lists hGroup hDonorSingle label hProperLabel u
        (hInternal u)).trans (Nat.mul_le_mul_left _ (hPerBlock _)))
    intro p hp
    obtain ⟨hpList, r, hr, w, hwAdj, hrAdj, hwColor, hrColor⟩ := Finset.mem_filter.mp hp
    have hSame : w = u := hProperLabel q.1 hwAdj.symm hAdj.symm <| by
      rw [← hSymm w q.1 hwAdj, ← hSymm u q.1 hAdj, ← hwColor, ← hColor]
    subst w
    exact Finset.mem_filter.mpr ⟨hpList, r, hr, hrAdj, hrColor⟩
  · have hEmpty : ((swapProposals lists).filter fun p =>
        ∃ r ∈ proposalAssignments (P.classAssignmentVertexColor full) p,
          ∃ u, G.Adj u q.1 ∧ G.Adj u r.1 ∧ q.2 = label u q.1 ∧ r.2 = label u r.1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_, _, _, u, hAdj, _, hColor, _⟩ := Finset.mem_filter.mp hp
      exact hCenter ⟨u, hAdj, hColor⟩
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- One candidate swap conflicts with at most five times the maximum number of
requests per block, plus four times the external degree bound on kernel vertices. -/
theorem card_forbiddenKernelDonorPartners_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (hProperLabel : ∀ u, Set.InjOn (label u) (G.neighborSet u))
    (hSymm : ∀ u v, G.Adj u v → label u v = label v u)
    (paint : V → Option (Fin (d + 1))) (hRaw : Extends paint (some ∘ P.classAssignmentVertexColor full))
    (kernel : P.Group → Finset V) (hKernel : ∀ j, kernel j ⊆ P.block j)
    (hSingle : ∀ j v, v ∈ kernel j → P.vertices (P.classOf v) = {v})
    (targets : Finset V) (hTarget : ∀ t : targets, t.val ∈ kernel (P.classOf t.val).1)
    (lists : targets → Finset V) (hLists : ∀ t : targets, lists t ⊆
      P.kernelSwapDonors label paint paint (kernel (P.classOf t.val).1) t.val (P.classAssignmentVertexColor full t.val))
    (perBlock external : ℕ) (hPerBlock : ∀ j, (P.block j ∩ targets).card ≤ perBlock)
    (hDegree : ∀ j v, v ∈ kernel j → outsideDegree G (P.block j) v ≤ external)
    (t : targets) (w : V) (hw : w ∈ lists t) :
    (Finset.univ.filter fun p : targets × V =>
      ((t, w), p) ∈ P.forbiddenKernelDonorPairs label (P.classAssignmentVertexColor full) targets lists).card ≤
      5 * perBlock + 4 * external := by
  classical
  let group (v : V) := (P.classOf v).1
  let raw := P.classAssignmentVertexColor full
  have hTargetSingle (s : targets) := hSingle _ _ (hTarget s)
  have hDonor (s : targets) (v : V) (hv : v ∈ lists s) :
      v ∈ kernel (group s.val) ∧ paint v = some (raw v) ∧
        externalColorSafe G group label paint v (raw s.val) ∧
        externalColorSafe G group label paint s.val (raw v) := by
    have h := hLists s hv
    simp only [kernelSwapDonors, Finset.mem_filter, ← externalColorSafe_iff_notMem_externalColorList] at h
    obtain ⟨hMem, b, hPaint, hS, hT⟩ := h
    have hColor : raw v = b := Option.some.inj (hRaw v b hPaint)
    rw [hColor]
    exact ⟨hMem, hPaint, hS, hT⟩
  have hGroup (s : targets) (v : V) (hv : v ∈ lists s) : group v = group s.val :=
    (P.memBlock _ _).mp (hKernel _ (hDonor s v hv).1)
  have hDonorSingle (s : targets) (v : V) (hv : v ∈ lists s) :=
    hSingle _ _ (hDonor s v hv).1
  have hInternal (u : V) (p : SwapProposal targets) (hp : p ∈ swapProposals lists)
      (r : V × Fin (d + 1)) (hr : r ∈ proposalAssignments raw p)
      (hAdj : G.Adj u r.1) (hColor : r.2 = label u r.1) : group p.1.val = group u := by
    have hMem := mem_swapProposals.mp hp
    rcases mem_proposalAssignments.mp hr with rfl | rfl
    · exact Classical.byContradiction fun hDiff =>
        ((hDonor p.1 p.2 hMem).2.2.2 u hAdj.symm hDiff).2 hColor.symm
    · exact (hGroup p.1 p.2 hMem).symm.trans (Classical.byContradiction fun hDiff =>
        ((hDonor p.1 p.2 hMem).2.2.1 u hAdj.symm hDiff).2 hColor.symm)
  let duplicate := (swapProposals lists).filter fun p => p.2 = w
  let clashes (q : V × Fin (d + 1)) := (swapProposals lists).filter fun p =>
    ∃ r ∈ proposalAssignments raw p, G.Adj q.1 r.1 ∧ group q.1 ≠ group r.1 ∧ q.2 = r.2
  let rejects (q : V × Fin (d + 1)) := (swapProposals lists).filter fun p =>
    ∃ r ∈ proposalAssignments raw p, ∃ u,
      G.Adj u q.1 ∧ G.Adj u r.1 ∧ q.2 = label u q.1 ∧ r.2 = label u r.1
  let targetEnd := (t.val, raw w)
  let donorEnd := (w, raw t.val)
  have hDuplicate : duplicate.card ≤ perBlock := by
    refine (Finset.card_le_card_of_injOn (t := P.block (group w) ∩ targets)
      (fun p : SwapProposal targets => p.1.val) ?_ ?_).trans (hPerBlock _)
    · intro p hp
      obtain ⟨hpList, hEq⟩ := Finset.mem_filter.mp hp
      have hSame := hGroup p.1 p.2 (mem_swapProposals.mp hpList)
      rw [hEq] at hSame
      exact Finset.mem_inter.mpr ⟨(P.memBlock _ _).mpr hSame.symm, p.1.property⟩
    · intro p hp p' hp' hEq
      exact Prod.ext (Subtype.ext hEq) ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm)
  have hClashes (q : V × Fin (d + 1)) (hq : outsideDegree G (P.block (group q.1)) q.1 ≤ external) :
      (clashes q).card ≤ 2 * external :=
    (P.card_proposals_clashing_at_le full lists hGroup hTargetSingle hDonorSingle q).trans
      (Nat.mul_le_mul_left 2 hq)
  have hClashTarget : (clashes targetEnd).card ≤ 2 * external :=
    hClashes targetEnd (hDegree _ _ (hTarget t))
  have hClashDonor : (clashes donorEnd).card ≤ 2 * external := by
    apply hClashes donorEnd
    change outsideDegree G (P.block (group w)) w ≤ external
    rw [hGroup t w hw]
    exact hDegree _ _ (hDonor t w hw).1
  have hRejects (q : V × Fin (d + 1)) : (rejects q).card ≤ 2 * perBlock :=
    P.card_proposals_sharing_reject_le full lists hGroup hDonorSingle label hProperLabel hSymm hInternal
      perBlock hPerBlock q
  have hSubset : (Finset.univ.filter fun p : SwapProposal targets =>
      ((t, w), p) ∈ P.forbiddenKernelDonorPairs label raw targets lists) ⊆
        ((duplicate ∪ (clashes targetEnd ∪ clashes donorEnd)) ∪
          (rejects targetEnd ∪ rejects donorEnd)) := by
    intro p hp
    have hpPair := (Finset.mem_filter.mp hp).2
    simp only [forbiddenKernelDonorPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpPair
    obtain ⟨_, _, hpList, hConflict⟩ := hpPair
    have hValid := mem_swapProposals.mpr hpList
    rcases hConflict with hSame | ⟨q, hq, r, hr, hClash | hReject⟩
    · simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hValid, hSame.symm⟩))
    · have hEnds := (mem_proposalAssignments (p := (t, w))).mp hq
      simp only [Finset.mem_union]
      rcases hEnds with rfl | rfl
      · exact Or.inl (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hValid, r, hr, hClash⟩)))
      · exact Or.inl (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hValid, r, hr, hClash⟩)))
    · have hEnds := (mem_proposalAssignments (p := (t, w))).mp hq
      simp only [Finset.mem_union]
      rcases hEnds with rfl | rfl
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hValid, r, hr, hReject⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hValid, r, hr, hReject⟩))
  apply (Finset.card_le_card hSubset).trans
  have hClashUnion := Finset.card_union_le (clashes targetEnd) (clashes donorEnd)
  have hRejectUnion := Finset.card_union_le (rejects targetEnd) (rejects donorEnd)
  have hA := Finset.card_union_le duplicate (clashes targetEnd ∪ clashes donorEnd)
  have hB := Finset.card_union_le (duplicate ∪ (clashes targetEnd ∪ clashes donorEnd))
    (rejects targetEnd ∪ rejects donorEnd)
  have hRt := hRejects targetEnd
  have hRd := hRejects donorEnd
  omega

private theorem swap_mem_forbiddenKernelDonorPairs (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (raw : V → Fin (d + 1))
    {targets : Finset V} (lists : targets → Finset V)
    {a b : SwapProposal targets}
    (h : (a, b) ∈ P.forbiddenKernelDonorPairs label raw targets lists) :
    (b, a) ∈ P.forbiddenKernelDonorPairs label raw targets lists := by
  simp only [forbiddenKernelDonorPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  obtain ⟨hNe, hA, hB, hConflict⟩ := h
  refine ⟨Ne.symm hNe, hB, hA, ?_⟩
  rcases hConflict with hSame | ⟨q, hq, r, hr, hCross | hReject⟩
  · exact Or.inl hSame.symm
  · exact Or.inr ⟨r, hr, q, hq, Or.inl ⟨hCross.1.symm, Ne.symm hCross.2.1, hCross.2.2.symm⟩⟩
  · obtain ⟨u, hUQ, hUR, hQColor, hRColor⟩ := hReject
    exact Or.inr ⟨r, hr, q, hq, Or.inr ⟨u, hUR, hUQ, hRColor, hQColor⟩⟩

open scoped Classical in
/-- A request participates in at most two forbidden ordered pairs per
combination of a list entry and a conflicting partner. -/
theorem card_forbiddenKernelDonorPairs_incident_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (raw : V → Fin (d + 1))
    (targets : Finset V) (lists : targets → Finset V) (bound : ℕ)
    (t : targets)
    (hPartners : ∀ w ∈ lists t,
      (Finset.univ.filter fun p : targets × V =>
        ((t, w), p) ∈ P.forbiddenKernelDonorPairs label raw targets lists).card ≤ bound) :
    (Finset.univ.filter fun p : P.forbiddenKernelDonorPairs label raw targets lists =>
      t = p.val.1.1 ∨ t = p.val.2.1).card ≤ 2 * (lists t).card * bound := by
  classical
  let forbidden := P.forbiddenKernelDonorPairs label raw targets lists
  let first := forbidden.filter fun p => p.1.1 = t
  let second := forbidden.filter fun p => p.2.1 = t
  let withDonor (w : V) := (Finset.univ.filter fun p : targets × V =>
    ((t, w), p) ∈ forbidden).image (fun p => ((t, w), p))
  have hFirst : first.card ≤ (lists t).card * bound := by
    refine (Finset.card_le_card (t := (lists t).biUnion withDonor) ?_).trans
      (Finset.card_biUnion_le_card_mul _ _ _ (fun w hw => Finset.card_image_le.trans (hPartners w hw)))
    rintro ⟨⟨r, w⟩, b⟩ hp
    obtain ⟨hpPair, hFirst⟩ := Finset.mem_filter.mp hp
    change r = t at hFirst
    subst r
    have hList := hpPair
    simp only [forbidden, forbiddenKernelDonorPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hList
    exact Finset.mem_biUnion.mpr
      ⟨w, hList.2.1, Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpPair⟩, rfl⟩⟩
  have hSecond : second.card ≤ first.card := by
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · intro p hp
      obtain ⟨hpPair, ht⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨P.swap_mem_forbiddenKernelDonorPairs label raw lists hpPair, ht⟩
    · intro p _ q _ hEq
      exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
  calc
    _ ≤ (first ∪ second).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨p.property, h.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨p.property, h.symm⟩)
    _ ≤ first.card + second.card := Finset.card_union_le _ _
    _ ≤ (lists t).card * bound + (lists t).card * bound := Nat.add_le_add hFirst (hSecond.trans hFirst)
    _ = _ := by rw [← two_mul, Nat.mul_assoc]

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- The donor selection inequalities can be checked using just the list sizes,
the number of requests per block, and the degree bounds. -/
theorem exists_kernelSwapPaint_of_bounded_donor_lists (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (hProperLabel : ∀ u, Set.InjOn (label u) (G.neighborSet u))
    (hSymm : ∀ u v, G.Adj u v → label u v = label v u)
    (paint : V → Option (Fin (d + 1))) (hRaw : Extends paint (some ∘ P.classAssignmentVertexColor full))
    (hProper : Proper G paint)
    (kernel : P.Group → Finset V) (hKernel : ∀ j, kernel j ⊆ P.block j)
    (hSingle : ∀ j v, v ∈ kernel j → P.vertices (P.classOf v) = {v})
    (targets : Finset V) (hTarget : ∀ v ∈ targets, v ∈ kernel (P.classOf v).1 ∧ paint v = none)
    (lists : targets → Finset V) (hLists : ∀ t : targets, lists t ⊆
      P.kernelSwapDonors label paint paint (kernel (P.classOf t.val).1) t.val (P.classAssignmentVertexColor full t.val))
    (lower upper perBlock external loss : ℕ) (hLower : 0 < lower)
    (hSize : ∀ t, lower ≤ (lists t).card) (hUpper : ∀ t, (lists t).card ≤ upper)
    (hPerBlock : ∀ j, (P.block j ∩ targets).card ≤ perBlock)
    (hDegree : ∀ j v, v ∈ kernel j → outsideDegree G (P.block j) v ≤ external)
    (hMaxDegree : ∀ v, (G.neighborFinset v).card ≤ d)
    (pairWeight neighborhoodWeight load : ℝ)
    (hPairWeight : 0 ≤ pairWeight) (hPairHalf : pairWeight ≤ 1 / 2)
    (hNeighborhoodWeight : 0 ≤ neighborhoodWeight) (hNeighborhoodHalf : neighborhoodWeight ≤ 1 / 2)
    (hLoad : ((2 * upper * (5 * perBlock + 4 * external) : ℕ) : ℝ) * pairWeight +
      ((upper * d : ℕ) : ℝ) * neighborhoodWeight ≤ load)
    (hPairBound : (1 / (lower : ℝ)) ^ 2 ≤ pairWeight * Real.exp (-4 * load))
    (hNeighborhoodBound :
      Real.exp ((Real.exp 1 - 1) * ((d : ℝ) * perBlock / lower) - ((loss + 1 : ℕ) : ℝ)) ≤
        neighborhoodWeight * Real.exp (-2 * ((d * perBlock : ℕ) : ℝ) * load)) :
    ∃ after : V → Option (Fin (d + 1)), Proper G after ∧
      (∀ v ∈ targets, after v ≠ none) ∧
      (∀ u, (incomingRejects G label after u).card ≤ (incomingRejects G label paint u).card + 2) ∧
      (∀ u, (MolloyReed.changedColoredVertices (G.neighborFinset u) paint after).card ≤ loss) ∧
      P.RealizesKernelSwaps (P.classAssignmentVertexColor full) targets paint after := by
  classical
  refine P.exists_kernelSwapPaint_of_donor_selection_bounds label full paint hRaw hProper kernel hKernel hSingle
    targets hTarget lists hLists lower perBlock loss hLower hSize hPerBlock pairWeight neighborhoodWeight load
    hPairWeight hPairHalf hNeighborhoodWeight hNeighborhoodHalf ?_ hPairBound ?_
  · intro t
    have hPairCount := P.card_forbiddenKernelDonorPairs_incident_le label (P.classAssignmentVertexColor full)
      targets lists (5 * perBlock + 4 * external) t
      (P.card_forbiddenKernelDonorPartners_le label full hProperLabel hSymm paint hRaw kernel hKernel hSingle
        targets (fun s => (hTarget s.val s.property).1) lists hLists perBlock external hPerBlock hDegree t)
    have hPairCount' : _ ≤ 2 * upper * (5 * perBlock + 4 * external) :=
      hPairCount.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hUpper t)))
    have hNeighborhoodCount := (card_donorNeighborhoodTests_le (lists t) hMaxDegree).trans
      (Nat.mul_le_mul_right d (hUpper t))
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact (add_le_add
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hPairCount') hPairWeight)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hNeighborhoodCount) hNeighborhoodWeight)).trans hLoad
  · intro v
    have hSupport := (card_donorListsAffectingNeighborhood_le lists v perBlock
      (fun w _ => (P.card_kernelDonorListsContaining_le label full paint kernel hKernel targets lists hLists w).trans
        (hPerBlock (P.classOf w).1))).trans (Nat.mul_le_mul_right perBlock (hMaxDegree v))
    have hSupportReal :
        ((Finset.univ.filter fun i => (lists i ∩ G.neighborFinset v).Nonempty).card : ℝ) ≤
          ((d * perBlock : ℕ) : ℝ) := by exact_mod_cast hSupport
    have hDegreeReal : ((G.neighborFinset v).card : ℝ) ≤ d := by exact_mod_cast hMaxDegree v
    have hLoadNonneg : 0 ≤ load := (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hPairWeight)
      (mul_nonneg (Nat.cast_nonneg _) hNeighborhoodWeight)).trans hLoad
    have hExpOne : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
    refine le_trans (Real.exp_le_exp.mpr ?_) (hNeighborhoodBound.trans ?_)
    · gcongr
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNeighborhoodWeight
      have hOrder := mul_le_mul_of_nonneg_right hSupportReal hLoadNonneg
      linarith

/-- Explicit local-lemma weights for lists all truncated to the same length. -/
theorem exists_equalDonorList_weights (d lower perBlock external loss : ℕ)
    (hd : 0 < d) (hList : 8 * (4 * (5 * perBlock + 4 * external) + 1) ≤ lower)
    (hLoss :
      (Real.exp 1 - 1) * ((d : ℝ) * perBlock / lower) +
        2 * ((d * perBlock : ℕ) : ℝ) * (((4 * (5 * perBlock + 4 * external) + 1 : ℕ) : ℝ) / lower) +
        Real.log ((lower : ℝ) ^ 2 * d) ≤ ((loss + 1 : ℕ) : ℝ)) :
    ∃ pairWeight neighborhoodWeight load : ℝ,
      0 ≤ pairWeight ∧ pairWeight ≤ 1 / 2 ∧
      0 ≤ neighborhoodWeight ∧ neighborhoodWeight ≤ 1 / 2 ∧
      ((2 * lower * (5 * perBlock + 4 * external) : ℕ) : ℝ) * pairWeight +
        ((lower * d : ℕ) : ℝ) * neighborhoodWeight ≤ load ∧
      (1 / (lower : ℝ)) ^ 2 ≤ pairWeight * Real.exp (-4 * load) ∧
      Real.exp ((Real.exp 1 - 1) * ((d : ℝ) * perBlock / lower) - ((loss + 1 : ℕ) : ℝ)) ≤
        neighborhoodWeight * Real.exp (-2 * ((d * perBlock : ℕ) : ℝ) * load) := by
  let p := 2 / (lower : ℝ) ^ 2
  let den := (lower : ℝ) ^ 2 * d
  let n := 1 / den
  let load := ((4 * (5 * perBlock + 4 * external) + 1 : ℕ) : ℝ) / lower
  have hdReal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLower : 2 ≤ lower := by omega
  have hLowerReal : (2 : ℝ) ≤ lower := by exact_mod_cast hLower
  have hLowerPos : 0 < (lower : ℝ) := by positivity
  have hSquare : (4 : ℝ) ≤ (lower : ℝ) ^ 2 := by nlinarith
  have hDen : (4 : ℝ) ≤ den := by
    unfold den
    calc
      4 ≤ (lower : ℝ) ^ 2 := hSquare
      _ ≤ (lower : ℝ) ^ 2 * d := le_mul_of_one_le_right (by positivity) hdReal
  have hDenPos : 0 < den := by positivity
  have hpNonneg : 0 ≤ p := by positivity
  have hnNonneg : 0 ≤ n := by positivity
  have hLoadSmall : load ≤ 1 / 8 := by
    apply (div_le_iff₀ hLowerPos).mpr
    have hCast : (8 : ℝ) * ((4 * (5 * perBlock + 4 * external) + 1 : ℕ) : ℝ) ≤ lower := by
      exact_mod_cast hList
    linarith
  refine ⟨p, n, load, hpNonneg, ?_, hnNonneg, ?_, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · exact (div_le_iff₀ hDenPos).mpr (by linarith)
  · apply le_of_eq
    dsimp [p, n, den, load]
    push_cast
    field_simp
    ring
  · have hExp : (1 / 2 : ℝ) ≤ Real.exp (-4 * load) :=
      (show (1 / 2 : ℝ) ≤ -4 * load + 1 by linarith).trans (Real.add_one_le_exp _)
    calc
      _ = p * (1 / 2) := by unfold p; ring
      _ ≤ p * Real.exp (-4 * load) := mul_le_mul_of_nonneg_left hExp hpNonneg
  · change (Real.exp 1 - 1) * ((d : ℝ) * perBlock / lower) +
      2 * ((d * perBlock : ℕ) : ℝ) * load + Real.log den ≤ ((loss + 1 : ℕ) : ℝ) at hLoss
    calc
      _ ≤ Real.exp (-2 * ((d * perBlock : ℕ) : ℝ) * load - Real.log den) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = n * Real.exp (-2 * ((d * perBlock : ℕ) : ℝ) * load) := by
        rw [Real.exp_sub, Real.exp_log hDenPos]
        unfold n
        ring

set_option maxHeartbeats 1000000 in
/-- Large enough donor pools admit simultaneous swaps with bounded incoming
rejects and bounded loss of previously colored witnesses at every vertex. -/
theorem exists_kernelSwapPaint_of_large_donor_pools (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (hProperLabel : ∀ u, Set.InjOn (label u) (G.neighborSet u))
    (hSymm : ∀ u v, G.Adj u v → label u v = label v u)
    (paint : V → Option (Fin (d + 1))) (hRaw : Extends paint (some ∘ P.classAssignmentVertexColor full))
    (hProper : Proper G paint)
    (kernel : P.Group → Finset V) (hKernel : ∀ j, kernel j ⊆ P.block j)
    (hSingle : ∀ j v, v ∈ kernel j → P.vertices (P.classOf v) = {v})
    (targets : Finset V) (hTarget : ∀ v ∈ targets, v ∈ kernel (P.classOf v).1 ∧ paint v = none)
    (lower perBlock external loss : ℕ) (hd : 0 < d)
    (hPool : ∀ t : targets, lower ≤
      (P.kernelSwapDonors label paint paint (kernel (P.classOf t.val).1) t.val
        (P.classAssignmentVertexColor full t.val)).card)
    (hPerBlock : ∀ j, (P.block j ∩ targets).card ≤ perBlock)
    (hDegree : ∀ j v, v ∈ kernel j → outsideDegree G (P.block j) v ≤ external)
    (hMaxDegree : ∀ v, (G.neighborFinset v).card ≤ d)
    (hList : 8 * (4 * (5 * perBlock + 4 * external) + 1) ≤ lower)
    (hLoss :
      (Real.exp 1 - 1) * ((d : ℝ) * perBlock / lower) +
        2 * ((d * perBlock : ℕ) : ℝ) * (((4 * (5 * perBlock + 4 * external) + 1 : ℕ) : ℝ) / lower) +
        Real.log ((lower : ℝ) ^ 2 * d) ≤ ((loss + 1 : ℕ) : ℝ)) :
    ∃ after : V → Option (Fin (d + 1)), Proper G after ∧
      (∀ v ∈ targets, after v ≠ none) ∧
      (∀ u, (incomingRejects G label after u).card ≤ (incomingRejects G label paint u).card + 2) ∧
      (∀ u, (MolloyReed.changedColoredVertices (G.neighborFinset u) paint after).card ≤ loss) ∧
      P.RealizesKernelSwaps (P.classAssignmentVertexColor full) targets paint after := by
  classical
  have hSubset (t : targets) := Finset.exists_subset_card_eq (hPool t)
  choose lists hLists hCard using hSubset
  obtain ⟨p, n, load, hp, hpHalf, hn, hnHalf, hLoad, hPairBound, hNeighborhoodBound⟩ :=
    exists_equalDonorList_weights d lower perBlock external loss hd hList hLoss
  exact P.exists_kernelSwapPaint_of_bounded_donor_lists label full hProperLabel hSymm paint hRaw hProper
    kernel hKernel hSingle targets hTarget lists hLists lower lower perBlock external loss (by omega)
    (fun t => (hCard t).ge) (fun t => (hCard t).le) hPerBlock hDegree hMaxDegree
    p n load hp hpHalf hn hnHalf hLoad hPairBound hNeighborhoodBound

end MolloyReed.RandomClassColors.InitialClassPartition
