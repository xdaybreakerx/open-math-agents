import PhaseThreeDonorConflicts
import HighIncidenceRestrictions

/-! Translate palette exclusions and external coverage bounds into the
size of the donor pool for a kernel swap. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

open scoped Classical in
theorem card_kernelExternalLabel_le_block (block kernel : Finset V) (hKernel : kernel ⊆ block)
    (label : V → V → Fin (d + 1)) (hSymm : ∀ u v, G.Adj u v → label u v = label v u)
    (c : Fin (d + 1)) :
    (kernel.filter fun v => ∃ w ∉ block, G.Adj v w ∧ label w v = c).card ≤
      (block.filter fun v => c ∈ externalColors G block label v).card := by
  classical
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hV, w, hOut, hAdj, hColor⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hKernel hV, Finset.mem_image.mpr
    ⟨w, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr hAdj, hOut⟩,
      (hSymm v w hAdj).trans hColor⟩⟩

open scoped Classical in
/-- Colors allowed in a near-full block occur on fewer than the cutoff number
of internal endpoints of crossing edges. -/
theorem card_kernelExternalLabel_le_of_allowed (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1))
    (hSymm : ∀ u v, G.Adj u v → label u v = label v u)
    (gap limit : ℕ) (j : P.Group) (hDense : P.dense j)
    (hFull : d + 1 ≤ (P.classes j).card + gap)
    (kernel : Finset V) (hKernel : kernel ⊆ P.block j)
    (c : Fin (d + 1)) (hAllowed : c ∈ P.allowedColors label gap limit j) :
    (kernel.filter fun v => ∃ w ∉ P.block j, G.Adj v w ∧ label w v = c).card < d - limit := by
  classical
  have hRare : ((P.block j).filter fun v => c ∈ externalColors G (P.block j) label v).card <
      d - limit := by
    have h := (Finset.mem_sdiff.mp hAllowed).2
    rw [forbiddenColors, if_pos ⟨hDense, hFull⟩] at h
    simpa only [overusedColors, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using h
  exact (card_kernelExternalLabel_le_block (P.block j) kernel hKernel label hSymm c).trans_lt hRare

/-- External sources above a degree cutoff account for the extra term needed
to turn a cutoff-dependent coverage estimate into an absolute one. -/
theorem card_externalColorNeighbors_le_cutoff_add (target kernel : Finset V) (hKernel : kernel ⊆ target)
    (paint : V → Option (Fin (d + 1))) (b : ℕ) (c : Fin (d + 1)) :
    (externalColorNeighbors G kernel (Finset.univ \ target) paint c).card ≤
      (externalColorNeighbors G target ((Finset.univ \ target).filter
        fun w => insideDegree G target w ≤ b) paint c).card +
      (externalColorNeighbors G kernel (highIncidenceSources G target b) paint c).card := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro v hv
  simp only [externalColorNeighbors, highIncidenceSources, Finset.mem_filter, Finset.mem_union] at hv ⊢
  obtain ⟨hV, w, hW, hAdj, hColor⟩ := hv
  by_cases hCut : insideDegree G target w ≤ b
  · exact Or.inl ⟨hKernel hV, w, ⟨hW, hCut⟩, hAdj, hColor⟩
  · exact Or.inr ⟨hV, w, ⟨hW, Nat.lt_of_not_ge hCut⟩, hAdj, hColor⟩

/-- The high-incidence pruning can only decrease external color coverage. -/
theorem card_externalColorNeighbors_pruneHighIncidence_le (P : InitialClassPartition G d)
    (blocks : Finset P.Group) (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ)
    (old paint : V → Option (Fin (d + 1))) (hExtends : Extends old paint)
    (target sources : Finset V) (c : Fin (d + 1)) :
    (externalColorNeighbors G target sources (P.pruneHighIncidence blocks label b minLabelUse old paint) c).card ≤
      (externalColorNeighbors G target sources paint c).card := by
  have hSub := P.extends_of_pruneHighIncidence blocks label b minLabelUse old paint hExtends
  apply Finset.card_le_card
  intro v hv
  simp only [externalColorNeighbors, Finset.mem_filter] at hv ⊢
  obtain ⟨hV, w, hw, hAdj, hColor⟩ := hv
  exact ⟨hV, w, hw, hAdj, hSub w c hColor⟩

/-- If a color occurs in at most one class among the high-incidence
sources, it can cover at most three quarters of the target block. -/
theorem card_highIncidenceCoverage_le (P : InitialClassPartition G d)
    (reg : G.IsRegularOfDegree d) (j : P.Group) (hDense : P.dense j)
    (kernel : Finset V) (hKernel : kernel ⊆ P.block j)
    (paint : V → Option (Fin (d + 1))) (b : ℕ) (c : Fin (d + 1))
    (hClass : ∀ u ∈ highIncidenceSources G (P.block j) b,
      ∀ v ∈ highIncidenceSources G (P.block j) b,
        paint u = some c → paint v = some c → P.classOf u = P.classOf v) :
    (externalColorNeighbors G kernel (highIncidenceSources G (P.block j) b) paint c).card ≤
      3 * d / 4 := by
  classical
  let heavy := highIncidenceSources G (P.block j) b
  let covered := externalColorNeighbors G kernel heavy paint c
  have hMem (v : V) (hv : v ∈ covered) : v ∈ kernel ∧ ∃ w ∈ heavy, G.Adj v w ∧ paint w = some c := by
    simpa only [covered, externalColorNeighbors, Finset.mem_filter] using hv
  have hOutside (v : V) (hv : v ∈ heavy) : v ∉ P.block j :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
  change covered.card ≤ _
  by_cases hColor : ∃ v ∈ heavy, paint v = some c
  · obtain ⟨w, hw, hPaintW⟩ := hColor
    let i := (P.classOf w).1
    have hGroupNe : i ≠ j := fun h => hOutside w hw ((P.memBlock j w).mpr h)
    by_cases hDenseW : P.dense i
    · obtain ⟨data, hClasses⟩ := P.denseData i hDenseW
      have hClassMem : P.vertices (P.classOf w) ∈ matchingClasses (P.block i) data.matching := by
        rw [← hClasses]
        exact (P.classOf w).2.property
      have hClassBound := IsComplementMatching.class_externalNeighbors_le_third G d reg data.cluster
        data.isMatching data.lightEndpoint hClassMem
      have hSub : covered ⊆ (P.vertices (P.classOf w)).biUnion
          (fun u => G.neighborFinset u) \ P.block i := by
        intro v hv
        obtain ⟨hV, u, hu, hAdj, hPaintU⟩ := hMem v hv
        have hSame := hClass u hu w hw hPaintU hPaintW
        have hU : u ∈ P.vertices (P.classOf w) := hSame ▸ P.cover u
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨u, hU, (G.mem_neighborFinset u v).mpr hAdj.symm⟩,
            fun hIn => hGroupNe (((P.memBlock i v).mp hIn).symm.trans ((P.memBlock j v).mp (hKernel hV)))⟩
      have hCard := Finset.card_le_card hSub
      omega
    · have hSub : covered ⊆ G.neighborFinset w ∩ P.block j := by
        intro v hv
        obtain ⟨hV, u, hu, hAdj, hPaintU⟩ := hMem v hv
        have hSame := congrArg Sigma.fst (hClass u hu w hw hPaintU hPaintW)
        have huEq := P.sparse_group_single w hDenseW u hSame
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v).mpr (huEq ▸ hAdj.symm), hKernel hV⟩
      obtain ⟨data, _⟩ := P.denseData j hDense
      have hBound := data.cluster.outside w (hOutside w hw)
      have hCard := Finset.card_le_card hSub
      change 4 * (G.neighborFinset w ∩ P.block j).card ≤ 3 * d at hBound
      omega
  · have hEmpty : covered = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨_, w, hw, _, hPaint⟩ := hMem v hv
      exact hColor ⟨w, hw, hPaint⟩
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _

open scoped Classical in
/-- The available palette pays for crossing edge labels. The remaining
donor costs are uncolored vertices, same-colored outside neighbors, and
the target's external degree. -/
theorem le_card_kernelSwapDonors_of_palette_and_coverage (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (hSymm : ∀ u v, G.Adj u v → label u v = label v u)
    (paint : V → Option (Fin (d + 1))) (hRaw : Extends paint (some ∘ P.classAssignmentVertexColor full))
    (gap limit : ℕ) (hLimit : limit ≤ d) (j : P.Group) (hDense : P.dense j)
    (hFull : d + 1 ≤ (P.classes j).card + gap)
    (kernel : Finset V) (hKernel : kernel ⊆ P.block j)
    (hSingle : ∀ v ∈ kernel, P.vertices (P.classOf v) = {v})
    (hSize : d + 1 ≤ kernel.card + 13 * gap)
    (target : V) (ht : target ∈ P.block j)
    (c : Fin (d + 1)) (hAllowed : c ∈ P.allowedColors label gap limit j)
    (lower uncolored coverage external : ℕ)
    (hUncolored : (kernel.filter fun v => paint v = none).card ≤ uncolored)
    (hCoverage : (externalColorNeighbors G kernel (Finset.univ \ P.block j) paint c).card ≤ coverage)
    (hDegree : outsideDegree G (P.block j) target ≤ external)
    (hBudget : lower + 13 * gap + uncolored + coverage + 2 * external ≤ limit + 1) :
    lower ≤ (P.kernelSwapDonors label paint paint kernel target c).card := by
  have hLabels := (P.card_kernelExternalLabel_le_of_allowed label hSymm gap limit j hDense hFull
    kernel hKernel c hAllowed).le
  have hLedger := P.card_kernelSwapDonors_add_losses label full paint paint hRaw j kernel
    hKernel hSingle target ht c
  dsimp only at hLedger
  omega

open scoped Classical in
/-- Moderately frequent edge colors are absent from the high-incidence
sources. For a rarer edge color, the bound on one outside color class
leaves enough vertices in the kernel to choose donors. -/
theorem le_card_kernelSwapDonors_of_highIncidence_rules (P : InitialClassPartition G d)
    (reg : G.IsRegularOfDegree d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (hSymm : ∀ u v, G.Adj u v → label u v = label v u)
    (paint : V → Option (Fin (d + 1))) (hRaw : Extends paint (some ∘ P.classAssignmentVertexColor full))
    (gap limit : ℕ) (hLimit : limit ≤ d) (j : P.Group) (hDense : P.dense j)
    (hFull : d + 1 ≤ (P.classes j).card + gap)
    (kernel : Finset V) (hKernel : kernel ⊆ P.block j)
    (hSingle : ∀ v ∈ kernel, P.vertices (P.classOf v) = {v})
    (hSize : d + 1 ≤ kernel.card + 13 * gap)
    (target : V) (ht : target ∈ P.block j)
    (c : Fin (d + 1)) (hAllowed : c ∈ P.allowedColors label gap limit j)
    (b minLabelUse lower uncolored coverage external : ℕ)
    (hUncolored : (kernel.filter fun v => paint v = none).card ≤ uncolored)
    (hLowCoverage : (externalColorNeighbors G (P.block j) ((Finset.univ \ P.block j).filter
      fun w => insideDegree G (P.block j) w ≤ b) paint c).card ≤ coverage)
    (hClass : ∀ u ∈ highIncidenceSources G (P.block j) b,
      ∀ v ∈ highIncidenceSources G (P.block j) b,
        paint u = some c → paint v = some c → P.classOf u = P.classOf v)
    (hModerate : minLabelUse ≤ ((P.block j).filter (fun v => c ∈ externalColors G (P.block j) label v)).card →
      ∀ w ∈ highIncidenceSources G (P.block j) b, paint w ≠ some c)
    (hDegree : outsideDegree G (P.block j) target ≤ external)
    (hModerateBudget : lower + 13 * gap + uncolored + coverage + 2 * external ≤ limit + 1)
    (hRareBudget : lower + 13 * gap + uncolored + coverage + 2 * external +
      minLabelUse + 3 * d / 4 ≤ d + 1) :
    lower ≤ (P.kernelSwapDonors label paint paint kernel target c).card := by
  classical
  let heavy := highIncidenceSources G (P.block j) b
  have hSplit := card_externalColorNeighbors_le_cutoff_add (G := G) (P.block j) kernel hKernel paint b c
  by_cases hMany : minLabelUse ≤ ((P.block j).filter (fun v => c ∈ externalColors G (P.block j) label v)).card
  · have hEmpty : externalColorNeighbors G kernel heavy paint c = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      simp only [externalColorNeighbors, Finset.mem_filter] at hv
      obtain ⟨w, hw, _, hPaint⟩ := hv.2
      exact hModerate hMany w hw hPaint
    have hCoverage : (externalColorNeighbors G kernel (Finset.univ \ P.block j) paint c).card ≤ coverage := by
      change _ ≤ _ + (externalColorNeighbors G kernel heavy paint c).card at hSplit
      rw [hEmpty, Finset.card_empty, Nat.add_zero] at hSplit
      exact hSplit.trans hLowCoverage
    exact P.le_card_kernelSwapDonors_of_palette_and_coverage label full hSymm paint hRaw gap limit hLimit j
      hDense hFull kernel hKernel hSingle hSize target ht c hAllowed lower uncolored coverage external
      hUncolored hCoverage hDegree hModerateBudget
  · have hLabel := card_kernelExternalLabel_le_block (P.block j) kernel hKernel label hSymm c
    have hCoverage := P.card_highIncidenceCoverage_le reg j hDense kernel hKernel paint b c hClass
    have hLedger := P.card_kernelSwapDonors_add_losses label full paint paint hRaw j kernel
      hKernel hSingle target ht c
    dsimp only at hLedger
    omega

/-- The uncolored vertices selected for swaps in the near-full kernels. -/
noncomputable def selectedKernelTargets (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (kernel : P.Group → Finset V) (paint : V → Option (Fin (d + 1))) : Finset V :=
  open Classical in
  Finset.univ.filter fun v => (P.classOf v).1 ∈ blocks ∧ v ∈ kernel (P.classOf v).1 ∧ paint v = none

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- The Phase 2 handoff bounds and high-incidence rules give simultaneous
recoloring of every selected near-full kernel. -/
theorem exists_recolor_selected_kernels (P : InitialClassPartition G d)
    (hd : 0 < d) (reg : G.IsRegularOfDegree d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (hProperLabel : ∀ u, Set.InjOn (label u) (G.neighborSet u))
    (hSymm : ∀ u v, G.Adj u v → label u v = label v u)
    (paint : V → Option (Fin (d + 1))) (hRaw : Extends paint (some ∘ P.classAssignmentVertexColor full))
    (hProper : Proper G paint) (blocks : Finset P.Group)
    (gap limit b minLabelUse : ℕ) (hLimit : limit ≤ d)
    (hDense : ∀ j ∈ blocks, P.dense j) (hFull : ∀ j ∈ blocks, d + 1 ≤ (P.classes j).card + gap)
    (hAllowed : ∀ j w, full j w ∈ P.allowedColors label gap limit j)
    (hSafe : P.HighIncidenceProper blocks label b minLabelUse paint)
    (kernel : P.Group → Finset V) (hKernel : ∀ j, kernel j ⊆ P.block j)
    (hSingle : ∀ j v, v ∈ kernel j → P.vertices (P.classOf v) = {v})
    (hSize : ∀ j ∈ blocks, d + 1 ≤ (kernel j).card + 13 * gap)
    (lower perBlock coverage external loss : ℕ)
    (hUncolored : ∀ j ∈ blocks, ((kernel j).filter fun v => paint v = none).card ≤ perBlock)
    (hLowCoverage : ∀ j ∈ blocks, ∀ c,
      (externalColorNeighbors G (P.block j) ((Finset.univ \ P.block j).filter
        fun w => insideDegree G (P.block j) w ≤ b) paint c).card ≤ coverage)
    (hDegree : ∀ j v, v ∈ kernel j → outsideDegree G (P.block j) v ≤ external)
    (hModerateBudget : lower + 13 * gap + perBlock + coverage + 2 * external ≤ limit + 1)
    (hRareBudget : lower + 13 * gap + perBlock + coverage + 2 * external +
      minLabelUse + 3 * d / 4 ≤ d + 1)
    (hList : 8 * (4 * (5 * perBlock + 4 * external) + 1) ≤ lower)
    (hLoss :
      (Real.exp 1 - 1) * ((d : ℝ) * perBlock / lower) +
        2 * ((d * perBlock : ℕ) : ℝ) * (((4 * (5 * perBlock + 4 * external) + 1 : ℕ) : ℝ) / lower) +
        Real.log ((lower : ℝ) ^ 2 * d) ≤ ((loss + 1 : ℕ) : ℝ)) :
    ∃ after : V → Option (Fin (d + 1)), Proper G after ∧
      (∀ j ∈ blocks, ∀ v ∈ kernel j, paint v = none → after v ≠ none) ∧
      (∀ u, (incomingRejects G label after u).card ≤ (incomingRejects G label paint u).card + 2) ∧
      (∀ u, (MolloyReed.changedColoredVertices (G.neighborFinset u) paint after).card ≤ loss) ∧
      P.RealizesKernelSwaps (P.classAssignmentVertexColor full) (P.selectedKernelTargets blocks kernel paint)
        paint after := by
  classical
  let group (v : V) := (P.classOf v).1
  let targets := P.selectedKernelTargets blocks kernel paint
  have hMem (v : V) (hv : v ∈ targets) :
      group v ∈ blocks ∧ v ∈ kernel (group v) ∧ paint v = none := by
    simpa only [targets, selectedKernelTargets, Finset.mem_filter, Finset.mem_univ, true_and] using hv
  have hPerBlock (j : P.Group) : (P.block j ∩ targets).card ≤ perBlock := by
    by_cases hj : j ∈ blocks
    · refine (Finset.card_le_card (t := (kernel j).filter fun v => paint v = none) ?_).trans (hUncolored j hj)
      intro v hv
      obtain ⟨hV, hT⟩ := Finset.mem_inter.mp hv
      have hSame : group v = j := (P.memBlock j v).mp hV
      exact Finset.mem_filter.mpr ⟨hSame ▸ (hMem v hT).2.1, (hMem v hT).2.2⟩
    · have hEmpty : P.block j ∩ targets = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hV, hT⟩ := Finset.mem_inter.mp hv
        exact hj (((P.memBlock j v).mp hV) ▸ (hMem v hT).1)
      simp [hEmpty]
  have hMaxDegree (v : V) : (G.neighborFinset v).card ≤ d := (reg.degree_eq v).le
  have hPool (t : targets) : lower ≤
      (P.kernelSwapDonors label paint paint (kernel (group t.val)) t.val
        (P.classAssignmentVertexColor full t.val)).card := by
    have hJ := (hMem t.val t.property).1
    exact P.le_card_kernelSwapDonors_of_highIncidence_rules reg label full hSymm paint hRaw
      gap limit hLimit (group t.val) (hDense _ hJ) (hFull _ hJ) (kernel (group t.val)) (hKernel _)
      (hSingle _) (hSize _ hJ) t.val ((P.memBlock _ _).mpr rfl)
      (P.classAssignmentVertexColor full t.val) (hAllowed _ _) b minLabelUse lower perBlock coverage external
      (hUncolored _ hJ) (hLowCoverage _ hJ _)
      (fun u hu v hv huc hvc => P.class_eq_of_highIncidenceProper blocks label b minLabelUse paint
        hSafe (group t.val) hJ u v hu hv _ huc hvc)
      (fun hc w hw => P.ne_some_of_highIncidenceProper blocks label b minLabelUse paint hSafe (group t.val)
        hJ w hw _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
      (hDegree _ _ (hMem t.val t.property).2.1) hModerateBudget hRareBudget
  obtain ⟨after, hProperAfter, hFills, hRejects, hChanges, hSwaps⟩ :=
    P.exists_kernelSwapPaint_of_large_donor_pools label full hProperLabel hSymm paint hRaw hProper kernel
      hKernel hSingle targets (fun v hv => (hMem v hv).2) lower perBlock external loss hd
      hPool hPerBlock hDegree hMaxDegree hList hLoss
  refine ⟨after, hProperAfter, fun j hj v hv hNone => hFills v ?_, hRejects, hChanges, hSwaps⟩
  have hSame : group v = j := (P.memBlock j v).mp (hKernel j hv)
  simp only [targets, selectedKernelTargets, Finset.mem_filter, Finset.mem_univ, true_and]
  change group v ∈ blocks ∧ v ∈ kernel (group v) ∧ paint v = none
  rw [hSame]
  exact ⟨hj, hv, hNone⟩

end MolloyReed.RandomClassColors.InitialClassPartition
