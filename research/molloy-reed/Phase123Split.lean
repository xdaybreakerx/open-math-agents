import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1
import PhaseThreeDonorPools

/-! Research interface for a split of the registered Phases 1–3 hypothesis. -/

namespace MolloyReed.Phase123Split

open SimpleGraph RandomClassColors RandomClassColors.InitialClassPartition
open DenseColoring Sparsification InitialRejects
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

/-- One Phase 2 paint supplies both the temporary-vertex bounds and the
external color coverage bounds. All numerical losses are budgeted in its reserve. -/
structure Handoff (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (label : V → V → Fin (d + 1)) (B : ℕ) where
  P : InitialClassPartition G d
  paint : V → Option (Fin (d + 1))
  full : ∀ j, P.Slot j ↪ Fin (d + 1)
  blocks : Finset P.Group
  kernel : P.Group → Finset V
  gap : ℕ
  limit : ℕ
  b : ℕ
  minLabelUse : ℕ
  lower : ℕ
  perBlock : ℕ
  coverage : ℕ
  external : ℕ
  kernelLoss : ℕ
  closingLoss : ℕ
  raw : Extends paint (some ∘ P.classAssignmentVertexColor full)
  proper : Proper G paint
  rejects : ∀ u, (incomingRejects G label paint u).card ≤ B
  reserve : ∀ v, P.needsRepeatedColors v →
    d / 1024 + kernelLoss + closingLoss ≤
      (repeatedColorsIn paint (G.neighborFinset v) Finset.univ).card
  spare : ∀ j, d + 1 - (P.classes j).card ≤ (P.blockSpareColors paint j).card
  temporary : ∀ j, P.dense j → ∀ a, Nat.clog 2 (d + 1) ≤ a → a ≤ b → a ≤ d →
    ((P.block j).filter fun v => outsideDegree G (P.block j) v ≤ a ∧ paint v = none).card ≤
      orderedPhaseTwoUncoloredBudget d a
  limit_le : limit ≤ d
  dense : ∀ j ∈ blocks, P.dense j
  nearFull : ∀ j ∈ blocks, d + 1 ≤ (P.classes j).card + gap
  includes_nearFull : ∀ j, P.dense j → d + 1 ≤ (P.classes j).card + gap → j ∈ blocks
  allowed : ∀ j w, full j w ∈ P.allowedColors label gap limit j
  highIncidence : P.HighIncidenceProper blocks label b minLabelUse paint
  kernel_subset : ∀ j, kernel j ⊆ P.block j
  singleton : ∀ j v, v ∈ kernel j → P.vertices (P.classOf v) = {v}
  kernel_size : ∀ j ∈ blocks, d + 1 ≤ (kernel j).card + 13 * gap
  kernel_uncolored : ∀ j ∈ blocks, ((kernel j).filter fun v => paint v = none).card ≤ perBlock
  lowCoverage : ∀ j ∈ blocks, ∀ c,
    (externalColorNeighbors G (P.block j) ((Finset.univ \ P.block j).filter
      fun w => insideDegree G (P.block j) w ≤ b) paint c).card ≤ coverage
  external_le : ∀ j v, v ∈ kernel j → outsideDegree G (P.block j) v ≤ external
  moderateBudget : lower + 13 * gap + perBlock + coverage + 2 * external ≤ limit + 1
  rareBudget : lower + 13 * gap + perBlock + coverage + 2 * external +
    minLabelUse + 3 * d / 4 ≤ d + 1
  listBudget : 8 * (4 * (5 * perBlock + 4 * external) + 1) ≤ lower
  lossBudget :
    (Real.exp 1 - 1) * ((d : ℝ) * perBlock / lower) +
      2 * ((d * perBlock : ℕ) : ℝ) * (((4 * (5 * perBlock + 4 * external) + 1 : ℕ) : ℝ) / lower) +
      Real.log ((lower : ℝ) ^ 2 * d) ≤ ((kernelLoss + 1 : ℕ) : ℝ)

def KernelRecolored (label : V → V → Fin (d + 1)) (B : ℕ)
    (h : Handoff G d label B) (paint : V → Option (Fin (d + 1))) : Prop :=
  Proper G paint ∧
  (∀ j ∈ h.blocks, ∀ v ∈ h.kernel j, h.paint v = none → paint v ≠ none) ∧
  (∀ u, (incomingRejects G label paint u).card ≤ (incomingRejects G label h.paint u).card + 2) ∧
  (∀ u, (changedColoredVertices (G.neighborFinset u) h.paint paint).card ≤ h.kernelLoss) ∧
  h.P.RealizesKernelSwaps (h.P.classAssignmentVertexColor h.full)
    (h.P.selectedKernelTargets h.blocks h.kernel h.paint) h.paint paint

def H1 : Prop :=
  ∃ D B : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D ≤ d → 0 < d → G.IsRegularOfDegree d →
    ∀ label : V → V → Fin (d + 1),
      (∀ u, Set.InjOn (label u) (G.neighborSet u)) →
      (∀ u v, G.Adj u v → label u v = label v u) →
      Nonempty (Handoff G d label B)

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 0 < d → G.IsRegularOfDegree d →
    ∀ (label : V → V → Fin (d + 1)) (B : ℕ),
      (∀ u, Set.InjOn (label u) (G.neighborSet u)) →
      (∀ u v, G.Adj u v → label u v = label v u) →
      ∀ h : Handoff G d label B, ∃ paint, KernelRecolored label B h paint

def H3 : Prop :=
  ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 0 < d → G.IsRegularOfDegree d →
    ∀ (label : V → V → Fin (d + 1)) (B : ℕ),
      (∀ u, Set.InjOn (label u) (G.neighborSet u)) →
      (∀ u v, G.Adj u v → label u v = label v u) →
      ∀ (h : Handoff G d label B) (middle : V → Option (Fin (d + 1))),
        KernelRecolored label B h middle →
        ∃ paint : V → Option (Fin (d + 1)), Proper G paint ∧
          (∀ v, paint v = none → h.P.needsRepeatedColors v) ∧
          (∀ u, (incomingRejects G label paint u).card ≤ (incomingRejects G label middle u).card + C) ∧
          ∀ u, (changedColoredVertices (G.neighborFinset u) middle paint).card ≤ h.closingLoss

/-- The simultaneous kernel stage uses neither of the open construction hypotheses. -/
theorem kernel_solution : H2 := by
  intro V _ _ G _ d hd reg label B hProper hSymm h
  exact h.P.exists_recolor_selected_kernels hd reg label h.full hProper hSymm h.paint h.raw h.proper h.blocks
    h.gap h.limit h.b h.minLabelUse h.limit_le h.dense h.nearFull h.allowed h.highIncidence h.kernel
    h.kernel_subset h.singleton h.kernel_size h.lower h.perBlock h.coverage h.external h.kernelLoss
    h.kernel_uncolored h.lowCoverage h.external_le h.moderateBudget h.rareBudget h.listBudget h.lossBudget

theorem main : H1 → H2 → H3 →
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H1 := by
  classical
  rintro ⟨D, B, first⟩ middle ⟨C, last⟩
  refine ⟨max D 1, B + 2 + C, ?_⟩
  intro V _ _ G _ d hd reg e he
  let label (u v : V) : Fin (d + 1) :=
    if h : G.Adj u v then e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩ else 0
  have hEdge (u v : V) (h : G.Adj u v) :
      label u v = e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩ := dif_pos h
  have hProper (u : V) : Set.InjOn (label u) (G.neighborSet u) := by
    intro v hv w hw hColor
    by_contra hNe
    have hv' : G.Adj u v := hv
    have hw' : G.Adj u w := hw
    apply he ⟨s(u, v), (G.mem_edgeSet).mpr hv'⟩ ⟨s(u, w), (G.mem_edgeSet).mpr hw'⟩
    · exact fun h => hNe (Sym2.congr_right.mp (congrArg Subtype.val h))
    · exact ⟨u, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
    · rwa [hEdge u v hv', hEdge u w hw'] at hColor
  have hSymm (u v : V) (h : G.Adj u v) : label u v = label v u := by
    rw [hEdge u v h, hEdge v u h.symm]
    exact congrArg e (Subtype.ext (Sym2.eq_swap))
  have hdPos : 0 < d := (le_max_right D 1).trans hd
  obtain ⟨h⟩ := first G d ((le_max_left D 1).trans hd) hdPos reg label hProper hSymm
  obtain ⟨c, hc⟩ := middle G d hdPos reg label B hProper hSymm h
  obtain ⟨p, hp, hpUncolored, hpRejects, hpLoss⟩ := last G d hdPos reg label B hProper hSymm h c hc
  refine ⟨p, hp, ?_, ?_⟩
  · intro u
    have hSet : ((incomingRejects G label p u : Finset V) : Set V) =
        {v | ∃ h : G.Adj u v, p v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)} := by
      ext v
      by_cases hv : G.Adj u v <;> simp [incomingRejects, G.mem_neighborFinset, hv, label]
    rw [← hSet, Set.ncard_coe_finset]
    exact (hpRejects u).trans (Nat.add_le_add_right
      ((hc.2.2.1 u).trans (Nat.add_le_add_right (h.rejects u) 2)) C)
  · intro extension hpExt v hvNone
    have hNone : p v = none := by
      cases hPaint : p v with
      | none => rfl
      | some a => exact (Option.some_ne_none a ((hpExt v a hPaint).symm.trans hvNone)).elim
    let N := G.neighborFinset v
    let R := repeatedColorsIn p N Finset.univ
    have hOld := h.reserve v (hpUncolored v hNone)
    have hSwap := card_repeatedColorsIn_le_after_recoloring N Finset.univ h.paint c
    have hClose := card_repeatedColorsIn_le_after_recoloring N Finset.univ c p
    have hSwapLoss := hc.2.2.2.1 v
    have hCloseLoss := hpLoss v
    have hReserve : d / 1024 ≤ R.card := by dsimp [R, N] at *; omega
    have hN : N.card ≤ Fintype.card (Fin (d + 1)) := by
      rw [G.card_neighborFinset_eq_degree, reg.degree_eq, Fintype.card_fin]
      exact Nat.le_succ d
    have hAvailable := persistent_reserve_of_repeated_colors N p extension R hpExt hN
      (fun _ ha => (Finset.mem_filter.mp ha).2)
    exact hReserve.trans (by simpa only [N, G.mem_neighborFinset] using hAvailable)

end MolloyReed.Phase123Split
