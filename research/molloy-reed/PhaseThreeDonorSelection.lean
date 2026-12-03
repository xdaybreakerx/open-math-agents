import PhaseThreeDonorSampling

/-! The local-lemma selection problem for the near-full kernel swaps. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

/-- A donor list affects at most one degree's worth of neighborhood tests per entry. -/
theorem card_donorNeighborhoodTests_le (donors : Finset V)
    (hDegree : ∀ v, (G.neighborFinset v).card ≤ d) :
    (Finset.univ.filter fun v => (donors ∩ G.neighborFinset v).Nonempty).card ≤ donors.card * d := by
  classical
  refine (Finset.card_le_card (t := donors.biUnion fun v => G.neighborFinset v) ?_).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => hDegree v)
  intro v hv
  obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨hwDonor, hwNear⟩ := Finset.mem_inter.mp hw
  exact Finset.mem_biUnion.mpr
    ⟨w, hwDonor, (G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hwNear).symm⟩

/-- A neighborhood test reads at most one list position per occurrence of a
neighbor across the lists. -/
theorem card_donorListsAffectingNeighborhood_le {I : Type*} [Fintype I]
    (lists : I → Finset V) (u : V) (multiplicity : ℕ)
    (hMultiplicity : ∀ v ∈ G.neighborFinset u,
      (Finset.univ.filter fun i => v ∈ lists i).card ≤ multiplicity) :
    (Finset.univ.filter fun i => (lists i ∩ G.neighborFinset u).Nonempty).card ≤
      (G.neighborFinset u).card * multiplicity := by
  classical
  let containing (v : V) := Finset.univ.filter fun i => v ∈ lists i
  refine (Finset.card_le_card (t := (G.neighborFinset u).biUnion containing) ?_).trans
    (Finset.card_biUnion_le_card_mul _ _ _ hMultiplicity)
  intro i hi
  obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨hvList, hvNear⟩ := Finset.mem_inter.mp hv
  exact Finset.mem_biUnion.mpr ⟨v, hvNear, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvList⟩⟩

/-- A vertex can appear only in lists of targets in its own block. -/
theorem card_kernelDonorListsContaining_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (paint : V → Option (Fin (d + 1))) (kernel : P.Group → Finset V)
    (hKernel : ∀ j, kernel j ⊆ P.block j)
    (targets : Finset V) (lists : targets → Finset V) (hLists : ∀ t : targets, lists t ⊆
      P.kernelSwapDonors label paint paint (kernel (P.classOf t.val).1) t.val (P.classAssignmentVertexColor full t.val))
    (v : V) : (Finset.univ.filter fun t => v ∈ lists t).card ≤ (P.block (P.classOf v).1 ∩ targets).card := by
  classical
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro t ht
  have hDonor := hLists t (Finset.mem_filter.mp ht).2
  simp only [kernelSwapDonors, Finset.mem_filter] at hDonor
  have hGroup := (P.memBlock _ _).mp (hKernel _ hDonor.1)
  exact Finset.mem_inter.mpr ⟨(P.memBlock _ _).mpr hGroup.symm, t.property⟩

/-- A conflicting pair of proposals shares a donor, creates an external
color conflict, or sends two new rejects to the same vertex. -/
noncomputable def forbiddenKernelDonorPairs (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (raw : V → Fin (d + 1))
    (targets : Finset V) (lists : targets → Finset V) :
    Finset ((targets × V) × (targets × V)) :=
  open Classical in
  Finset.univ.filter fun p =>
    p.1.1 ≠ p.2.1 ∧ p.1.2 ∈ lists p.1.1 ∧ p.2.2 ∈ lists p.2.1 ∧
      (p.1.2 = p.2.2 ∨
        ∃ q ∈ kernelSwapAssignments raw (fun _ => p.1.2) p.1.1.val,
        ∃ r ∈ kernelSwapAssignments raw (fun _ => p.2.2) p.2.1.val,
          (G.Adj q.1 r.1 ∧ (P.classOf q.1).1 ≠ (P.classOf r.1).1 ∧ q.2 = r.2) ∨
          ∃ u, G.Adj u q.1 ∧ G.Adj u r.1 ∧ q.2 = label u q.1 ∧ r.2 = label u r.1)

/-- The output is exactly a collection of swaps within blocks. -/
def RealizesKernelSwaps (P : InitialClassPartition G d) (raw : V → Fin (d + 1))
    (targets : Finset V) (before after : V → Option (Fin (d + 1))) : Prop :=
  ∃ partner : V → V, Set.InjOn partner (targets : Set V) ∧
    (∀ v ∈ targets, (P.classOf (partner v)).1 = (P.classOf v).1 ∧
      before (partner v) = some (raw (partner v)) ∧
      after v = some (raw (partner v)) ∧ after (partner v) = some (raw v)) ∧
    ∀ v ∉ targets ∪ targets.image partner, after v = before v

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- The donor selection criteria suffice to execute all requested kernel swaps
with a bound on the number of changed witnesses in every neighborhood. -/
theorem exists_kernelSwapPaint_of_donor_selection_bounds (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (paint : V → Option (Fin (d + 1))) (hRaw : Extends paint (some ∘ P.classAssignmentVertexColor full))
    (hProper : Proper G paint)
    (kernel : P.Group → Finset V) (hKernel : ∀ j, kernel j ⊆ P.block j)
    (hSingle : ∀ j v, v ∈ kernel j → P.vertices (P.classOf v) = {v})
    (targets : Finset V) (hTarget : ∀ v ∈ targets, v ∈ kernel (P.classOf v).1 ∧ paint v = none)
    (lists : targets → Finset V) (hLists : ∀ t : targets, lists t ⊆
      P.kernelSwapDonors label paint paint (kernel (P.classOf t.val).1) t.val (P.classAssignmentVertexColor full t.val))
    (lower perBlock loss : ℕ) (hLower : 0 < lower) (hSize : ∀ t, lower ≤ (lists t).card)
    (hPerBlock : ∀ j, (P.block j ∩ targets).card ≤ perBlock)
    (pairWeight neighborhoodWeight load : ℝ)
    (hPairWeight : 0 ≤ pairWeight) (hPairHalf : pairWeight ≤ 1 / 2)
    (hNeighborhoodWeight : 0 ≤ neighborhoodWeight) (hNeighborhoodHalf : neighborhoodWeight ≤ 1 / 2)
    (hLoad : ∀ k : targets,
      (∑ p : P.forbiddenKernelDonorPairs label (P.classAssignmentVertexColor full) targets lists,
        if k = p.val.1.1 ∨ k = p.val.2.1 then pairWeight else 0) +
      (∑ v : V, if (lists k ∩ G.neighborFinset v).Nonempty then neighborhoodWeight else 0) ≤ load)
    (hPairBound : (1 / (lower : ℝ)) ^ 2 ≤ pairWeight * Real.exp (-4 * load))
    (hNeighborhoodBound : ∀ v,
      Real.exp ((Real.exp 1 - 1) * ((((G.neighborFinset v).card : ℝ) * perBlock) / lower) -
        ((loss + 1 : ℕ) : ℝ)) ≤ neighborhoodWeight * Real.exp (-2 *
          ((Finset.univ.filter fun i => (lists i ∩ G.neighborFinset v).Nonempty).card : ℝ) * load)) :
    ∃ after : V → Option (Fin (d + 1)), Proper G after ∧
      (∀ v ∈ targets, after v ≠ none) ∧
      (∀ u, (incomingRejects G label after u).card ≤ (incomingRejects G label paint u).card + 2) ∧
      (∀ u, (MolloyReed.changedColoredVertices (G.neighborFinset u) paint after).card ≤ loss) ∧
      P.RealizesKernelSwaps (P.classAssignmentVertexColor full) targets paint after := by
  classical
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  let raw := P.classAssignmentVertexColor full
  let forbidden := P.forbiddenKernelDonorPairs label raw targets lists
  have hNonempty (t : targets) : (lists t).Nonempty := Finset.card_pos.mp (hLower.trans_le (hSize t))
  have hDiff (p : (targets × V) × (targets × V)) (hp : p ∈ forbidden) : p.1.1 ≠ p.2.1 := by
    simp only [forbidden, forbiddenKernelDonorPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hp.1
  have hFrequency (v : V) : (Finset.univ.filter fun t => v ∈ lists t).card ≤ perBlock := by
    exact (P.card_kernelDonorListsContaining_le label full paint kernel hKernel targets lists hLists v).trans
      (hPerBlock (P.classOf v).1)
  obtain ⟨chosen, hChosen, hAvoid, hCount⟩ :=
    MolloyReed.exists_donorChoices_avoiding_pairs_and_overloads lists hNonempty lower hLower hSize
      forbidden hDiff (fun v => G.neighborFinset v) (fun _ => ((loss + 1 : ℕ) : ℝ)) perBlock
      (fun _ v _ => hFrequency v) pairWeight (fun _ => neighborhoodWeight) hPairWeight hPairHalf
      (fun _ => hNeighborhoodWeight) (fun _ => hNeighborhoodHalf) load hLoad hPairBound hNeighborhoodBound
  let partner (v : V) := if h : v ∈ targets then chosen ⟨v, h⟩ else v
  have hAt (t : V) (ht : t ∈ targets) : partner t = chosen ⟨t, ht⟩ := dif_pos ht
  have hPartnerMem (t : V) (ht : t ∈ targets) : partner t ∈ lists ⟨t, ht⟩ := by
    rw [hAt t ht]
    exact hChosen ⟨t, ht⟩
  have hCompatible (t : V) (ht : t ∈ targets) (s : V) (hs : s ∈ targets) (hNe : t ≠ s) :
      ¬ (partner t = partner s ∨
        ∃ q ∈ kernelSwapAssignments raw partner t, ∃ r ∈ kernelSwapAssignments raw partner s,
          (G.Adj q.1 r.1 ∧ (P.classOf q.1).1 ≠ (P.classOf r.1).1 ∧ q.2 = r.2) ∨
          ∃ u, G.Adj u q.1 ∧ G.Adj u r.1 ∧ q.2 = label u q.1 ∧ r.2 = label u r.1) := by
    intro hConflict
    let p : (targets × V) × (targets × V) := ((⟨t, ht⟩, partner t), (⟨s, hs⟩, partner s))
    have hBad : p ∈ forbidden := by
      simp only [forbidden, forbiddenKernelDonorPairs, Finset.mem_filter, Finset.mem_univ, true_and, p]
      exact ⟨fun h => hNe (congrArg Subtype.val h), hPartnerMem t ht, hPartnerMem s hs, hConflict⟩
    exact hAvoid p hBad ((hAt t ht).symm) ((hAt s hs).symm)
  have hDistinct : Set.InjOn partner (targets : Set V) :=
    fun t ht s hs hEq => by_contra fun hNe => hCompatible t ht s hs hNe (Or.inl hEq)
  obtain ⟨after, hProperAfter, hFill, hOff, hBound, hChanges, hDonorColor⟩ :=
    P.exists_compatible_kernelSwapPaint label full paint hRaw hProper kernel hKernel hSingle
      targets partner hTarget (fun v hv => hLists ⟨v, hv⟩ (hPartnerMem v hv))
      hDistinct
      (fun t ht s hs hNe q hq r hr hAdj hDiff hEq =>
        hCompatible t ht s hs hNe (Or.inr ⟨q, hq, r, hr, Or.inl ⟨hAdj, hDiff, hEq⟩⟩))
      (fun t ht s hs hNe q hq r hr u hAdjQ hAdjR hColorQ hColorR =>
        hCompatible t ht s hs hNe (Or.inr ⟨q, hq, r, hr, Or.inr ⟨u, hAdjQ, hAdjR, hColorQ, hColorR⟩⟩))
  have hSwaps : P.RealizesKernelSwaps raw targets paint after := by
    refine ⟨partner, hDistinct, fun v hv => ?_, hOff⟩
    have hDonor := hLists ⟨v, hv⟩ (hPartnerMem v hv)
    simp only [kernelSwapDonors, Finset.mem_filter] at hDonor
    obtain ⟨hMem, c, hColor, _, _⟩ := hDonor
    exact ⟨(P.memBlock _ _).mp (hKernel _ hMem), hColor.trans (hRaw _ _ hColor).symm,
      hFill v hv, hDonorColor v hv⟩
  refine ⟨after, hProperAfter, fun v hv => by rw [hFill v hv]; simp, hBound, (fun u => ?_), hSwaps⟩
  have hDonorSubset : G.neighborFinset u ∩ targets.image partner ⊆
      (Finset.univ.filter fun t : targets => chosen t ∈ G.neighborFinset u).image chosen := by
    intro v hv
    obtain ⟨hNear, hMem⟩ := Finset.mem_inter.mp hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hMem
    rw [hAt t ht] at hNear ⊢
    exact Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNear⟩, rfl⟩
  have hCount' : donorHitCount chosen (G.neighborFinset u) < loss + 1 := by exact_mod_cast hCount u
  calc
    _ ≤ (G.neighborFinset u ∩ targets.image partner).card := Finset.card_le_card (hChanges _)
    _ ≤ ((Finset.univ.filter fun t : targets => chosen t ∈ G.neighborFinset u).image chosen).card :=
      Finset.card_le_card hDonorSubset
    _ ≤ donorHitCount chosen (G.neighborFinset u) := Finset.card_image_le
    _ ≤ loss := Nat.le_of_lt_succ hCount'

end MolloyReed.RandomClassColors.InitialClassPartition
