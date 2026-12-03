import PhaseThreeKernel

/-! Apply a family of disjoint kernel swaps and account for its rejects and
the changes to Phase 1 witnesses. -/

namespace MolloyReed.DenseColoring

open MolloyReed.Sparsification

section FiniteSwaps

variable {V : Type*} [DecidableEq V]

/-- Distinct donors outside the target set induce disjoint swaps. -/
theorem exists_involution_of_swapPartners (targets : Finset V) (partner : V → V)
    (hDistinct : Set.InjOn partner (targets : Set V))
    (hOutside : ∀ v ∈ targets, partner v ∉ targets) :
    ∃ swap : Equiv.Perm V, Function.Involutive swap ∧
      (∀ v ∈ targets, swap v = partner v) ∧
      (∀ v ∈ targets, swap (partner v) = v) ∧
      ∀ v, swap v ≠ v ↔ v ∈ targets ∪ targets.image partner := by
  classical
  let donors := targets.image partner
  have hPick (v : V) (hv : v ∈ donors) : ∃ w ∈ targets, partner w = v := Finset.mem_image.mp hv
  let switch (v : V) :=
    if v ∈ targets then partner v
    else if hd : v ∈ donors then (hPick v hd).choose else v
  have hTarget (v : V) (hv : v ∈ targets) : switch v = partner v := if_pos hv
  have hDonor (v : V) (hv : v ∈ targets) : switch (partner v) = v := by
    have hMem : partner v ∈ donors := Finset.mem_image_of_mem _ hv
    rw [show switch (partner v) = (hPick _ hMem).choose by
      simp only [switch, if_neg (hOutside v hv), dif_pos hMem]]
    exact hDistinct (hPick _ hMem).choose_spec.1 hv (hPick _ hMem).choose_spec.2
  have hNeither (v : V) (hT : v ∉ targets) (hD : v ∉ donors) : switch v = v := by
    simp only [switch, if_neg hT, dif_neg hD]
  have hInverse : Function.Involutive switch := by
    intro v
    by_cases hv : v ∈ targets
    · rw [hTarget v hv, hDonor v hv]
    · by_cases hw : v ∈ donors
      · obtain ⟨w, hwTarget, rfl⟩ := hPick v hw
        rw [hDonor w hwTarget, hTarget w hwTarget]
      · exact (congrArg switch (hNeither v hv hw)).trans (hNeither v hv hw)
  let swap : Equiv.Perm V := ⟨switch, switch, hInverse, hInverse⟩
  refine ⟨swap, hInverse, hTarget, hDonor, fun v => ?_⟩
  change switch v ≠ v ↔ v ∈ targets ∪ donors
  constructor
  · intro h
    by_contra hUnion
    exact h (hNeither v (fun hv => hUnion (Finset.mem_union_left _ hv))
      (fun hv => hUnion (Finset.mem_union_right _ hv)))
  · intro hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rw [hTarget v hv]
      exact fun he => hOutside v hv (he.symm ▸ hv)
    · obtain ⟨w, hw, rfl⟩ := hPick v hv
      rw [hDonor w hw]
      exact fun he => hOutside w hw (he ▸ hw)

end FiniteSwaps

section Paint

variable {V J C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Use the partner's raw color at each moved vertex and keep the rest of
the true paint. -/
def kernelSwapPaint (raw : V → C) (paint : V → Option C) (swap : Equiv.Perm V) (v : V) : Option C :=
  if swap v = v then paint v else some (raw (swap v))

omit [Fintype V] [DecidableEq C] in
theorem kernelSwapPaint_extends_to_swappedRaw (raw : V → C) (paint : V → Option C)
    (swap : Equiv.Perm V) (hRaw : Extends paint (some ∘ raw)) :
    Extends (kernelSwapPaint raw paint swap) (some ∘ raw ∘ swap) := by
  intro v c h
  by_cases hv : swap v = v
  · rw [kernelSwapPaint, if_pos hv] at h
    simpa only [Function.comp_apply, hv] using hRaw v c h
  · rwa [kernelSwapPaint, if_neg hv] at h

omit [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
/-- A family of kernel swaps preserves properness when the moved vertices
have singleton raw colors inside their blocks and their new colors are
compatible across blocks. -/
theorem kernelSwapPaint_proper (group : V → J) (label : V → V → C) (raw : V → C)
    (paint : V → Option C) (swap : Equiv.Perm V)
    (hGroup : ∀ v, group (swap v) = group v)
    (hRaw : Extends paint (some ∘ raw)) (hProper : Proper G paint)
    (hUnique : ∀ v, swap v ≠ v → ∀ w, group v = group w → raw v = raw w → v = w)
    (hAgainstOld : ∀ v, swap v ≠ v → externalColorSafe G group label paint v (raw (swap v)))
    (hCross : ∀ v w, swap v ≠ v → swap w ≠ w → G.Adj v w → group v ≠ group w →
      raw (swap v) ≠ raw (swap w)) :
    Proper G (kernelSwapPaint raw paint swap) := by
  have hMoved (v : V) (hv : swap v ≠ v) : swap (swap v) ≠ swap v :=
    fun h => hv (swap.injective h)
  have hConflict (v w : V) (c : C) (hv : swap v ≠ v) (hAdj : G.Adj v w)
      (hV : kernelSwapPaint raw paint swap v = some c)
      (hW : kernelSwapPaint raw paint swap w = some c) : False := by
    have hVRaw := kernelSwapPaint_extends_to_swappedRaw raw paint swap hRaw v c hV
    have hWRaw := kernelSwapPaint_extends_to_swappedRaw raw paint swap hRaw w c hW
    have hEqual := Option.some.inj (hVRaw.trans hWRaw.symm)
    by_cases hSameGroup : group v = group w
    · exact hAdj.ne (swap.injective (hUnique (swap v) (hMoved v hv) (swap w)
        ((hGroup v).trans (hSameGroup.trans (hGroup w).symm)) hEqual))
    · by_cases hw : swap w = w
      · rw [kernelSwapPaint, if_pos hw] at hW
        exact (hAgainstOld v hv w hAdj hSameGroup).1 (hW.trans hVRaw.symm)
      · exact hCross v w hv hw hAdj hSameGroup hEqual
  intro v w c hAdj hv hw
  by_cases hMovV : swap v = v
  · by_cases hMovW : swap w = w
    · rw [kernelSwapPaint, if_pos hMovV] at hv
      rw [kernelSwapPaint, if_pos hMovW] at hw
      exact hProper v w c hAdj hv hw
    · exact hConflict w v c hMovW hAdj.symm hw hv
  · exact hConflict v w c hMovV hAdj hv hw

/-- At most two new incoming rejects can reach a vertex if any two distinct
swapped vertices that reject there are partners in the same swap. -/
theorem card_incomingRejects_kernelSwapPaint_le (label : V → V → C) (raw : V → C)
    (paint : V → Option C) (swap : Equiv.Perm V)
    (hRejectPair : ∀ u v w, swap v ≠ v → swap w ≠ w → v ≠ w →
      G.Adj u v → G.Adj u w → raw (swap v) = label u v → raw (swap w) = label u w → swap v = w)
    (u : V) :
    (incomingRejects G label (kernelSwapPaint raw paint swap) u).card ≤
      (incomingRejects G label paint u).card + 2 := by
  let after := kernelSwapPaint raw paint swap
  let fresh := (incomingRejects G label after u).filter fun v => swap v ≠ v
  have hSubset : incomingRejects G label after u ⊆ incomingRejects G label paint u ∪ fresh := by
    intro v hv
    by_cases hFix : swap v = v
    · obtain ⟨hAdj, hCol⟩ := Finset.mem_filter.mp hv
      change kernelSwapPaint raw paint swap v = _ at hCol
      rw [kernelSwapPaint, if_pos hFix] at hCol
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAdj, hCol⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hFix⟩)
  have hCount : fresh.card ≤ 2 := by
    by_cases hNonempty : fresh.Nonempty
    · obtain ⟨v, hv⟩ := hNonempty
      refine (Finset.card_le_card (t := {v, swap v}) ?_).trans Finset.card_le_two
      intro w hw
      by_cases hEq : w = v
      · exact Finset.mem_insert.mpr (Or.inl hEq)
      · obtain ⟨hvInc, hvSwap⟩ := Finset.mem_filter.mp hv
        obtain ⟨hwInc, hwSwap⟩ := Finset.mem_filter.mp hw
        obtain ⟨hAdjV, hColV⟩ := Finset.mem_filter.mp hvInc
        obtain ⟨hAdjW, hColW⟩ := Finset.mem_filter.mp hwInc
        change kernelSwapPaint raw paint swap v = _ at hColV
        change kernelSwapPaint raw paint swap w = _ at hColW
        rw [kernelSwapPaint, if_neg hvSwap] at hColV
        rw [kernelSwapPaint, if_neg hwSwap] at hColW
        have hPair := hRejectPair u v w hvSwap hwSwap (Ne.symm hEq)
          ((G.mem_neighborFinset _ _).mp hAdjV) ((G.mem_neighborFinset _ _).mp hAdjW)
          (Option.some.inj hColV) (Option.some.inj hColW)
        simp [← hPair]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty, Finset.card_empty]
      decide
  exact (Finset.card_le_card hSubset).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hCount _))

omit [Fintype V] in
/-- Only previously colored endpoints of the swaps can damage repeated
Phase 1 colors. -/
theorem changedColoredVertices_kernelSwapPaint_subset (raw : V → C) (paint : V → Option C)
    (swap : Equiv.Perm V) (neighbors donors : Finset V)
    (hDonor : ∀ v c, swap v ≠ v → paint v = some c → v ∈ donors) :
    MolloyReed.changedColoredVertices neighbors paint (kernelSwapPaint raw paint swap) ⊆
      neighbors ∩ donors := by
  classical
  intro v hv
  obtain ⟨hNear, c, hvOld, hvAfter⟩ := Finset.mem_filter.mp hv
  have hvMove : swap v ≠ v := by
    intro hFix
    exact hvAfter ((if_pos hFix : kernelSwapPaint raw paint swap v = paint v).trans hvOld)
  exact Finset.mem_inter.mpr ⟨hNear, hDonor v c hvMove hvOld⟩

end Paint

end MolloyReed.DenseColoring

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

/-- The two new vertex colors prescribed by one kernel swap. -/
def kernelSwapAssignments (raw : V → Fin (d + 1)) (partner : V → V) (v : V) :
    Finset (V × Fin (d + 1)) :=
  {(v, raw (partner v)), (partner v, raw v)}

set_option maxHeartbeats 1000000 in
/-- Apply compatible singleton donors in all kernels at once. The only
possible losses of previously colored witnesses are the selected donors. -/
theorem exists_compatible_kernelSwapPaint (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (paint : V → Option (Fin (d + 1)))
    (hRaw : Extends paint (some ∘ P.classAssignmentVertexColor full)) (hProper : Proper G paint)
    (kernel : P.Group → Finset V) (hKernel : ∀ j, kernel j ⊆ P.block j)
    (hSingle : ∀ j v, v ∈ kernel j → P.vertices (P.classOf v) = {v})
    (targets : Finset V) (partner : V → V)
    (hTarget : ∀ v ∈ targets, v ∈ kernel (P.classOf v).1 ∧ paint v = none)
    (hDonor : ∀ v ∈ targets, partner v ∈ P.kernelSwapDonors label paint paint
      (kernel (P.classOf v).1) v (P.classAssignmentVertexColor full v))
    (hDistinct : Set.InjOn partner (targets : Set V))
    (hCross : ∀ t ∈ targets, ∀ s ∈ targets, t ≠ s →
      ∀ q ∈ kernelSwapAssignments (P.classAssignmentVertexColor full) partner t,
      ∀ r ∈ kernelSwapAssignments (P.classAssignmentVertexColor full) partner s,
        G.Adj q.1 r.1 → (P.classOf q.1).1 ≠ (P.classOf r.1).1 → q.2 ≠ r.2)
    (hReject : ∀ t ∈ targets, ∀ s ∈ targets, t ≠ s →
      ∀ q ∈ kernelSwapAssignments (P.classAssignmentVertexColor full) partner t,
      ∀ r ∈ kernelSwapAssignments (P.classAssignmentVertexColor full) partner s, ∀ u,
        G.Adj u q.1 → G.Adj u r.1 → q.2 = label u q.1 → r.2 ≠ label u r.1) :
    ∃ after : V → Option (Fin (d + 1)), Proper G after ∧
      (∀ v ∈ targets, after v = some (P.classAssignmentVertexColor full (partner v))) ∧
      (∀ v ∉ targets ∪ targets.image partner, after v = paint v) ∧
      (∀ u, (incomingRejects G label after u).card ≤ (incomingRejects G label paint u).card + 2) ∧
      (∀ neighbors, MolloyReed.changedColoredVertices neighbors paint after ⊆
        neighbors ∩ targets.image partner) ∧
      ∀ v ∈ targets, after (partner v) = some (P.classAssignmentVertexColor full v) := by
  classical
  let raw := P.classAssignmentVertexColor full
  let group := fun v => (P.classOf v).1
  have hDonor' (v : V) (hv : v ∈ targets) :
      partner v ∈ kernel (group v) ∧
      ∃ b, paint (partner v) = some b ∧
        externalColorSafe G group label paint (partner v) (raw v) ∧
        externalColorSafe G group label paint v b := by
    have h := hDonor v hv
    simp only [kernelSwapDonors, Finset.mem_filter, ← externalColorSafe_iff_notMem_externalColorList] at h
    exact h
  have hPartnerGroup (v : V) (hv : v ∈ targets) : group (partner v) = group v :=
    (P.memBlock _ _).mp (hKernel _ (hDonor' v hv).1)
  have hOutside (v : V) (hv : v ∈ targets) : partner v ∉ targets := by
    intro hBad
    obtain ⟨b, hColor, _, _⟩ := (hDonor' v hv).2
    rw [(hTarget (partner v) hBad).2] at hColor
    cases hColor
  obtain ⟨swap, _, hTargetSwap, hDonorSwap, hMoved⟩ :=
    exists_involution_of_swapPartners targets partner hDistinct hOutside
  have hOrigin (v : V) (hv : swap v ≠ v) :
      ∃ t ∈ targets, (v, raw (swap v)) ∈ kernelSwapAssignments raw partner t := by
    rcases Finset.mem_union.mp ((hMoved v).mp hv) with hTargetV | hDonorV
    · exact ⟨v, hTargetV, by simp [kernelSwapAssignments, hTargetSwap v hTargetV]⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hDonorV
      exact ⟨t, ht, by simp [kernelSwapAssignments, hDonorSwap t ht]⟩
  have hEndpoint (v t : V) (ht : t ∈ targets) (hv : (v, raw (swap v)) ∈ kernelSwapAssignments raw partner t) :
      group v = group t ∧ v ∈ kernel (group t) := by
    have hv' : v = t ∨ v = partner t := by
      simpa [kernelSwapAssignments] using
        (Finset.mem_image_of_mem (Prod.fst : V × Fin (d + 1) → V) hv)
    rcases hv' with h | h
    · rw [h]
      exact ⟨rfl, (hTarget t ht).1⟩
    · rw [h]
      exact ⟨hPartnerGroup t ht, (hDonor' t ht).1⟩
  have hGroup (v : V) : group (swap v) = group v := by
    by_cases hv : swap v = v
    · rw [hv]
    rcases Finset.mem_union.mp ((hMoved v).mp hv) with hTargetV | hDonorV
    · rw [hTargetSwap v hTargetV]
      exact hPartnerGroup v hTargetV
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hDonorV
      rw [hDonorSwap t ht, hPartnerGroup t ht]
  have hUnique (v : V) (hv : swap v ≠ v) (w : V) (hSame : group v = group w)
      (hColor : raw v = raw w) : v = w := by
    obtain ⟨t, ht, hV⟩ := hOrigin v hv
    exact P.classAssignmentVertexColor_inj_of_singleton full (hSingle _ _ (hEndpoint v t ht hV).2) hSame hColor
  have hSafe (v : V) (hv : swap v ≠ v) : externalColorSafe G group label paint v (raw (swap v)) := by
    rcases Finset.mem_union.mp ((hMoved v).mp hv) with hTargetV | hDonorV
    · obtain ⟨b, hb, _, hTake⟩ := (hDonor' v hTargetV).2
      have hRawColor := Option.some.inj (hRaw (partner v) b hb)
      rw [hTargetSwap v hTargetV, show raw (partner v) = b from hRawColor]
      exact hTake
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hDonorV
      rw [hDonorSwap t ht]
      obtain ⟨_, _, hTake, _⟩ := (hDonor' t ht).2
      exact hTake
  have hExternal (v w : V) (hv : swap v ≠ v) (hw : swap w ≠ w)
      (hAdj : G.Adj v w) (hDiff : group v ≠ group w) : raw (swap v) ≠ raw (swap w) := by
    obtain ⟨t, ht, hV⟩ := hOrigin v hv
    obtain ⟨s, hs, hW⟩ := hOrigin w hw
    have hNe : t ≠ s := fun he => hDiff (calc
      group v = group t := (hEndpoint v t ht hV).1
      _ = group s := congrArg group he
      _ = group w := (hEndpoint w s hs hW).1.symm)
    exact hCross t ht s hs hNe _ hV _ hW hAdj hDiff
  have hRejectPair (u v w : V) (hv : swap v ≠ v) (hw : swap w ≠ w)
      (hNe : v ≠ w) (hAdjV : G.Adj u v) (hAdjW : G.Adj u w)
      (hcV : raw (swap v) = label u v) (hcW : raw (swap w) = label u w) : swap v = w := by
    obtain ⟨t, ht, hV⟩ := hOrigin v hv
    obtain ⟨s, hs, hW⟩ := hOrigin w hw
    have hSame : t = s := by
      by_contra he
      exact hReject t ht s hs he _ hV _ hW u hAdjV hAdjW hcV hcW
    subst s
    have hEnd (z : V) (hz : (z, raw (swap z)) ∈ kernelSwapAssignments raw partner t) :
        z = t ∨ z = partner t := by
      simpa [kernelSwapAssignments] using
        (Finset.mem_image_of_mem (Prod.fst : V × Fin (d + 1) → V) hz)
    rcases hEnd v hV with hV' | hV' <;> rcases hEnd w hW with hW' | hW'
    · exact (hNe (hV'.trans hW'.symm)).elim
    · rw [hV', hW']
      exact hTargetSwap t ht
    · rw [hV', hW']
      exact hDonorSwap t ht
    · exact (hNe (hV'.trans hW'.symm)).elim
  refine ⟨kernelSwapPaint raw paint swap,
    kernelSwapPaint_proper G group label raw paint swap hGroup hRaw hProper hUnique hSafe hExternal,
    ?_, ?_, card_incomingRejects_kernelSwapPaint_le G label raw paint swap hRejectPair, ?_, ?_⟩
  · intro v hv
    rw [kernelSwapPaint, if_neg ((hMoved v).mpr (Finset.mem_union_left _ hv)), hTargetSwap v hv]
  · intro v hv
    rw [kernelSwapPaint, if_pos (Classical.byContradiction (fun h => hv ((hMoved v).mp h)))]
  · intro neighbors
    apply changedColoredVertices_kernelSwapPaint_subset
    intro v c hMov hColor
    rcases Finset.mem_union.mp ((hMoved v).mp hMov) with hT | hD
    · rw [(hTarget v hT).2] at hColor
      cases hColor
    · exact hD
  · intro v hv
    rw [kernelSwapPaint, if_neg ((hMoved _).mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))),
      hDonorSwap v hv]

/-- A bound on selected donors in each relevant neighborhood is sufficient
to preserve the Phase 1 reserve through the swaps and any later extension. -/
theorem persistent_reserve_of_kernelSwapDonorBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (d K : ℕ) (reg : G.IsRegularOfDegree d) (first paint after : V → Option (Fin (d + 1)))
    (eligible : V → Prop) (donors : Finset V) (hExtends : Extends first paint)
    (hRepeated : ∀ v, eligible v →
      d / K ≤ (InitialRejects.repeatedColorsIn first (G.neighborFinset v) Finset.univ).card)
    (hEligible : ∀ v, after v = none → eligible v)
    (hChanges : ∀ neighbors, MolloyReed.changedColoredVertices neighbors paint after ⊆ neighbors ∩ donors)
    (hDonors : ∀ v, after v = none → (G.neighborFinset v ∩ donors).card ≤ d / (2 * K)) :
    ∀ p : V → Option (Fin (d + 1)), Extends after p →
      ∀ v, p v = none → d / (2 * K) ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard := by
  apply MolloyReed.persistent_reserve_after_recoloring G d reg K first after eligible hRepeated hEligible
  intro v hv
  exact (Finset.card_le_card
    ((MolloyReed.changedColoredVertices_subset_of_extends (G.neighborFinset v) first paint after hExtends)
      |>.trans (hChanges (G.neighborFinset v)))).trans (hDonors v hv)

end MolloyReed.RandomClassColors.InitialClassPartition
