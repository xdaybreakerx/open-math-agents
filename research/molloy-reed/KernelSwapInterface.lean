import PhaseThreeDonorSampling

/-! Kernel swaps phrased directly on a partially colored graph. The
construction uses the donor lists and their conflict budgets. -/

namespace MolloyReed.KernelSwapInterface

open MeasureTheory Sparsification
open DenseColoring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- A proposal gives the new color at its target and at its donor. -/
def assignments (raw : V → Fin (d + 1)) (target donor : V) : Finset (V × Fin (d + 1)) :=
  {(target, raw donor), (donor, raw target)}

/-- Each proposal is compatible with the old colors at vertices it leaves alone. -/
def safe (G : SimpleGraph V) (raw : V → Fin (d + 1)) (paint : V → Option (Fin (d + 1)))
    (target donor : V) : Prop :=
  paint donor = some (raw donor) ∧ raw target ≠ raw donor ∧
    ∀ q ∈ assignments raw target donor, ∀ z, G.Adj q.1 z → z ≠ donor → paint z ≠ some q.2

/-- Different requests interfere if they reuse a donor, create a monochromatic edge,
or introduce two rejects at one vertex. -/
def clash (G : SimpleGraph V) (label : V → V → Fin (d + 1)) (raw : V → Fin (d + 1))
    (t w s z : V) : Prop :=
  w = z ∨ ∃ a ∈ assignments raw t w, ∃ b ∈ assignments raw s z,
    (G.Adj a.1 b.1 ∧ a.2 = b.2) ∨
    ∃ u, G.Adj u a.1 ∧ G.Adj u b.1 ∧ a.2 = label u a.1 ∧ b.2 = label u b.1

noncomputable def badPairs (G : SimpleGraph V) (label : V → V → Fin (d + 1)) (raw : V → Fin (d + 1))
    (targets : Finset V) (lists : targets → Finset V) : Finset ((targets × V) × (targets × V)) :=
  open Classical in
  Finset.univ.filter fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ∈ lists p.1.1 ∧ p.2.2 ∈ lists p.2.1 ∧
    clash G label raw p.1.1.val p.1.2 p.2.1.val p.2.2

set_option maxHeartbeats 700000 in
/-- Apply a compatible family of safe proposals and preserve all colors
outside their endpoints. -/
theorem exists_swappedPaint (label : V → V → Fin (d + 1)) (raw : V → Fin (d + 1))
    (paint : V → Option (Fin (d + 1))) (hProper : Proper G paint) (targets : Finset V) (partner : V → V)
    (hTarget : ∀ t ∈ targets, paint t = none)
    (hSafe : ∀ t ∈ targets, safe G raw paint t (partner t))
    (hCompatible : ∀ t ∈ targets, ∀ s ∈ targets, t ≠ s →
      ¬clash G label raw t (partner t) s (partner s)) :
    ∃ after : V → Option (Fin (d + 1)),
      Proper G after ∧
      (∀ t ∈ targets, after t = some (raw (partner t)) ∧ after (partner t) = some (raw t)) ∧
      (∀ v ∉ targets ∪ targets.image partner, after v = paint v) ∧
      (∀ u, (incomingRejects G label after u).card ≤ (incomingRejects G label paint u).card + 2) ∧
      ∀ neighbors, changedColoredVertices neighbors paint after ⊆ neighbors ∩ targets.image partner := by
  classical
  have hDistinct : Set.InjOn partner (targets : Set V) := fun t ht s hs h => by
    by_contra hNe
    exact hCompatible t ht s hs hNe (Or.inl h)
  have hOutside (t : V) (ht : t ∈ targets) : partner t ∉ targets := by
    intro h
    exact Option.some_ne_none _ ((hSafe t ht).1.symm.trans (hTarget _ h))
  obtain ⟨swap, _, hTargetSwap, hDonorSwap, hMoved⟩ :=
    exists_involution_of_swapPartners targets partner hDistinct hOutside
  let after := kernelSwapPaint raw paint swap
  have hOrigin (v : V) (hv : swap v ≠ v) :
      ∃ t ∈ targets, (v, raw (swap v)) ∈ assignments raw t (partner t) := by
    rcases Finset.mem_union.mp ((hMoved v).mp hv) with hT | hD
    · exact ⟨v, hT, by simp [assignments, hTargetSwap v hT]⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hD
      exact ⟨t, ht, by simp [assignments, hDonorSwap t ht]⟩
  have hEndpoints (v t : V) (h : (v, raw (swap v)) ∈ assignments raw t (partner t)) :
      v = t ∨ v = partner t := by
    have h' := Finset.mem_image_of_mem (Prod.fst : V × Fin (d + 1) → V) h
    simpa [assignments] using h'
  have hOld (v : V) (hv : swap v = v) : after v = paint v := if_pos hv
  have hNew (v : V) (hv : swap v ≠ v) : after v = some (raw (swap v)) := if_neg hv
  have hAdjColors (v z : V) (hAdj : G.Adj v z) (hv : swap v ≠ v) (hz : swap z ≠ z) :
      raw (swap v) ≠ raw (swap z) := by
    obtain ⟨t, ht, hV⟩ := hOrigin v hv
    obtain ⟨s, hs, hZ⟩ := hOrigin z hz
    intro hColor
    by_cases he : t = s
    · subst s
      rcases hEndpoints v t hV with hvEq | hvEq <;> rcases hEndpoints z t hZ with hzEq | hzEq
      · exact hAdj.ne (hvEq.trans hzEq.symm)
      · rw [hvEq, hzEq, hTargetSwap t ht, hDonorSwap t ht] at hColor
        exact (hSafe t ht).2.1 hColor.symm
      · rw [hvEq, hzEq, hDonorSwap t ht, hTargetSwap t ht] at hColor
        exact (hSafe t ht).2.1 hColor
      · exact hAdj.ne (hvEq.trans hzEq.symm)
    · exact hCompatible t ht s hs he (Or.inr ⟨_, hV, _, hZ, Or.inl ⟨hAdj, hColor⟩⟩)
  have hAgainstFixed (v z : V) (hAdj : G.Adj v z) (hv : swap v ≠ v) (hz : swap z = z) :
      paint z ≠ some (raw (swap v)) := by
    obtain ⟨t, ht, hV⟩ := hOrigin v hv
    have hOther : z ≠ partner t := by
      intro hEq
      rw [hEq, hDonorSwap t ht] at hz
      exact hOutside t ht (hz ▸ ht)
    exact (hSafe t ht).2.2 _ hV z hAdj hOther
  have hRejectPair (u v z : V) (hv : swap v ≠ v) (hz : swap z ≠ z)
      (hne : v ≠ z) (huv : G.Adj u v) (huz : G.Adj u z)
      (hcv : raw (swap v) = label u v) (hcz : raw (swap z) = label u z) : swap v = z := by
    obtain ⟨t, ht, hV⟩ := hOrigin v hv
    obtain ⟨s, hs, hZ⟩ := hOrigin z hz
    have he : t = s := by
      by_contra hDiff
      exact hCompatible t ht s hs hDiff (Or.inr ⟨_, hV, _, hZ, Or.inr ⟨u, huv, huz, hcv, hcz⟩⟩)
    subst s
    rcases hEndpoints v t hV with hvEq | hvEq <;> rcases hEndpoints z t hZ with hzEq | hzEq
    · exact (hne (hvEq.trans hzEq.symm)).elim
    · rw [hvEq, hzEq, hTargetSwap t ht]
    · rw [hvEq, hzEq, hDonorSwap t ht]
    · exact (hne (hvEq.trans hzEq.symm)).elim
  refine ⟨after, ?_, ?_, ?_, card_incomingRejects_kernelSwapPaint_le G label raw paint swap hRejectPair, ?_⟩
  · intro v z c hAdj hV hZ
    by_cases hv : swap v = v
    · rw [hOld v hv] at hV
      by_cases hz : swap z = z
      · exact hProper v z c hAdj hV ((hOld z hz).symm.trans hZ)
      · rw [hNew z hz] at hZ
        exact hAgainstFixed z v hAdj.symm hz hv (hV.trans hZ.symm)
    · rw [hNew v hv] at hV
      by_cases hz : swap z = z
      · exact hAgainstFixed v z hAdj hv hz ((hOld z hz).symm.trans (hZ.trans hV.symm))
      · rw [hNew z hz] at hZ
        exact hAdjColors v z hAdj hv hz (Option.some.inj (hV.trans hZ.symm))
  · intro t ht
    have hT := (hMoved t).mpr (Finset.mem_union_left _ ht)
    have hD := (hMoved (partner t)).mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
    exact ⟨(hNew t hT).trans (congrArg some (congrArg raw (hTargetSwap t ht))),
      (hNew _ hD).trans (congrArg some (congrArg raw (hDonorSwap t ht)))⟩
  · intro v hv
    exact hOld v (by_contra fun h => hv ((hMoved v).mp h))
  · intro ns
    apply changedColoredVertices_kernelSwapPaint_subset
    intro v a hv hColor
    rcases Finset.mem_union.mp ((hMoved v).mp hv) with hT | hD
    · exact (Option.some_ne_none _ (hColor.symm.trans (hTarget v hT))).elim
    · exact hD

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- Choose compatible donors and execute the swaps under per-coordinate
probability bounds. The output exhibits the actual within-paint changes. -/
theorem exists_bounded_swappedPaint (label : V → V → Fin (d + 1)) (raw : V → Fin (d + 1))
    (paint : V → Option (Fin (d + 1))) (hProper : Proper G paint)
    (targets : Finset V) (lists : targets → Finset V)
    (hTarget : ∀ t : targets, paint t.val = none)
    (hSafe : ∀ t : targets, ∀ w ∈ lists t, safe G raw paint t.val w)
    (bad : Finset ((targets × V) × (targets × V)))
    (hContains : badPairs G label raw targets lists ⊆ bad)
    (hDiff : ∀ a ∈ bad, a.1.1 ≠ a.2.1)
    (lower frequency loss : ℕ) (hLower : 0 < lower) (hSize : ∀ t, lower ≤ (lists t).card)
    (hFrequency : ∀ w, (Finset.univ.filter fun t => w ∈ lists t).card ≤ frequency)
    (p n load : ℝ) (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (hn : 0 ≤ n) (hnHalf : n ≤ 1 / 2)
    (hLoad : ∀ k : targets,
      ((Finset.univ.filter fun a : bad =>
        k = a.val.1.1 ∨ k = a.val.2.1).card : ℝ) * p +
      ((Finset.univ.filter fun v => (lists k ∩ G.neighborFinset v).Nonempty).card : ℝ) * n ≤ load)
    (hPair : (1 / (lower : ℝ)) ^ 2 ≤ p * Real.exp (-4 * load))
    (hNeighborhood : ∀ v, Real.exp ((Real.exp 1 - 1) *
      (((G.neighborFinset v).card : ℝ) * frequency / lower) - ((loss + 1 : ℕ) : ℝ)) ≤
        n * Real.exp (-2 * ((Finset.univ.filter fun t => (lists t ∩ G.neighborFinset v).Nonempty).card : ℝ) * load)) :
    ∃ (after : V → Option (Fin (d + 1))) (partner : V → V),
      Proper G after ∧ Set.InjOn partner (targets : Set V) ∧
      (∀ t : targets, partner t.val ∈ lists t ∧
        after t.val = some (raw (partner t.val)) ∧ after (partner t.val) = some (raw t.val)) ∧
      (∀ v ∉ targets ∪ targets.image partner, after v = paint v) ∧
      (∀ u, (incomingRejects G label after u).card ≤ (incomingRejects G label paint u).card + 2) ∧
      ∀ u, (changedColoredVertices (G.neighborFinset u) paint after).card ≤ loss := by
  classical
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  obtain ⟨chooseDonor, hList, hAvoid, hCount⟩ :=
    MolloyReed.exists_donorChoices_avoiding_pairs_and_overloads lists
      (fun t => Finset.card_pos.mp (hLower.trans_le (hSize t))) lower hLower hSize bad hDiff
      (fun v => G.neighborFinset v) (fun _ => ((loss + 1 : ℕ) : ℝ)) frequency
      (fun _ v _ => hFrequency v) p (fun _ => n) hp hpHalf (fun _ => hn) (fun _ => hnHalf) load
      (by simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] using hLoad)
      hPair hNeighborhood
  let partner (v : V) := if h : v ∈ targets then chooseDonor ⟨v, h⟩ else v
  have hAt (v : V) (h : v ∈ targets) : partner v = chooseDonor ⟨v, h⟩ := dif_pos h
  have hMember (t : V) (ht : t ∈ targets) : partner t ∈ lists ⟨t, ht⟩ := by
    rw [hAt t ht]
    exact hList ⟨t, ht⟩
  have hCompatible (t : V) (ht : t ∈ targets) (s : V) (hs : s ∈ targets) (hNe : t ≠ s) :
      ¬clash G label raw t (partner t) s (partner s) := by
    intro h
    let a : (targets × V) × (targets × V) := ((⟨t, ht⟩, partner t), (⟨s, hs⟩, partner s))
    have ha : a ∈ bad := by
      apply hContains
      simp only [a, badPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hEq => hNe (congrArg Subtype.val hEq), hMember t ht, hMember s hs, h⟩
    exact hAvoid a ha (hAt t ht).symm (hAt s hs).symm
  have hInjective : Set.InjOn partner (targets : Set V) := fun t ht s hs h => by
    by_contra hNe
    exact hCompatible t ht s hs hNe (Or.inl h)
  obtain ⟨after, ha, hAssignments, hOff, hRejects, hChange⟩ := exists_swappedPaint label raw paint
    hProper targets partner (fun t ht => hTarget ⟨t, ht⟩) (fun t ht => hSafe ⟨t, ht⟩ _ (hMember t ht)) hCompatible
  refine ⟨after, partner, ha, hInjective, fun t => ⟨hMember t.val t.property, hAssignments t.val t.property⟩,
    hOff, hRejects, fun u => ?_⟩
  have hNear : G.neighborFinset u ∩ targets.image partner ⊆
      (Finset.univ.filter fun t : targets => chooseDonor t ∈ G.neighborFinset u).image chooseDonor := by
    intro w hw
    obtain ⟨hN, hImage⟩ := Finset.mem_inter.mp hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hImage
    rw [hAt t ht] at hN ⊢
    exact Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩, rfl⟩
  have hNat : donorHitCount chooseDonor (G.neighborFinset u) < loss + 1 := by exact_mod_cast hCount u
  calc
    _ ≤ (G.neighborFinset u ∩ targets.image partner).card := Finset.card_le_card (hChange _)
    _ ≤ ((Finset.univ.filter fun t : targets => chooseDonor t ∈ G.neighborFinset u).image chooseDonor).card :=
      Finset.card_le_card hNear
    _ ≤ donorHitCount chooseDonor (G.neighborFinset u) := Finset.card_image_le
    _ ≤ loss := Nat.le_of_lt_succ hNat

end MolloyReed.KernelSwapInterface
