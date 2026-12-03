import Phase123Split
import Phase123PortableKernel

/-! The concrete Phase 3 donor lists satisfy the graph-only swap interface. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open DenseColoring KernelSwapInterface Sparsification

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

/-- A donor from the singleton kernel can be safely swapped with the
uncolored target. The flat contract checks old colors in all groups. -/
theorem safe_of_kernelSwapDonor (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (c : V → Option (Fin (d + 1))) (hRaw : Extends c (some ∘ P.classAssignmentVertexColor full))
    {j : P.Group} {kernel : Finset V} (hKernel : kernel ⊆ P.block j)
    (hSingle : ∀ v ∈ kernel, P.vertices (P.classOf v) = {v}) {t w : V} (ht : t ∈ kernel)
    (hUncolored : c t = none)
    (hw : w ∈ P.kernelSwapDonors label c c kernel t (P.classAssignmentVertexColor full t)) :
    safe G (P.classAssignmentVertexColor full) c t w := by
  let raw := P.classAssignmentVertexColor full
  let group (v : V) := (P.classOf v).1
  simp only [kernelSwapDonors, Finset.mem_filter, ← externalColorSafe_iff_notMem_externalColorList] at hw
  obtain ⟨hw, b, hPaint, hReceive, hGive⟩ := hw
  have hRawColor : raw w = b := Option.some.inj (hRaw w b hPaint)
  have htGroup : group t = j := (P.memBlock j t).mp (hKernel ht)
  have hwGroup : group w = j := (P.memBlock j w).mp (hKernel hw)
  have hSame (v z : V) (hv : v ∈ kernel) (hGroup : group v = group z) (hZ : c z = some (raw v)) :
      v = z := P.classAssignmentVertexColor_inj_of_singleton full (hSingle _ hv) hGroup
    (Option.some.inj (hRaw z (raw v) hZ)).symm
  have hDonor : c w = some (raw w) := hPaint.trans (congrArg some hRawColor.symm)
  refine ⟨hDonor, ?_, ?_⟩
  · intro h
    have hEq := P.classAssignmentVertexColor_inj_of_singleton full (hSingle _ ht)
      (htGroup.trans hwGroup.symm) h
    rw [hEq] at hUncolored
    exact Option.some_ne_none _ (hDonor.symm.trans hUncolored)
  · intro a ha z hAdj hz hColor
    have ha' : a = (t, raw w) ∨ a = (w, raw t) := by simpa [assignments, raw] using ha
    rcases ha' with rfl | rfl
    · by_cases hG : group t = group z
      · exact hz (hSame w z hw (hwGroup.trans (htGroup.symm.trans hG)) hColor).symm
      · exact (hGive z hAdj hG).1 (hColor.trans (congrArg some hRawColor))
    · by_cases hG : group w = group z
      · exact Option.some_ne_none _ (hColor.symm.trans ((hSame t z ht (htGroup.trans (hwGroup.symm.trans hG))
          hColor) ▸ hUncolored))
      · exact (hReceive z hAdj hG).1 hColor

/-- A same-block collision always reuses a donor or an endpoint.
Distinct kernel targets and their colored donors can intersect only by
reusing a donor, so the flat and partitioned bad-pair budgets agree. -/
theorem badPairs_subset_forbiddenKernelDonorPairs (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (c : V → Option (Fin (d + 1)))
    (kernel : P.Group → Finset V) (hKernel : ∀ j, kernel j ⊆ P.block j)
    (hSingle : ∀ j v, v ∈ kernel j → P.vertices (P.classOf v) = {v})
    (targets : Finset V)
    (hTarget : ∀ t : targets, t.val ∈ kernel (P.classOf t.val).1 ∧ c t.val = none)
    (lists : targets → Finset V)
    (hLists : ∀ t : targets, lists t ⊆ P.kernelSwapDonors label c c (kernel (P.classOf t.val).1)
      t.val (P.classAssignmentVertexColor full t.val)) :
    badPairs G label (P.classAssignmentVertexColor full) targets lists ⊆
      P.forbiddenKernelDonorPairs label (P.classAssignmentVertexColor full) targets lists := by
  classical
  let raw := P.classAssignmentVertexColor full
  let group (v : V) := (P.classOf v).1
  rintro ⟨⟨t, w⟩, ⟨s, z⟩⟩ h
  simp only [badPairs, forbiddenKernelDonorPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  obtain ⟨hne, hw, hz, hBad⟩ := h
  refine ⟨hne, hw, hz, ?_⟩
  have hWmem := (Finset.mem_filter.mp (hLists t hw)).1
  have hZmem := (Finset.mem_filter.mp (hLists s hz)).1
  have hWgroup : group w = group t.val := (P.memBlock _ _).mp (hKernel _ hWmem)
  have hZgroup : group z = group s.val := (P.memBlock _ _).mp (hKernel _ hZmem)
  have hWcolor : c w ≠ none := by
    obtain ⟨b, hb, _, _⟩ := (Finset.mem_filter.mp (hLists t hw)).2
    rw [hb]
    exact Option.some_ne_none _
  have hZcolor : c z ≠ none := by
    obtain ⟨b, hb, _, _⟩ := (Finset.mem_filter.mp (hLists s hz)).2
    rw [hb]
    exact Option.some_ne_none _
  rcases hBad with hDup | ⟨a, ha, b, hb, hAdj | hReject⟩
  · exact Or.inl hDup
  · by_cases hGroup : group a.1 = group b.1
    · have ha' : a = (t.val, raw w) ∨ a = (w, raw t.val) := by simpa [assignments, raw] using ha
      have hb' : b = (s.val, raw z) ∨ b = (z, raw s.val) := by simpa [assignments, raw] using hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact Or.inl (P.classAssignmentVertexColor_inj_of_singleton full (hSingle _ _ hWmem)
          (hWgroup.trans (hGroup.trans hZgroup.symm)) hAdj.2)
      · have he := P.classAssignmentVertexColor_inj_of_singleton full (hSingle _ _ hWmem)
          (hWgroup.trans (hGroup.trans hZgroup)) hAdj.2
        exact (hWcolor (he.symm ▸ (hTarget s).2)).elim
      · have he := P.classAssignmentVertexColor_inj_of_singleton full (hSingle _ _ (hTarget t).1)
          (hWgroup.symm.trans (hGroup.trans hZgroup.symm)) hAdj.2
        exact (hZcolor (he ▸ (hTarget t).2)).elim
      · exact (hne (Subtype.ext (P.classAssignmentVertexColor_inj_of_singleton full
          (hSingle _ _ (hTarget t).1) (hWgroup.symm.trans (hGroup.trans hZgroup)) hAdj.2))).elim
    · exact Or.inr ⟨a, ha, b, hb, Or.inl ⟨hAdj.1, hGroup, hAdj.2⟩⟩
  · exact Or.inr ⟨a, ha, b, hb, Or.inr hReject⟩

set_option maxHeartbeats 1000000 in
/-- The donor-count and loss budgets of the research handoff certify the
explicit local-lemma premises of the portable kernel theorem. -/
theorem kernel_of_donor_pools (portable : Phase123PortableKernel.H2)
    (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (hLabel : ∀ u, Set.InjOn (label u) (G.neighborSet u))
    (hSymm : ∀ u v, G.Adj u v → label u v = label v u)
    (c : V → Option (Fin (d + 1))) (hRaw : Extends c (some ∘ P.classAssignmentVertexColor full))
    (hProper : Proper G c) (kernel : P.Group → Finset V) (hKernel : ∀ j, kernel j ⊆ P.block j)
    (hSingle : ∀ j v, v ∈ kernel j → P.vertices (P.classOf v) = {v})
    (T : Finset V) (hTarget : ∀ t : T, t.val ∈ kernel (P.classOf t.val).1 ∧ c t.val = none)
    (lower perBlock external loss : ℕ) (hd : 0 < d)
    (hPool : ∀ t : T, lower ≤
      (P.kernelSwapDonors label c c (kernel (P.classOf t.val).1) t.val
        (P.classAssignmentVertexColor full t.val)).card)
    (hPerBlock : ∀ j, (P.block j ∩ T).card ≤ perBlock)
    (hDegree : ∀ j v, v ∈ kernel j → outsideDegree G (P.block j) v ≤ external)
    (hMaxDegree : ∀ v, (G.neighborFinset v).card ≤ d)
    (hList : 8 * (4 * (5 * perBlock + 4 * external) + 1) ≤ lower)
    (hLoss : (Real.exp 1 - 1) * ((d : ℝ) * perBlock / lower) +
      2 * ((d * perBlock : ℕ) : ℝ) * (((4 * (5 * perBlock + 4 * external) + 1 : ℕ) : ℝ) / lower) +
      Real.log ((lower : ℝ) ^ 2 * d) ≤ ((loss + 1 : ℕ) : ℝ)) :
    ∃ f, Proper G f ∧ (∀ v ∈ T, f v ≠ none) ∧
      (∀ u, (incomingRejects G label f u).card ≤ (incomingRejects G label c u).card + 2) ∧
      (∀ u, (MolloyReed.changedColoredVertices (G.neighborFinset u) c f).card ≤ loss) ∧
      P.RealizesKernelSwaps (P.classAssignmentVertexColor full) T c f := by
  classical
  let r := P.classAssignmentVertexColor full
  choose lists hLists hCard using fun t => Finset.exists_subset_card_eq (hPool t)
  let F := P.forbiddenKernelDonorPairs label r T lists
  have hSafe (t : T) (w : V) (hw : w ∈ lists t) :=
    P.safe_of_kernelSwapDonor label full c hRaw (hKernel _) (hSingle _) (hTarget t).1
      (hTarget t).2 (hLists t hw)
  have hCover := P.badPairs_subset_forbiddenKernelDonorPairs label full c kernel hKernel hSingle
    T hTarget lists hLists
  have hFreq (v : V) : (Finset.univ.filter fun t => v ∈ lists t).card ≤ perBlock :=
    (P.card_kernelDonorListsContaining_le label full c kernel hKernel T lists hLists v).trans (hPerBlock _)
  obtain ⟨p, n, z, hp, hpHalf, hn, hnHalf, hLoad, hPairBound, hNeighborhoodBound⟩ :=
    exists_equalDonorList_weights d lower perBlock external loss hd hList hLoss
  have hz : 0 ≤ z := (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp)
    (mul_nonneg (Nat.cast_nonneg _) hn)).trans hLoad
  have hPairCount (t : T) :
      (Finset.univ.filter fun a : F => t = a.val.1.1 ∨ t = a.val.2.1).card ≤
        2 * lower * (5 * perBlock + 4 * external) := by
    rw [← hCard t]
    exact P.card_forbiddenKernelDonorPairs_incident_le label r T lists _ t
      (P.card_forbiddenKernelDonorPartners_le label full hLabel hSymm c hRaw kernel hKernel hSingle
        T (fun t => (hTarget t).1) lists hLists perBlock external hPerBlock hDegree t)
  have hLoad' (t : T) :
      ((Finset.univ.filter fun a : F => t = a.val.1.1 ∨ t = a.val.2.1).card : ℝ) * p +
      ((Finset.univ.filter fun v => (lists t ∩ G.neighborFinset v).Nonempty).card : ℝ) * n ≤ z := by
    have hTests := card_donorNeighborhoodTests_le (lists t) hMaxDegree
    rw [hCard t] at hTests
    exact (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hPairCount t) hp)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hTests) hn)).trans hLoad
  have hNeighborhood (v : V) :
      Real.exp ((Real.exp 1 - 1) * (((G.neighborFinset v).card : ℝ) * perBlock / lower) -
          ((loss + 1 : ℕ) : ℝ)) ≤
        n * Real.exp (-2 * ((Finset.univ.filter fun t =>
          (lists t ∩ G.neighborFinset v).Nonempty).card : ℝ) * z) := by
    have hSupport := (card_donorListsAffectingNeighborhood_le lists v perBlock
      (fun w _ => hFreq w)).trans (Nat.mul_le_mul_right perBlock (hMaxDegree v))
    have hSupportReal : ((Finset.univ.filter fun t =>
        (lists t ∩ G.neighborFinset v).Nonempty).card : ℝ) ≤ ((d * perBlock : ℕ) : ℝ) := by
      exact_mod_cast hSupport
    have hDegreeReal : ((G.neighborFinset v).card : ℝ) ≤ d := by exact_mod_cast hMaxDegree v
    have hExpOne : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
    refine le_trans (Real.exp_le_exp.mpr ?_) (hNeighborhoodBound.trans ?_)
    · gcongr
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn
      have hOrder := mul_le_mul_of_nonneg_right hSupportReal hz
      linarith
  have hDistinctPairs (a : (T × V) × (T × V)) (ha : a ∈ F) : a.1.1 ≠ a.2.1 :=
    (Finset.mem_filter.mp ha).2.1
  have hPair (t u : T) (htu : t ≠ u) (w : V) (hw : w ∈ lists t) (v : V) (hv : v ∈ lists u)
      (hc : clash G label r t w u v) : ((t, w), (u, v)) ∈ F :=
    hCover (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htu, hw, hv, hc⟩)
  unfold Phase123PortableKernel.H2 at portable
  have hFlat := portable (V := V) G d c r label T lists F lower perBlock loss p n z hProper
    (fun t => (hTarget t).2) hSafe hDistinctPairs hPair
    (by omega) (fun t => (hCard t).ge) hFreq hp hpHalf hn hnHalf hLoad' hPairBound hNeighborhood
  obtain ⟨f, w, hP, hDistinct, hSwap, hKeep, hReject, hChanged⟩ := hFlat
  refine ⟨f, hP, fun t ht => Option.ne_none_iff_exists.mpr ⟨_, (hSwap ⟨t, ht⟩).2.1.symm⟩,
    hReject, ?_, ⟨w, hDistinct, ?_, hKeep⟩⟩
  · intro u
    have hSame : ((G.neighborFinset u).filter fun v => ∃ a, c v = some a ∧ f v ≠ some a) =
        changedColoredVertices (G.neighborFinset u) c f := by
      ext v
      simp only [changedColoredVertices, Finset.mem_filter]
    exact hSame ▸ hChanged u
  · intro t ht
    obtain ⟨hw, hFt, hFw⟩ := hSwap ⟨t, ht⟩
    have hDonor := (Finset.mem_filter.mp (hLists ⟨t, ht⟩ hw)).1
    exact ⟨(P.memBlock _ _).mp (hKernel _ hDonor), (hSafe ⟨t, ht⟩ _ hw).1, hFt, hFw⟩

end MolloyReed.RandomClassColors.InitialClassPartition

namespace MolloyReed.Phase123Split

open RandomClassColors RandomClassColors.InitialClassPartition DenseColoring

set_option maxHeartbeats 1000000 in
/-- The graph-only kernel theorem can replace the partition-specific proof
in the composition to the registered Phases 1–3 hypothesis. -/
theorem kernel_of_portable (portable : Phase123PortableKernel.H2) : H2 := by
  classical
  intro V _ _ G _ d hd reg label B hLabel hSymm h
  let P := h.P
  let group (v : V) := (P.classOf v).1
  let T := P.selectedKernelTargets h.blocks h.kernel h.paint
  have hMem {v : V} (hv : v ∈ T) : group v ∈ h.blocks ∧ v ∈ h.kernel (group v) ∧ h.paint v = none := by
    simpa only [T, selectedKernelTargets, Finset.mem_filter, Finset.mem_univ, true_and] using hv
  have hPerBlock (j : P.Group) : (P.block j ∩ T).card ≤ h.perBlock := by
    by_cases hj : j ∈ h.blocks
    · refine (Finset.card_le_card (t := (h.kernel j).filter fun v => h.paint v = none) ?_).trans
        (h.kernel_uncolored j hj)
      intro v hv
      obtain ⟨hv, hT⟩ := Finset.mem_inter.mp hv
      have hSame : group v = j := (P.memBlock j v).mp hv
      exact Finset.mem_filter.mpr ⟨hSame ▸ (hMem hT).2.1, (hMem hT).2.2⟩
    · have hEmpty : P.block j ∩ T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv, hT⟩ := Finset.mem_inter.mp hv
        exact hj (((P.memBlock j v).mp hv) ▸ (hMem hT).1)
      simp [hEmpty]
  have hPool (t : T) : h.lower ≤
      (P.kernelSwapDonors label h.paint h.paint (h.kernel (group t.val)) t.val
        (P.classAssignmentVertexColor h.full t.val)).card := by
    have hj := (hMem t.property).1
    exact P.le_card_kernelSwapDonors_of_highIncidence_rules reg label h.full hSymm h.paint h.raw
      h.gap h.limit h.limit_le (group t.val) (h.dense _ hj) (h.nearFull _ hj) (h.kernel _)
      (h.kernel_subset _) (h.singleton _) (h.kernel_size _ hj) t.val ((P.memBlock _ _).mpr rfl)
      (P.classAssignmentVertexColor h.full t.val) (h.allowed _ _) h.b h.minLabelUse h.lower
      h.perBlock h.coverage h.external (h.kernel_uncolored _ hj) (h.lowCoverage _ hj _)
      (fun u hu v hv huc hvc => P.class_eq_of_highIncidenceProper h.blocks label h.b h.minLabelUse h.paint
        h.highIncidence (group t.val) hj u v hu hv _ huc hvc)
      (fun hc w hw => P.ne_some_of_highIncidenceProper h.blocks label h.b h.minLabelUse h.paint
        h.highIncidence (group t.val) hj w hw _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
      (h.external_le _ _ (hMem t.property).2.1) h.moderateBudget h.rareBudget
  obtain ⟨f, hP, hFill, hReject, hChanges, hSwaps⟩ := P.kernel_of_donor_pools portable label h.full
    hLabel hSymm h.paint h.raw h.proper h.kernel h.kernel_subset h.singleton T (fun t => (hMem t.property).2)
    h.lower h.perBlock h.external h.kernelLoss hd hPool hPerBlock h.external_le
    (fun v => (reg.degree_eq v).le) h.listBudget h.lossBudget
  refine ⟨f, hP, ?_, hReject, hChanges, hSwaps⟩
  intro j hj v hv hc
  have hSame : group v = j := (P.memBlock j v).mp (h.kernel_subset j hv)
  apply hFill v
  simp only [T, selectedKernelTargets, Finset.mem_filter, Finset.mem_univ, true_and]
  change group v ∈ h.blocks ∧ v ∈ h.kernel (group v) ∧ h.paint v = none
  rw [hSame]
  exact ⟨hj, hv, hc⟩

theorem compose_portable (first : H1) (kernel : Phase123PortableKernel.H2) (last : H3) :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H1 :=
  main first (kernel_of_portable kernel) last

end MolloyReed.Phase123Split
