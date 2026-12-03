import InitialRejects

/-! A colored vertex can be lost to a fixed color ban or to a same-color peer.
Disjoint pairs of classes witness many simultaneous peer conflicts. -/

namespace MolloyReed.InitialRejects

open MeasureTheory

variable {Ω A C E : Type*} [MeasurableSpace Ω]

open scoped Classical in
/-- Fixed bans witness losses through distinct class–color prescriptions. -/
theorem measureReal_many_bannedColorHits_le [DecidableEq A] [Nonempty C]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → A → Option C)
    (q : ℝ) (hq : 0 ≤ q) (hPaint : PrescriptionBound law paint q)
    (marks : Finset (A × C)) (k : ℕ) :
    law.real {ω | k ≤ (realizedRejects marks Prod.fst Prod.snd paint ω).card} ≤
      (marks.card.choose k : ℝ) * q ^ k := by
  classical
  have hCap (ω : Ω) (a : A) :
      ((realizedRejects marks Prod.fst Prod.snd paint ω).filter fun e => e.1 = a).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨heHit, ha⟩ := Finset.mem_filter.mp he
    obtain ⟨hfHit, hb⟩ := Finset.mem_filter.mp hf
    have hab := ha.trans hb.symm
    have hE := (Finset.mem_filter.mp heHit).2
    have hF := (Finset.mem_filter.mp hfHit).2
    rw [hab] at hE
    exact Prod.ext hab (Option.some.inj (hE.symm.trans hF))
  simpa only [Finset.notMem_empty, not_false_eq_true, true_implies, Finset.card_empty,
    zero_add, one_mul, false_implies, implies_true, true_and] using
    measureReal_prescription_and_rejects_le law paint q hq hPaint ∅ (fun _ => Classical.arbitrary C)
      marks Prod.fst Prod.snd 1 k (by decide) (fun _ _ => Finset.notMem_empty _) hCap

open scoped Classical in
/-- If a chosen witness overlaps at most `capacity` witnesses, greedily
select disjoint witnesses from any sufficiently large family. -/
theorem exists_pairwiseDisjoint_witnesses [DecidableEq E] [DecidableEq A]
    (support : E → Finset A) (witnesses : Finset E)
    (capacity k : ℕ) (hCap : 0 < capacity)
    (hOverlap : ∀ e ∈ witnesses, (witnesses.filter fun f => ¬Disjoint (support e) (support f)).card ≤ capacity)
    (hSize : k * capacity ≤ witnesses.card) :
    ∃ chosen ⊆ witnesses, chosen.card = k ∧ (chosen : Set E).PairwiseDisjoint support := by
  classical
  induction k generalizing witnesses with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, rfl, fun _ hu => (Finset.notMem_empty _ hu).elim⟩
  | succ k ih =>
    have hNonempty : witnesses.Nonempty := Finset.card_pos.mp
      ((Nat.mul_pos (Nat.succ_pos _) hCap).trans_le hSize)
    obtain ⟨e, he⟩ := hNonempty
    let remaining := witnesses.filter fun f => f ≠ e ∧ Disjoint (support e) (support f)
    have hBudget : witnesses.card ≤ remaining.card + capacity := by
      have hNot : (witnesses.filter fun f => ¬(f ≠ e ∧ Disjoint (support e) (support f))).card ≤ capacity := by
        by_cases hEmpty : support e = ∅
        · have hSub : (witnesses.filter fun f => ¬(f ≠ e ∧ Disjoint (support e) (support f))) ⊆ {e} := by
            intro f hf
            simpa [hEmpty] using (Finset.mem_filter.mp hf).2
          exact (Finset.card_le_card hSub).trans (by
            rw [Finset.card_singleton]
            exact Nat.succ_le_of_lt hCap)
        · apply (Finset.card_le_card (t := witnesses.filter fun f => ¬Disjoint (support e) (support f)) ?_).trans
            (hOverlap e he)
          intro f hf
          obtain ⟨hf, hNo⟩ := Finset.mem_filter.mp hf
          refine Finset.mem_filter.mpr ⟨hf, fun hApart => hNo ⟨?_, hApart⟩⟩
          rintro rfl
          exact hEmpty (by simpa using hApart)
      have hCard := Finset.card_filter_add_card_filter_not (s := witnesses)
        (fun f => f ≠ e ∧ Disjoint (support e) (support f))
      change remaining.card + _ = _ at hCard
      omega
    have hRem : k * capacity ≤ remaining.card := by
      rw [Nat.succ_mul] at hSize
      omega
    have hSub : remaining ⊆ witnesses := Finset.filter_subset _ _
    obtain ⟨chosen, hChosen, hCard, hDisjoint⟩ := ih remaining
      (fun f hf => (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans
        (hOverlap f (hSub hf))) hRem
    have hNot : e ∉ chosen := fun h => (Finset.mem_filter.mp (hChosen h)).2.1 rfl
    refine ⟨insert e chosen, Finset.insert_subset_iff.mpr ⟨he, hChosen.trans hSub⟩,
      by rw [Finset.card_insert_of_notMem hNot, hCard], ?_⟩
    intro f hf g hg hfg
    change f ∈ insert e chosen at hf
    change g ∈ insert e chosen at hg
    rcases Finset.mem_insert.mp hf with hfEq | hfIn
    · rw [hfEq]
      rcases Finset.mem_insert.mp hg with hgEq | hgIn
      · exact (hfg (hfEq.trans hgEq.symm)).elim
      · exact (Finset.mem_filter.mp (hChosen hgIn)).2.2
    · rcases Finset.mem_insert.mp hg with hgEq | hgIn
      · rw [hgEq]
        exact (Finset.mem_filter.mp (hChosen hfIn)).2.2.symm
      · exact hDisjoint hfIn hgIn hfg

/-- The pairs whose two classes both receive the same color. -/
noncomputable def realizedSameColorPairs (edges : Finset (A × A)) (paint : Ω → A → Option C) (ω : Ω) :
    Finset (A × A) :=
  open Classical in
  edges.filter fun e => ∃ c, paint ω e.1 = some c ∧ paint ω e.2 = some c

open Classical in
/-- Each disjoint realized pair prescribes its color at two distinct
classes. A union bound ranges over the pair set and its colors. -/
theorem measureReal_many_sameColorPairs_le [DecidableEq A] [Fintype C] [Nonempty C]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → A → Option C)
    (q : ℝ) (hPaint : PrescriptionBound law paint q)
    (edges : Finset (A × A)) (hLoopless : ∀ e ∈ edges, e.1 ≠ e.2)
    (capacity k : ℕ) (hCap : 0 < capacity)
    (hOverlap : ∀ e ∈ edges,
      (edges.filter fun f => ¬Disjoint ({e.1, e.2} : Finset A) {f.1, f.2}).card ≤ capacity) :
    law.real {ω | k * capacity ≤ (realizedSameColorPairs edges paint ω).card} ≤
      (edges.card.choose k : ℝ) * ((Fintype.card C : ℝ) * q ^ 2) ^ k := by
  classical
  let support (e : A × A) : Finset A := {e.1, e.2}
  let candidates := (edges.powersetCard k).filter
    fun B : Finset (A × A) => (B : Set (A × A)).PairwiseDisjoint support
  let event (B : Finset (A × A)) : Set Ω := {ω |
    ∀ e ∈ B, ∃ c, paint ω e.1 = some c ∧ paint ω e.2 = some c}
  have hCover : {ω | k * capacity ≤ (realizedSameColorPairs edges paint ω).card} ⊆
      ⋃ B ∈ candidates, event B := by
    intro ω hω
    let realized := realizedSameColorPairs edges paint ω
    have hSub : realized ⊆ edges := Finset.filter_subset _ _
    obtain ⟨B, hB, hCard, hDisjoint⟩ :=
      exists_pairwiseDisjoint_witnesses support realized capacity k hCap
        (fun e he => (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans
          (hOverlap e (hSub he))) hω
    refine Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hB.trans hSub, hCard⟩, hDisjoint⟩, ?_⟩⟩
    exact fun e he => (Finset.mem_filter.mp (hB he)).2
  have hBound (B : Finset (A × A)) (hB : B ∈ candidates) :
      law.real (event B) ≤ ((Fintype.card C : ℝ) * q ^ 2) ^ k := by
    obtain ⟨hB, hDisjoint⟩ := Finset.mem_filter.mp hB
    obtain ⟨hInside, hCard⟩ := Finset.mem_powersetCard.mp hB
    let allSites := B.biUnion support
    have hSitesCard : allSites.card = 2 * k := calc
      _ = ∑ e ∈ B, (support e).card := Finset.card_biUnion hDisjoint
      _ = ∑ _ ∈ B, 2 := Finset.sum_congr rfl fun e he => by
        simp [support, hLoopless e (hInside he)]
      _ = 2 * k := by simp [hCard, Nat.mul_comm]
    let colored (colors : B → C) : Set Ω := {ω |
      ∀ e : B, paint ω e.val.1 = some (colors e) ∧ paint ω e.val.2 = some (colors e)}
    have hUnion : event B ⊆ ⋃ colors ∈ (Finset.univ : Finset (B → C)), colored colors := by
      intro ω hω
      choose colors hColors using fun e : B => hω e.val e.property
      exact Set.mem_iUnion.mpr ⟨colors, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hColors⟩⟩
    have hColored (colors : B → C) : law.real (colored colors) ≤ q ^ (2 * k) := by
      let desired (a : A) : C := if h : ∃ e : B, a ∈ support e.val then colors (Classical.choose h)
        else Classical.arbitrary C
      have hContained : colored colors ⊆ {ω | ∀ a ∈ allSites, paint ω a = some (desired a)} := by
        intro ω hω a ha
        obtain ⟨e, he, ha⟩ := Finset.mem_biUnion.mp ha
        have h : ∃ e : B, a ∈ support e.val := ⟨⟨e, he⟩, ha⟩
        have hChosen : a ∈ support (Classical.choose h).val := Classical.choose_spec h
        rw [show desired a = colors (Classical.choose h) from dif_pos h]
        rcases Finset.mem_insert.mp hChosen with heq | heq
        · exact (congrArg (paint ω) heq).trans (hω (Classical.choose h)).1
        · exact (congrArg (paint ω) (Finset.mem_singleton.mp heq)).trans (hω (Classical.choose h)).2
      exact (measureReal_mono hContained (measure_ne_top _ _)).trans (hSitesCard ▸ hPaint allSites desired)
    calc
      _ ≤ law.real (⋃ colors ∈ (Finset.univ : Finset (B → C)), colored colors) :=
        measureReal_mono hUnion (measure_ne_top _ _)
      _ ≤ ∑ colors : B → C, law.real (colored colors) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ : B → C, q ^ (2 * k) := Finset.sum_le_sum fun colors _ => hColored colors
      _ = _ := by simp [hCard, pow_mul, mul_pow, nsmul_eq_mul]
  refine ((measureReal_mono hCover (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le candidates event)).trans ?_
  have hCount : candidates.card ≤ edges.card.choose k :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard _ _)
  calc
    _ ≤ ∑ _ ∈ candidates, ((Fintype.card C : ℝ) * q ^ 2) ^ k := Finset.sum_le_sum hBound
    _ = (candidates.card : ℝ) * ((Fintype.card C : ℝ) * q ^ 2) ^ k := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) (by positivity)

end MolloyReed.InitialRejects
