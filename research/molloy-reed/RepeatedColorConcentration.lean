import InitialRepeatedColors
import FiniteExposureMartingale
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Expected effects of changing colors outside the neighborhood in the
Molloy–Reed initial coloring. -/

namespace MolloyReed.RandomClassColors

section GroupRequests

variable {J : Type*} {A C : J → Type*} [∀ j, DecidableEq (C j)]

/-- One color request for every specified slot in each group. -/
abbrev GroupRequests (slots : ∀ j, List (A j)) := ∀ j, Fin (slots j).length → C j

/-- Recolor the groups independently using their respective requests. -/
def recolorGroups (f : ∀ j, A j ↪ C j) (slots : ∀ j, List (A j))
    (requests : GroupRequests (C := C) slots) (j : J) : A j ↪ C j :=
  forceColorSequence (f j) (slots j) (requests j)

variable [Fintype J] [DecidableEq J] [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
variable [∀ j, DecidableEq (A j)] {P : Type*} [DecidableEq P]

/-- The two endpoints and the source of the target color use different
coordinates of the uniform product of requests. -/
theorem finiteAverage_recolorGroups_pair_eq_target_le (color : ∀ j, C j ↪ P)
    (f : ∀ j, A j ↪ C j) (slots : ∀ j, List (A j)) {i k j : J}
    (hki : k ≠ i) (hji : j ≠ i) (hjk : j ≠ k) (s : A i) (t : A k)
    (hs : s ∈ slots i) (ht : t ∈ slots k) (target : (Fin (slots j).length → C j) → P) :
    finiteAverage (fun r : GroupRequests (C := C) slots =>
      if color i (recolorGroups f slots r i s) = target (r j) ∧
        color k (recolorGroups f slots r k t) = target (r j) then (1 : ℝ) else 0) ≤
      (2 / (Fintype.card (C i) : ℝ)) * (2 / (Fintype.card (C k) : ℝ)) := by
  let R (l : J) := Fin (slots l).length → C l
  let k' : {l : J // l ≠ i} := ⟨k, hki⟩
  let j' : {l : J // l ≠ i} := ⟨j, hji⟩
  have hjk' : j' ≠ k' := fun h => hjk (congrArg Subtype.val h)
  let D := ∀ l : {l : {l : J // l ≠ i} // l ≠ k'}, R l.val.val
  let _ : Fintype D := inferInstanceAs (Fintype (∀ l : {l : {l : J // l ≠ i} // l ≠ k'}, R l.val.val))
  let _ : Nonempty D := inferInstanceAs (Nonempty (∀ l : {l : {l : J // l ≠ i} // l ≠ k'}, R l.val.val))
  let e : (∀ l, R l) ≃ D × (R i × R k) :=
    (Equiv.piSplitAt i R).trans ((Equiv.refl (R i)).prodCongr
      (Equiv.piSplitAt k' fun l => R l.val)) |>.trans
        ((Equiv.prodAssoc (R i) (R k) D).symm.trans (Equiv.prodComm (R i × R k) D))
  let target' (d : D) := target (d ⟨j', hjk'⟩)
  let stat (p : D × (R i × R k)) :=
    if color i (forceColorSequence (f i) (slots i) p.2.1 s) = target' p.1 ∧
      color k (forceColorSequence (f k) (slots k) p.2.2 t) = target' p.1 then (1 : ℝ) else 0
  change finiteAverage (fun r => stat (e r)) ≤ _
  rw [finiteAverage_comp_equiv stat e]
  exact finiteAverage_recoloredPair_eq_target_le (color i) (color k) (f i) (f k)
    (slots i) (slots k) s t hs ht target'

/-- The eligible pairs for which a specified slot can block a repetition. -/
noncomputable def blockingPairs (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (j : J) (w : A j) :
    Finset (Sigma A × Sigma A) :=
  open Classical in
  pairs.filter fun p => j ≠ p.1.1 ∧ j ≠ p.2.1 ∧ w ∈ blocked p j

omit [Fintype J] in
theorem mem_blockingPairs {pairs : Finset (Sigma A × Sigma A)}
    {blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)} {j : J} {w : A j}
    {p : Sigma A × Sigma A} :
    p ∈ blockingPairs pairs blocked j w ↔ p ∈ pairs ∧ j ≠ p.1.1 ∧ j ≠ p.2.1 ∧ w ∈ blocked p j := by
  simp only [blockingPairs, Finset.mem_filter]

/-- Sum of the pair probability bounds for the old and new colors at a slot. -/
noncomputable def blockingWeight (C : J → Type*) [∀ k, Fintype (C k)]
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (j : J) (w : A j) : ℝ :=
  ∑ p ∈ blockingPairs pairs blocked j w,
    2 * ((2 / (Fintype.card (C p.1.1) : ℝ)) * (2 / (Fintype.card (C p.2.1) : ℝ)))

/-- The mean number of affected pairs is bounded by summing each possible
blocking witness, once for its old color and once for its new color. -/
theorem finiteAverage_card_affectedCleanPairs_le (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (f g : ∀ j, A j ↪ C j) (slots : ∀ j, List (A j)) (j : J) (affected : Finset (A j))
    (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (endpoints : ∀ p ∈ pairs, p.1.2 ∈ slots p.1.1 ∧ p.2.2 ∈ slots p.2.1) :
    finiteAverage (fun r : GroupRequests (C := C) slots =>
      ((affectedCleanPairs color pairs blocked (recolorGroups f slots r)
        (recolorGroups g slots r) j affected).card : ℝ)) ≤
      ∑ w ∈ affected, blockingWeight C pairs blocked j w := by
  classical
  let hue (r : GroupRequests (C := C) slots) (x : Sigma A) := color x.1 (recolorGroups f slots r x.1 x.2)
  let old (r : GroupRequests (C := C) slots) (w : A j) := color j (recolorGroups f slots r j w)
  let new (r : GroupRequests (C := C) slots) (w : A j) := color j (recolorGroups g slots r j w)
  let hit (r : GroupRequests (C := C) slots) (p : Sigma A × Sigma A) (a : P) : ℝ :=
    if hue r p.1 = a ∧ hue r p.2 = a then 1 else 0
  have hCount (r : GroupRequests (C := C) slots) :
      ((affectedCleanPairs color pairs blocked (recolorGroups f slots r)
        (recolorGroups g slots r) j affected).card : ℝ) ≤
        ∑ w ∈ affected, ∑ p ∈ blockingPairs pairs blocked j w, (hit r p (old r w) + hit r p (new r w)) := by
    let witness (w : A j) := (blockingPairs pairs blocked j w).filter fun p =>
      hue r p.1 = hue r p.2 ∧ (old r w = hue r p.1 ∨ new r w = hue r p.1)
    have hSubset : affectedCleanPairs color pairs blocked (recolorGroups f slots r)
        (recolorGroups g slots r) j affected ⊆ affected.biUnion witness := by
      intro p hp
      simp only [affectedCleanPairs, Finset.mem_filter] at hp
      obtain ⟨hpairs, hi, hk, hcolors, w, hw, hblock, hhit⟩ := hp
      refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
      exact Finset.mem_filter.mpr ⟨mem_blockingPairs.mpr ⟨hpairs, hi, hk, hblock⟩, hcolors, hhit⟩
    calc
      _ ≤ ((affected.biUnion witness).card : ℝ) := by exact_mod_cast Finset.card_le_card hSubset
      _ ≤ ∑ w ∈ affected, ((witness w).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro w _
        rw [show ((witness w).card : ℝ) = ∑ p ∈ blockingPairs pairs blocked j w,
            (if hue r p.1 = hue r p.2 ∧ (old r w = hue r p.1 ∨ new r w = hue r p.1) then 1 else 0) from
          (Finset.sum_boole _ _).symm]
        apply Finset.sum_le_sum
        intro p _
        unfold hit
        by_cases h : hue r p.1 = hue r p.2 ∧ (old r w = hue r p.1 ∨ new r w = hue r p.1)
        · rw [if_pos h]
          obtain ⟨hEq, hOld | hNew⟩ := h
          · have hHit : hue r p.1 = old r w ∧ hue r p.2 = old r w := ⟨hOld.symm, hEq.symm.trans hOld.symm⟩
            rw [if_pos hHit]
            split_ifs <;> norm_num
          · have hHit : hue r p.1 = new r w ∧ hue r p.2 = new r w := ⟨hNew.symm, hEq.symm.trans hNew.symm⟩
            rw [if_pos hHit]
            split_ifs <;> norm_num
        · rw [if_neg h]
          split_ifs <;> norm_num
  refine (finiteAverage_mono hCount).trans ?_
  unfold blockingWeight
  rw [finiteAverage_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [finiteAverage_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpairs, hji, hjk, _⟩ := mem_blockingPairs.mp hp
  obtain ⟨hs, ht⟩ := endpoints p hpairs
  have hki := (different p hpairs).symm
  rw [finiteAverage_add, two_mul]
  exact add_le_add
    (finiteAverage_recolorGroups_pair_eq_target_le color f slots hki hji hjk _ _ hs ht
      (fun r => color j (forceColorSequence (f j) (slots j) r w)))
    (finiteAverage_recolorGroups_pair_eq_target_le color f slots hki hji hjk _ _ hs ht
      (fun r => color j (forceColorSequence (g j) (slots j) r w)))

/-- Swapping two slots outside the neighborhood before the independent
recoloring changes the mean repeated-color count by at most the combined
blocking incidences of the two slots, weighted by the pair probabilities. -/
theorem finiteAverage_abs_cleanRepeatedColors_outside_swap_le (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f : ∀ j, A j ↪ C j)
    (slots : ∀ j, List (A j)) (j : J) (u v : A j) (hu : u ∉ slots j) (hv : v ∉ slots j)
    (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (endpoints : ∀ p ∈ pairs, p.1.2 ∈ slots p.1.1 ∧ p.2.2 ∈ slots p.2.1) :
    let g := Function.update f j ((Equiv.swap u v).toEmbedding.trans (f j))
    finiteAverage (fun r : GroupRequests (C := C) slots =>
      |((cleanRepeatedColors color pairs blocked common (recolorGroups f slots r)).card : ℝ) -
        (cleanRepeatedColors color pairs blocked common (recolorGroups g slots r)).card|) ≤
      ∑ w ∈ ({u, v} : Finset (A j)), blockingWeight C pairs blocked j w := by
  let g := Function.update f j ((Equiv.swap u v).toEmbedding.trans (f j))
  let affected : Finset (A j) := {u, v}
  change finiteAverage (fun r : GroupRequests (C := C) slots =>
    |((cleanRepeatedColors color pairs blocked common (recolorGroups f slots r)).card : ℝ) -
      (cleanRepeatedColors color pairs blocked common (recolorGroups g slots r)).card|) ≤ _
  refine (finiteAverage_mono ?_).trans
    (finiteAverage_card_affectedCleanPairs_le color pairs blocked f g slots j affected different endpoints)
  intro r
  apply abs_card_cleanRepeatedColors_sub_le_affected
  · intro k hk
    simp only [recolorGroups, g, Function.update_of_ne hk]
  · intro w hw
    have hSwap (x : A j) (hx : x ∉ affected) : Equiv.swap u v x = x := by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact fun h => hx (by simp [affected, h])
      · exact fun h => hx (by simp [affected, h])
    have hFixed (x : A j) (hx : x ∈ slots j) : Equiv.swap u v x = x := by
      apply hSwap
      intro h
      rcases Finset.mem_insert.mp h with he | he
      · exact hu (he ▸ hx)
      · exact hv (Finset.mem_singleton.mp he ▸ hx)
    simp only [recolorGroups, g, Function.update_self, forceColorSequence_precompose _ _ _ _ hFixed,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply, hSwap w hw]
  · intro p hp w hw
    have hOutside : w ∉ slots j := by
      rcases Finset.mem_insert.mp hw with he | he
      · exact he.symm ▸ hu
      · exact (Finset.mem_singleton.mp he).symm ▸ hv
    obtain ⟨hLeft, hRight⟩ := endpoints p hp
    have hNe (x : Sigma A) (hx : x.2 ∈ slots x.1) : x ≠ ⟨j, w⟩ := by
      intro h
      rw [h] at hx
      exact hOutside hx
    exact ⟨hNe p.1 hLeft, hNe p.2 hRight⟩

omit [∀ j, DecidableEq (A j)] in
/-- An arbitrary palette swap before recoloring still changes the final
count by at most two under the common-request coupling. -/
theorem finiteAverage_abs_cleanRepeatedColors_swap_le (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f : ∀ j, A j ↪ C j)
    (slots : ∀ j, List (A j)) (j : J) (a b : C j) :
    let g := Function.update f j (swapColors a b (f j))
    finiteAverage (fun r : GroupRequests (C := C) slots =>
      |((cleanRepeatedColors color pairs blocked common (recolorGroups f slots r)).card : ℝ) -
        (cleanRepeatedColors color pairs blocked common (recolorGroups g slots r)).card|) ≤ 2 := by
  let g := Function.update f j (swapColors a b (f j))
  refine (finiteAverage_mono (g := fun _ => 2) fun r => ?_).trans_eq (finiteAverage_const 2)
  change |((cleanRepeatedColors color pairs blocked common (recolorGroups f slots r)).card : ℝ) -
    (cleanRepeatedColors color pairs blocked common (recolorGroups g slots r)).card| ≤ 2
  obtain ⟨x, y, hSwap⟩ := forceColorSequence_swapColors (f j) (slots j) (r j) a b
  have hUpdate : recolorGroups g slots r = Function.update (recolorGroups f slots r) j
      (swapColors x y (recolorGroups f slots r j)) := by
    funext k
    by_cases hj : k = j
    · subst k
      simpa only [recolorGroups, g, Function.update_self] using hSwap
    · simp only [recolorGroups, g, Function.update_of_ne hj]
  rw [hUpdate]
  exact abs_card_cleanRepeatedColors_swap_le color pairs blocked common _ j x y

/-- Average the repeated-color count over the recoloring requests, fixing
the initial assignment. -/
noncomputable def recoloredRepeatedCount (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (slots : ∀ j, List (A j)) (f : ∀ j, A j ↪ C j) : ℝ :=
  finiteAverage (fun r : GroupRequests (C := C) slots =>
    ((cleanRepeatedColors color pairs blocked common (recolorGroups f slots r)).card : ℝ))

omit [∀ j, DecidableEq (A j)] in
/-- The count averaged over requests changes by at most two after one
palette swap in the initial assignment. -/
theorem abs_recoloredRepeatedCount_swap_le (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f : ∀ j, A j ↪ C j)
    (slots : ∀ j, List (A j)) (j : J) (a b : C j) :
    |recoloredRepeatedCount color pairs blocked common slots f -
      recoloredRepeatedCount color pairs blocked common slots (Function.update f j (swapColors a b (f j)))| ≤ 2 := by
  unfold recoloredRepeatedCount
  exact (abs_finiteAverage_sub_le _ _ (Equiv.refl _)).trans
    (finiteAverage_abs_cleanRepeatedColors_swap_le color pairs blocked common f slots j a b)

omit [∀ j, DecidableEq (A j)] in
/-- A new initial color at a neighborhood slot changes the conditional
mean of the final count by at most two. -/
theorem abs_historyAverage_recoloredRepeatedCount_initial_sub_le {D H : Type*} [Fintype D] [DecidableEq H]
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (background : D → ∀ j, A j ↪ C j) (otherHistory : D → H)
    (slots : ∀ j, List (A j)) (j : J) [Fintype (A j ↪ C j)]
    (prior : Finset (A j)) (v : A j) (hvPrior : v ∉ prior) (x y : D × (A j ↪ C j))
    (sameOther : otherHistory x.1 = otherHistory y.1) (samePrior : ∀ w ∈ prior, x.2 w = y.2 w) :
    let score (p : D × (A j ↪ C j)) :=
      recoloredRepeatedCount color pairs blocked common slots (Function.update (background p.1) j p.2)
    let history (p : D × (A j ↪ C j)) := (otherHistory p.1, (fun w : ↥prior => p.2 w.val), p.2 v)
    |historyAverage history score x - historyAverage history score y| ≤ 2 := by
  dsimp only
  apply abs_historyAverage_prod_injection_sub_le otherHistory _ prior v hvPrior x y sameOther samePrior 2
  intro d unusedA unusedB
  let stat (g : A j ↪ C j) :=
    recoloredRepeatedCount color pairs blocked common slots (Function.update (background d) j g)
  change |exposureAverage prior x.2 v (x.2 v) stat - exposureAverage prior x.2 v (y.2 v) stat| ≤ 2
  refine abs_exposureAverage_sub_le_of_swapBound prior x.2 v (x.2 v) (y.2 v) unusedA unusedB
    ⟨x.2, fun _ _ => rfl, rfl⟩ stat 2 ?_
  intro g
  have h := abs_recoloredRepeatedCount_swap_le color pairs blocked common
    (Function.update (background d) j g.val) slots j (x.2 v) (y.2 v)
  simpa only [stat, Function.update_self, Function.update_idem] using h

/-- A conditional exposure of an outside slot has its small outside-swap
cost plus twice the fraction of remaining partners in the neighborhood. -/
theorem abs_exposureAverage_recoloredRepeatedCount_sub_le (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f : ∀ j, A j ↪ C j)
    (slots : ∀ j, List (A j)) (j : J) [Fintype (A j)] [Fintype (A j ↪ C j)]
    (prior : Finset (A j)) (known : A j → C j) (v : A j) (a b : C j)
    (unusedA : ∀ w ∈ prior, known w ≠ a) (unusedB : ∀ w ∈ prior, known w ≠ b)
    (full : ∀ x : A j ↪ C j, Function.Surjective x) (f₀ : ↥(exposureFiber prior known v a))
    (hv : v ∉ slots j) (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (endpoints : ∀ p ∈ pairs, p.1.2 ∈ slots p.1.1 ∧ p.2.2 ∈ slots p.2.1)
    (outsideCost : ℝ) (costNonneg : 0 ≤ outsideCost)
    (costBound : ∀ w : RemainingSlots prior v, w.val ∉ slots j →
      ∑ z ∈ ({v, w.val} : Finset (A j)), blockingWeight C pairs blocked j z ≤ outsideCost) :
    let stat (g : A j ↪ C j) := recoloredRepeatedCount color pairs blocked common slots (Function.update f j g)
    let near := (Finset.univ : Finset (RemainingSlots prior v)).filter (fun w => w.val ∈ slots j)
    |exposureAverage prior known v a stat - exposureAverage prior known v b stat| ≤
      outsideCost + 2 * (near.card : ℝ) / (Fintype.card (RemainingSlots prior v) : ℝ) := by
  let stat (g : A j ↪ C j) := recoloredRepeatedCount color pairs blocked common slots (Function.update f j g)
  let near := (Finset.univ : Finset (RemainingSlots prior v)).filter (fun w => w.val ∈ slots j)
  change |exposureAverage prior known v a stat - exposureAverage prior known v b stat| ≤
    outsideCost + 2 * (near.card : ℝ) / (Fintype.card (RemainingSlots prior v) : ℝ)
  by_cases hab : b = a
  · subst b
    simpa only [sub_self, abs_zero] using add_nonneg costNonneg (by positivity :
      0 ≤ 2 * (near.card : ℝ) / (Fintype.card (RemainingSlots prior v) : ℝ))
  let F := ↥(exposureFiber prior known v a)
  let _ : Fintype F := Fintype.ofFinite _
  let _ : Nonempty F := ⟨f₀⟩
  let partner (x : F) := exposurePartner prior known v a b full hab unusedB x
  let penalty (w : RemainingSlots prior v) : ℝ := if w.val ∈ slots j then 2 else 0
  refine (abs_exposureAverage_sub_le prior known v a b unusedA unusedB stat).trans ?_
  have hPoint (x : F) : |stat x.val - stat (swapColors a b x.val)| ≤ outsideCost + penalty (partner x) := by
    let g := Function.update f j x.val
    let g' := Function.update g j (swapColors a b x.val)
    let score (g : ∀ k, A k ↪ C k) (r : GroupRequests (C := C) slots) : ℝ :=
      (cleanRepeatedColors color pairs blocked common (recolorGroups g slots r)).card
    have hCouple : |stat x.val - stat (swapColors a b x.val)| ≤
        finiteAverage (fun r => |score g r - score g' r|) := by
      simpa only [g, g', score, stat, recoloredRepeatedCount, Function.update_idem, Equiv.refl_apply] using
        abs_finiteAverage_sub_le (score g) (score g') (Equiv.refl _)
    by_cases hNear : (partner x).val ∈ slots j
    · have hTwo : |stat x.val - stat (swapColors a b x.val)| ≤ 2 := by
        simpa only [g, stat, Function.update_self, Function.update_idem] using
          abs_recoloredRepeatedCount_swap_le color pairs blocked common g slots j a b
      rw [show penalty (partner x) = 2 by exact if_pos hNear]
      linarith
    · have hPartner : x.val (partner x).val = b := exposurePartner_apply prior known v a b full hab unusedB x
      have hSwap : swapColors a b x.val = (Equiv.swap v (partner x).val).toEmbedding.trans x.val := calc
        _ = swapColors (x.val v) (x.val (partner x).val) x.val :=
          congrArg₂ (fun c d => swapColors c d x.val) x.property.2.symm hPartner.symm
        _ = _ := swapColors_eq_precompose x.val v (partner x).val
      have hOutside := finiteAverage_abs_cleanRepeatedColors_outside_swap_le color pairs blocked common g slots j
        v (partner x).val hv hNear different endpoints
      have hCost : finiteAverage (fun r => |score g r - score g' r|) ≤
          ∑ z ∈ ({v, (partner x).val} : Finset (A j)), blockingWeight C pairs blocked j z := by
        simpa only [g, g', score, hSwap, Function.update_self] using hOutside
      rw [show penalty (partner x) = 0 by exact if_neg hNear, add_zero]
      exact hCouple.trans (hCost.trans (costBound _ hNear))
  change finiteAverage (fun x : F => |stat x.val - stat (swapColors a b x.val)|) ≤ _
  refine (finiteAverage_mono hPoint).trans_eq ?_
  rw [finiteAverage_add, finiteAverage_const]
  have hLaw := finiteAverage_exposurePartner prior known v a b full hab unusedB f₀ penalty
  change outsideCost + finiteAverage (fun x : F => penalty (partner x)) = _
  rw [hLaw]
  unfold finiteAverage penalty
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The bound for a new outside value applies unchanged when the other
groups are averaged over their common observation history. -/
theorem abs_historyAverage_recoloredRepeatedCount_outside_sub_le {D H : Type*} [Fintype D] [DecidableEq H]
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (background : D → ∀ j, A j ↪ C j) (otherHistory : D → H)
    (slots : ∀ j, List (A j)) (j : J) [Fintype (A j)] [Fintype (A j ↪ C j)]
    (prior : Finset (A j)) (v : A j) (hvPrior : v ∉ prior) (x y : D × (A j ↪ C j))
    (sameOther : otherHistory x.1 = otherHistory y.1) (samePrior : ∀ w ∈ prior, x.2 w = y.2 w)
    (full : ∀ g : A j ↪ C j, Function.Surjective g) (hv : v ∉ slots j)
    (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (endpoints : ∀ p ∈ pairs, p.1.2 ∈ slots p.1.1 ∧ p.2.2 ∈ slots p.2.1)
    (outsideCost : ℝ) (costNonneg : 0 ≤ outsideCost)
    (costBound : ∀ w : RemainingSlots prior v, w.val ∉ slots j →
      ∑ z ∈ ({v, w.val} : Finset (A j)), blockingWeight C pairs blocked j z ≤ outsideCost) :
    let score (p : D × (A j ↪ C j)) :=
      recoloredRepeatedCount color pairs blocked common slots (Function.update (background p.1) j p.2)
    let history (p : D × (A j ↪ C j)) := (otherHistory p.1, (fun w : ↥prior => p.2 w.val), p.2 v)
    let near := (Finset.univ : Finset (RemainingSlots prior v)).filter (fun w => w.val ∈ slots j)
    |historyAverage history score x - historyAverage history score y| ≤
      outsideCost + 2 * (near.card : ℝ) / (Fintype.card (RemainingSlots prior v) : ℝ) := by
  dsimp only
  apply abs_historyAverage_prod_injection_sub_le otherHistory _ prior v hvPrior x y sameOther samePrior
  intro d unusedA unusedB
  exact abs_exposureAverage_recoloredRepeatedCount_sub_le color pairs blocked common (background d) slots j
    prior x.2 v (x.2 v) (y.2 v) unusedA unusedB full ⟨x.2, fun _ _ => rfl, rfl⟩ hv different endpoints
    outsideCost costNonneg costBound

omit [Fintype J] [∀ j, DecidableEq (A j)] [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] in
/-- The final count changes by at most four if one request is replaced. -/
theorem abs_card_cleanRepeatedColors_request_update_le (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f : ∀ j, A j ↪ C j)
    (slots : ∀ j, List (A j)) (requests : GroupRequests (C := C) slots)
    (j : J) (i : Fin (slots j).length) (a : C j) :
    let requests' := Function.update requests j (Function.update (requests j) i a)
    |((cleanRepeatedColors color pairs blocked common (recolorGroups f slots requests)).card : ℝ) -
      (cleanRepeatedColors color pairs blocked common (recolorGroups f slots requests')).card| ≤ 4 := by
  let requests' := Function.update requests j (Function.update (requests j) i a)
  let g := recolorGroups f slots requests
  obtain ⟨x, y, z, w, hSwap⟩ := forceColorSequence_update (f j) (slots j) (requests j) i a
  let middle := Function.update g j (swapColors z w (g j))
  let finish := Function.update middle j (swapColors x y (middle j))
  have hFinish : recolorGroups f slots requests' = finish := by
    funext k
    by_cases hk : k = j
    · subst k
      simpa only [requests', finish, middle, g, recolorGroups, Function.update_self] using hSwap
    · simp only [requests', finish, middle, g, recolorGroups, Function.update_of_ne hk]
  let score (g : ∀ k, A k ↪ C k) : ℝ := (cleanRepeatedColors color pairs blocked common g).card
  change |score g - score (recolorGroups f slots requests')| ≤ 4
  rw [hFinish]
  have hFirst : |score g - score middle| ≤ 2 := abs_card_cleanRepeatedColors_swap_le color pairs blocked common g j z w
  have hSecond : |score middle - score finish| ≤ 2 :=
    abs_card_cleanRepeatedColors_swap_le color pairs blocked common middle j x y
  exact (abs_sub_le (score g) (score middle) (score finish)).trans (by linarith)

end GroupRequests

section Incidence

variable {J : Type*} [DecidableEq J] {A : J → Type*} [∀ j, DecidableEq (A j)]
variable (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))

/-- A slot touching only the listed classes can block at most the number
of ordered pairs with an endpoint in that list. -/
theorem card_blockingPairs_le {j : J} (w : A j) (neighbors touched : Finset (Sigma A))
    (endpoints : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors)
    (touch : ∀ p ∈ blockingPairs pairs blocked j w, p.1 ∈ touched ∨ p.2 ∈ touched) :
    (blockingPairs pairs blocked j w).card ≤ 2 * (neighbors.card * touched.card) := by
  classical
  have hSub : blockingPairs pairs blocked j w ⊆ (touched ×ˢ neighbors) ∪ (neighbors ×ˢ touched) := by
    intro p hp
    obtain ⟨hLeft, hRight⟩ := endpoints p (mem_blockingPairs.mp hp).1
    rcases touch p hp with h | h
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h, hRight⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hLeft, h⟩)
  calc
    _ ≤ ((touched ×ˢ neighbors) ∪ (neighbors ×ˢ touched)).card := Finset.card_le_card hSub
    _ ≤ (touched ×ˢ neighbors).card + (neighbors ×ˢ touched).card := Finset.card_union_le _ _
    _ = _ := by simp [Finset.card_product, Nat.mul_comm, two_mul]

/-- When palettes contain at least half the degree, a slot's contribution
is at most a fixed constant times its share of touched neighbors. -/
theorem blockingWeight_le_touchRatio (C : J → Type*) [∀ j, Fintype (C j)]
    {j : J} (w : A j) (neighbors touched : Finset (Sigma A)) (d : ℝ) (hd : 0 < d)
    (palette : ∀ k, d / 2 ≤ (Fintype.card (C k) : ℝ)) (degree : (neighbors.card : ℝ) ≤ d)
    (endpoints : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors)
    (touch : ∀ p ∈ blockingPairs pairs blocked j w, p.1 ∈ touched ∨ p.2 ∈ touched) :
    blockingWeight C pairs blocked j w ≤ 64 * (touched.card : ℝ) / d := by
  have hInv (k : J) : 2 / (Fintype.card (C k) : ℝ) ≤ 4 / d := calc
    _ ≤ 2 / (d / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (palette k)
    _ = _ := by ring
  have hCard : ((blockingPairs pairs blocked j w).card : ℝ) ≤ 2 * (d * touched.card) := calc
    _ ≤ 2 * ((neighbors.card : ℝ) * touched.card) := by
      exact_mod_cast card_blockingPairs_le pairs blocked w neighbors touched endpoints touch
    _ ≤ _ := by gcongr
  unfold blockingWeight
  calc
    _ ≤ ∑ _ ∈ blockingPairs pairs blocked j w, 2 * ((4 / d) * (4 / d)) := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hInv _) (hInv _) (by positivity) (by positivity)) (by norm_num)
    _ = ((blockingPairs pairs blocked j w).card : ℝ) * (2 * ((4 / d) * (4 / d))) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (d * touched.card)) * (2 * ((4 / d) * (4 / d))) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by
      field_simp
      ring

/-- In a nonincreasing order of touched-neighbor counts, two outside slots
cost at most twice the bound for the earlier slot. -/
theorem sum_blockingWeight_pair_le_touchRatio (C : J → Type*) [∀ j, Fintype (C j)]
    {j : J} (u v : A j) (neighbors : Finset (Sigma A)) (touched : A j → Finset (Sigma A))
    (d : ℝ) (hd : 0 < d) (palette : ∀ k, d / 2 ≤ (Fintype.card (C k) : ℝ))
    (degree : (neighbors.card : ℝ) ≤ d)
    (endpoints : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors)
    (touch : ∀ w ∈ ({u, v} : Finset (A j)), ∀ p ∈ blockingPairs pairs blocked j w,
      p.1 ∈ touched w ∨ p.2 ∈ touched w)
    (order : (touched v).card ≤ (touched u).card) :
    (∑ w ∈ ({u, v} : Finset (A j)), blockingWeight C pairs blocked j w) ≤
      128 * ((touched u).card : ℝ) / d := by
  let K := 64 * ((touched u).card : ℝ) / d
  have hK : 0 ≤ K := by positivity
  calc
    _ ≤ ∑ _ ∈ ({u, v} : Finset (A j)), K := by
      apply Finset.sum_le_sum
      intro w hw
      have h := blockingWeight_le_touchRatio pairs blocked C w neighbors (touched w) d hd palette degree
        endpoints (touch w hw)
      apply h.trans
      have hOrder : (touched w).card ≤ (touched u).card := by
        rcases Finset.mem_insert.mp hw with he | he
        · subst w
          rfl
        · rw [Finset.mem_singleton.mp he]
          exact order
      have hReal : ((touched w).card : ℝ) ≤ (touched u).card := by exact_mod_cast hOrder
      dsimp only [K]
      gcongr
    _ = (({u, v} : Finset (A j)).card : ℝ) * K := by simp
    _ ≤ 2 * K := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_two) hK
    _ = _ := by
      dsimp only [K]
      ring

end Incidence

section GraphIncidence

variable {V B : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- The listed color classes adjacent to a given class. -/
noncomputable def adjacentClassesWithin (G : SimpleGraph V) (vertices : B → Finset V)
    (neighbors : Finset B) (w : B) : Finset B :=
  open Classical in
  neighbors.filter fun x => ∃ a ∈ vertices w, ∃ b ∈ vertices x, G.Adj a b

omit [DecidableEq V] [G.LocallyFinite] in
theorem mem_adjacentClassesWithin {vertices : B → Finset V} {neighbors : Finset B} {w x : B} :
    x ∈ adjacentClassesWithin G vertices neighbors w ↔
      x ∈ neighbors ∧ ∃ a ∈ vertices w, ∃ b ∈ vertices x, G.Adj a b := by
  simp only [adjacentClassesWithin, Finset.mem_filter]

/-- Each neighboring class has at most two vertices, each incident to at
most `d` classes. Counting incidences in that direction bounds their total. -/
theorem sum_card_adjacentClassesWithin_le (vertices : B → Finset V) (classOf : V → B)
    (belongs : ∀ w v, v ∈ vertices w → classOf v = w) (outside neighbors : Finset B)
    (d : ℕ) (degree : ∀ v, G.degree v ≤ d) (size : ∀ x ∈ neighbors, (vertices x).card ≤ 2)
    (count : neighbors.card ≤ d) :
    (∑ w ∈ outside, (adjacentClassesWithin G vertices neighbors w).card) ≤ 2 * d ^ 2 := by
  classical
  let adjacent (w x : B) := ∃ a ∈ vertices w, ∃ b ∈ vertices x, G.Adj a b
  have hReverse (x : B) (hx : x ∈ neighbors) : (outside.filter fun w => adjacent w x).card ≤ 2 * d := by
    let nearby := (vertices x).biUnion fun v => G.neighborFinset v
    have hSub : outside.filter (fun w => adjacent w x) ⊆ nearby.image classOf := by
      intro w hw
      obtain ⟨_, a, ha, b, hb, hab⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨b, hb, (G.mem_neighborFinset _ _).mpr hab.symm⟩,
        belongs w a ha⟩
    calc
      _ ≤ (nearby.image classOf).card := Finset.card_le_card hSub
      _ ≤ nearby.card := Finset.card_image_le
      _ ≤ ∑ v ∈ vertices x, (G.neighborFinset v).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ vertices x, d := Finset.sum_le_sum fun v _ => degree v
      _ = (vertices x).card * d := by simp
      _ ≤ 2 * d := Nat.mul_le_mul_right _ (size x hx)
  calc
    _ = ∑ w ∈ outside, ∑ x ∈ neighbors, (if adjacent w x then 1 else 0) :=
      Finset.sum_congr rfl fun w _ => (Finset.sum_boole (adjacent w) neighbors).symm
    _ = ∑ x ∈ neighbors, ∑ w ∈ outside, (if adjacent w x then 1 else 0) := Finset.sum_comm
    _ = ∑ x ∈ neighbors, (outside.filter fun w => adjacent w x).card :=
      Finset.sum_congr rfl fun x _ => Finset.sum_boole (fun w => adjacent w x) outside
    _ ≤ ∑ _ ∈ neighbors, 2 * d := Finset.sum_le_sum hReverse
    _ = neighbors.card * (2 * d) := by simp
    _ ≤ d * (2 * d) := Nat.mul_le_mul_right _ count
    _ = _ := by ring

end GraphIncidence

/-- A bound proportional to the touched-neighbor count for each outside
exposure gives a total squared increment bound linear in the degree. -/
theorem sum_sq_outsideExposure_le {I : Type*} (outside : Finset I) (d : ℝ) (hd : 0 < d)
    (touched : I → ℕ) (increment : I → ℝ)
    (incNonneg : ∀ i ∈ outside, 0 ≤ increment i)
    (incBound : ∀ i ∈ outside, increment i ≤ 128 * (touched i : ℝ) / d)
    (touchBound : ∀ i ∈ outside, (touched i : ℝ) ≤ d)
    (touchTotal : (∑ i ∈ outside, (touched i : ℝ)) ≤ 2 * d ^ 2) :
    (∑ i ∈ outside, increment i ^ 2) ≤ 32768 * d := by
  have hPoint (i : I) (hi : i ∈ outside) : increment i ^ 2 ≤ (16384 / d) * (touched i : ℝ) := calc
    _ ≤ (128 * (touched i : ℝ) / d) ^ 2 := pow_le_pow_left₀ (incNonneg i hi) (incBound i hi) _
    _ = (16384 / d ^ 2) * ((touched i : ℝ) * touched i) := by ring
    _ ≤ (16384 / d ^ 2) * (d * (touched i : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (touchBound i hi) (by positivity)) (by positivity)
    _ = _ := by field_simp
  calc
    _ ≤ ∑ i ∈ outside, (16384 / d) * (touched i : ℝ) := Finset.sum_le_sum hPoint
    _ = (16384 / d) * (∑ i ∈ outside, (touched i : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (16384 / d) * (2 * d ^ 2) := mul_le_mul_of_nonneg_left touchTotal (by positivity)
    _ = _ := by
      field_simp
      norm_num

/-- With `m` neighborhood slots still unexposed, the squared probabilities
of hitting one as the swap partner sum to at most `m` over any outside run. -/
theorem sum_sq_swapPartner_le (m n : ℕ) :
    (∑ k ∈ Finset.range n, ((m : ℝ) / ((m : ℝ) + k + 1)) ^ 2) ≤ (m : ℝ) := by
  by_cases hm : m = 0
  · simp [hm]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hStep (k : ℕ) : ((m : ℝ) / ((m : ℝ) + k + 1)) ^ 2 ≤
      (m : ℝ) ^ 2 * (1 / ((m : ℝ) + k) - 1 / ((m : ℝ) + k + 1)) := by
    let t : ℝ := (m : ℝ) + k
    have ht : 0 < t := by
      dsimp [t]
      positivity
    change ((m : ℝ) / (t + 1)) ^ 2 ≤ (m : ℝ) ^ 2 * (1 / t - 1 / (t + 1))
    have hDiff : 1 / t - 1 / (t + 1) = 1 / (t * (t + 1)) := by
      field_simp
      ring
    rw [hDiff, div_pow, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hPartial : (∑ k ∈ Finset.range n, ((m : ℝ) / ((m : ℝ) + k + 1)) ^ 2) ≤
      (m : ℝ) ^ 2 * (1 / (m : ℝ) - 1 / ((m : ℝ) + n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ]
        have h := add_le_add ih (hStep n)
        linear_combination h
  refine hPartial.trans ?_
  calc
    _ ≤ (m : ℝ) ^ 2 * (1 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = _ := by field_simp

/-- The last outside exposure may leave exactly the `m` neighborhood
slots as possible partners. Including that exposure costs at most `2 * m`
in the sum of squared partner probabilities. -/
theorem sum_sq_remaining_swapPartner_le (m n : ℕ) :
    (∑ k ∈ Finset.range n, ((m : ℝ) / ((m : ℝ) + k)) ^ 2) ≤ 2 * (m : ℝ) := by
  by_cases hm : m = 0
  · simp [hm]
  cases n with
  | zero => simp
  | succ n =>
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_succ, Nat.cast_zero, add_zero, div_self hm', one_pow]
      simp only [← add_assoc]
      have h := sum_sq_swapPartner_le m n
      have hOne : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
      linarith

/-- Sum the squared increment bounds for the three kinds of exposure in
the initial coloring. The neighborhood partner probabilities contribute
their own linear bound. -/
theorem sum_sq_repeatedColorExposure_le {I : Type*} (outside inside : Finset I) (requests : ℕ)
    (d : ℝ) (cost partner bound : I → ℝ)
    (nonneg : ∀ i, 0 ≤ bound i)
    (outsideBound : ∀ i ∈ outside, bound i ≤ cost i + 2 * partner i)
    (insideBound : ∀ i ∈ inside, bound i ≤ 2)
    (costTotal : (∑ i ∈ outside, cost i ^ 2) ≤ 32768 * d)
    (partnerTotal : (∑ i ∈ outside, partner i ^ 2) ≤ 2 * d)
    (insideCount : (inside.card : ℝ) ≤ d) (requestCount : (requests : ℝ) ≤ d) :
    (∑ i ∈ outside, bound i ^ 2) + (∑ i ∈ inside, bound i ^ 2) + 16 * (requests : ℝ) ≤
      65572 * d := by
  have hOutside : (∑ i ∈ outside, bound i ^ 2) ≤ 65552 * d := calc
    _ ≤ ∑ i ∈ outside, (2 * cost i ^ 2 + 8 * partner i ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hSq := pow_le_pow_left₀ (nonneg i) (outsideBound i hi) 2
      nlinarith only [hSq, sq_nonneg (cost i - 2 * partner i)]
    _ = 2 * (∑ i ∈ outside, cost i ^ 2) + 8 * (∑ i ∈ outside, partner i ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by linarith
  have hInside : (∑ i ∈ inside, bound i ^ 2) ≤ 4 * d := calc
    _ ≤ ∑ _ ∈ inside, (2 : ℝ) ^ 2 := Finset.sum_le_sum fun i hi =>
      pow_le_pow_left₀ (nonneg i) (insideBound i hi) 2
    _ = (inside.card : ℝ) * 4 := by norm_num
    _ ≤ _ := by linarith
  linarith

end MolloyReed.RandomClassColors
