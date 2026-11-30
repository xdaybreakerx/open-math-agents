import RepeatedColorConcentration

/-! The observation space for the initial palette assignments and the
subsequent independent recoloring requests. -/

namespace MolloyReed.RandomClassColors

section Samples

variable {J : Type*} {A C : J → Type*}

/-- One coordinate for each initial slot and each recoloring request. -/
abbrev ColoringObservation (slots : ∀ j, List (A j)) := Sigma A ⊕ (Σ j, Fin (slots j).length)

/-- The independent initial assignments and recoloring requests. -/
abbrev ColoringSample (slots : ∀ j, List (A j)) := (∀ j, A j ↪ C j) × GroupRequests (C := C) slots

def ColoringObservation.group {slots : ∀ j, List (A j)} : ColoringObservation slots → J
  | .inl p => p.1
  | .inr p => p.1

def readColoringObservation (slots : ∀ j, List (A j)) (x : ColoringSample (C := C) slots) :
    (o : ColoringObservation slots) → C o.group
  | .inl p => x.1 p.1 p.2
  | .inr p => x.2 p.1 p.2

def readInitialColor (f : ∀ j, A j ↪ C j) (p : Sigma A) : C p.1 := f p.1 p.2

theorem coloringSample_eq_of_observations_eq (slots : ∀ j, List (A j)) (x y : ColoringSample (C := C) slots)
    (same : ∀ o, readColoringObservation slots x o = readColoringObservation slots y o) : x = y := by
  apply Prod.ext
  · funext j
    exact Function.Embedding.ext (fun w => same (Sum.inl ⟨j, w⟩))
  · funext j i
    exact same (Sum.inr ⟨j, i⟩)

variable [∀ j, DecidableEq (C j)] {P : Type*} [DecidableEq P]

noncomputable def repeatedColorsInSample (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (slots : ∀ j, List (A j)) (x : ColoringSample (C := C) slots) : ℝ :=
  (cleanRepeatedColors color pairs blocked common (recolorGroups x.1 slots x.2)).card

variable [Fintype J] [DecidableEq J] [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
variable [∀ j, Fintype (C j)] [∀ j, Fintype (A j ↪ C j)]

/-- While only initial colors have been exposed, the joint conditional
mean is the conditional mean of the count averaged over all requests. -/
theorem historyAverage_repeatedColorsInSample_initial (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (slots : ∀ j, List (A j))
    (prior : Finset (Sigma A)) (x : ColoringSample (C := C) slots) :
    historyAverage (observedValues (readColoringObservation slots) (prior.map Function.Embedding.inl))
      (repeatedColorsInSample color pairs blocked common slots) x =
    historyAverage (observedValues readInitialColor prior)
      (recoloredRepeatedCount color pairs blocked common slots) x.1 := by
  let score := repeatedColorsInSample color pairs blocked common slots
  calc
    _ = historyAverage (fun p : ColoringSample (C := C) slots => observedValues readInitialColor prior p.1)
        score x := by
      apply historyAverage_reindex (Equiv.refl _)
      intro y
      simp only [Equiv.refl_apply, observedValues_eq_iff]
      constructor
      · intro h o ho
        exact h (Sum.inl o) (Finset.mem_map.mpr ⟨o, ho, rfl⟩)
      · intro h o ho
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ho
        exact h p hp
    _ = _ := historyAverage_unobserved_product (observedValues readInitialColor prior) score x

end Samples

section InitialStep

variable {J : Type*} {A C : J → Type*} [DecidableEq J]

/-- The initial assignments in all groups other than `j`. -/
abbrev OtherInitialColors (j : J) := ∀ k : {k : J // k ≠ j}, A k.val ↪ C k.val

def splitInitialColors (j : J) : (∀ k, A k ↪ C k) ≃ OtherInitialColors (A := A) (C := C) j × (A j ↪ C j) :=
  (Equiv.piSplitAt j (fun k => A k ↪ C k)).trans (Equiv.prodComm _ _)

theorem splitInitialColors_symm_eq_update (j : J) (others : OtherInitialColors (A := A) (C := C) j)
    (fallback replacement : A j ↪ C j) :
    (splitInitialColors j).symm (others, replacement) =
      Function.update ((splitInitialColors j).symm (others, fallback)) j replacement := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [splitInitialColors, Equiv.piSplitAt]
  · simp [splitInitialColors, Equiv.piSplitAt, hk]

variable [∀ j, DecidableEq (A j)] [∀ j, Fintype (A j)]

/-- Previously exposed slots in one specific group. -/
def priorInGroup (prior : Finset (Sigma A)) (j : J) : Finset (A j) :=
  Finset.univ.filter fun w => Sigma.mk j w ∈ prior

@[simp] theorem mem_priorInGroup {prior : Finset (Sigma A)} {j : J} {w : A j} :
    w ∈ priorInGroup prior j ↔ Sigma.mk j w ∈ prior := by
  simp [priorInGroup]

def otherInitialHistory (prior : Finset (Sigma A)) (j : J) (fallback : A j ↪ C j)
    (others : OtherInitialColors (A := A) (C := C) j) : (o : Sigma A) → Option (C o.1) :=
  observedValues readInitialColor (prior.filter (fun o => o.1 ≠ j)) ((splitInitialColors j).symm (others, fallback))

omit [∀ j, Fintype (A j)] in
private theorem otherInitialHistory_eq_iff (prior : Finset (Sigma A)) (j : J) (fallback : A j ↪ C j)
    (x y : ∀ k, A k ↪ C k) :
    otherInitialHistory prior j fallback ((splitInitialColors j) x).1 =
      otherInitialHistory prior j fallback ((splitInitialColors j) y).1 ↔
      ∀ o ∈ prior, o.1 ≠ j → readInitialColor x o = readInitialColor y o := by
  rw [otherInitialHistory, otherInitialHistory, observedValues_eq_iff]
  have hRead (f : ∀ k, A k ↪ C k) (o : Sigma A) (h : o.1 ≠ j) :
      readInitialColor ((splitInitialColors j).symm (((splitInitialColors j) f).1, fallback)) o =
        readInitialColor f o := by
    simp [readInitialColor, splitInitialColors, Equiv.piSplitAt, h]
  constructor
  · intro h o ho hj
    simpa only [hRead x o hj, hRead y o hj] using h o (Finset.mem_filter.mpr ⟨ho, hj⟩)
  · intro h o ho
    obtain ⟨ho, hj⟩ := Finset.mem_filter.mp ho
    rw [hRead x o hj, hRead y o hj]
    exact h o ho hj

variable [Fintype J] [∀ j, DecidableEq (C j)] [∀ j, Fintype (A j ↪ C j)]

/-- A new initial exposure separates the histories of the selected group
from the histories of all other groups. -/
theorem historyAverage_initial_insert_reindex (prior : Finset (Sigma A)) (j : J) (v : A j)
    (fallback : A j ↪ C j) (score : (∀ k, A k ↪ C k) → ℝ) (x : ∀ k, A k ↪ C k) :
    let history (p : OtherInitialColors (A := A) (C := C) j × (A j ↪ C j)) :=
      (otherInitialHistory prior j fallback p.1, (fun w : ↥(priorInGroup prior j) => p.2 w.val), p.2 v)
    historyAverage (observedValues readInitialColor (insert (Sigma.mk j v) prior)) score x =
    historyAverage history (fun p => score ((splitInitialColors j).symm p)) ((splitInitialColors j) x) := by
  dsimp only
  apply historyAverage_reindex (splitInitialColors j)
  intro y
  rw [observedValues_eq_iff]
  let e := splitInitialColors (A := A) (C := C) j
  change (∀ o ∈ insert (Sigma.mk j v) prior, readInitialColor y o = readInitialColor x o) ↔
    (otherInitialHistory prior j fallback (e y).1, (fun w : ↥(priorInGroup prior j) => y j w.val), y j v) =
      (otherInitialHistory prior j fallback (e x).1, (fun w : ↥(priorInGroup prior j) => x j w.val), x j v)
  simp only [Prod.mk.injEq]
  rw [otherInitialHistory_eq_iff]
  constructor
  · intro h
    refine ⟨fun o ho _ => h o (Finset.mem_insert_of_mem ho), ?_, h _ (Finset.mem_insert_self ..)⟩
    funext w
    exact h (Sigma.mk j w.val) (Finset.mem_insert_of_mem (mem_priorInGroup.mp w.property))
  · rintro ⟨hOther, hLocal, hCurrent⟩ o ho
    rcases Finset.mem_insert.mp ho with he | ho
    · subst o
      exact hCurrent
    · obtain ⟨k, w⟩ := o
      by_cases hk : k = j
      · subst k
        exact congrFun hLocal ⟨w, mem_priorInGroup.mpr ho⟩
      · exact hOther ⟨k, w⟩ ho hk

variable [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] {P : Type*} [DecidableEq P]

/-- The initial stage of the joint observation process obeys the inside
and outside conditional increment bounds. -/
theorem abs_historyAverage_repeatedColorsInSample_initial_step_le
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (slots : ∀ j, List (A j)) (prior : Finset (Sigma A)) (j : J) (v : A j) (fresh : Sigma.mk j v ∉ prior)
    (x y : ColoringSample (C := C) slots)
    (same : ∀ o ∈ prior, readInitialColor x.1 o = readInitialColor y.1 o)
    (full : ∀ g : A j ↪ C j, Function.Surjective g)
    (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (endpoints : ∀ p ∈ pairs, p.1.2 ∈ slots p.1.1 ∧ p.2.2 ∈ slots p.2.1)
    (outsideCost : ℝ) (costNonneg : 0 ≤ outsideCost)
    (costBound : v ∉ slots j → ∀ w : RemainingSlots (priorInGroup prior j) v, w.val ∉ slots j →
      ∑ z ∈ ({v, w.val} : Finset (A j)), blockingWeight C pairs blocked j z ≤ outsideCost) :
    let score := repeatedColorsInSample color pairs blocked common slots
    let history := observedValues (readColoringObservation slots) ((insert (Sigma.mk j v) prior).map Function.Embedding.inl)
    let near := (Finset.univ : Finset (RemainingSlots (priorInGroup prior j) v)).filter (fun w => w.val ∈ slots j)
    |historyAverage history score x - historyAverage history score y| ≤
      if v ∈ slots j then 2 else outsideCost +
        2 * (near.card : ℝ) / (Fintype.card (RemainingSlots (priorInGroup prior j) v) : ℝ) := by
  let score := recoloredRepeatedCount color pairs blocked common slots
  let background (others : OtherInitialColors (A := A) (C := C) j) :=
    (splitInitialColors j).symm (others, x.1 j)
  let old := otherInitialHistory prior j (x.1 j)
  let xx := splitInitialColors j x.1
  let yy := splitInitialColors j y.1
  have hOther : old xx.1 = old yy.1 :=
    (otherInitialHistory_eq_iff prior j (x.1 j) x.1 y.1).mpr fun o ho _ => same o ho
  have hPrior : ∀ w ∈ priorInGroup prior j, xx.2 w = yy.2 w :=
    fun w hw => same (Sigma.mk j w) (mem_priorInGroup.mp hw)
  have hFresh : v ∉ priorInGroup prior j := fun h => fresh (mem_priorInGroup.mp h)
  have hScore : (fun p : OtherInitialColors (A := A) (C := C) j × (A j ↪ C j) =>
      score ((splitInitialColors j).symm p)) =
      (fun p => score (Function.update (background p.1) j p.2)) := by
    funext p
    exact congrArg score (splitInitialColors_symm_eq_update j p.1 (x.1 j) p.2)
  dsimp only
  rw [historyAverage_repeatedColorsInSample_initial color pairs blocked common slots _ x,
    historyAverage_repeatedColorsInSample_initial color pairs blocked common slots _ y]
  rw [historyAverage_initial_insert_reindex prior j v (x.1 j) score x.1,
    historyAverage_initial_insert_reindex prior j v (x.1 j) score y.1]
  rw [hScore]
  by_cases hv : v ∈ slots j
  · rw [if_pos hv]
    exact abs_historyAverage_recoloredRepeatedCount_initial_sub_le color pairs blocked common background old slots j
      (priorInGroup prior j) v hFresh xx yy hOther hPrior
  · rw [if_neg hv]
    exact abs_historyAverage_recoloredRepeatedCount_outside_sub_le color pairs blocked common background old slots j
      (priorInGroup prior j) v hFresh xx yy hOther hPrior full hv different endpoints outsideCost costNonneg (costBound hv)

end InitialStep

section RequestStep

variable {J : Type*} {A C : J → Type*} [DecidableEq J] [∀ j, DecidableEq (C j)]
variable {slots : ∀ j, List (A j)}

/-- Swap the two possible values of one request coordinate. -/
def swapRequestValue (j : J) (i : Fin (slots j).length) (a b : C j) :
    Equiv.Perm (ColoringSample (C := C) slots) :=
  Function.Involutive.toPerm (fun x => (x.1, Function.update x.2 j
    (Function.update (x.2 j) i (Equiv.swap a b (x.2 j i))))) (by
      intro x
      apply Prod.ext
      · rfl
      · simp only [Function.update_self, Function.update_idem, Equiv.swap_apply_self,
          Function.update_eq_self])

private theorem read_swapRequestValue_self (j : J) (i : Fin (slots j).length) (a b : C j)
    (x : ColoringSample (C := C) slots) :
    readColoringObservation slots (swapRequestValue j i a b x) (.inr ⟨j, i⟩) =
      Equiv.swap a b (readColoringObservation slots x (.inr ⟨j, i⟩)) := by
  change Function.update x.2 j (Function.update (x.2 j) i (Equiv.swap a b (x.2 j i))) j i =
    Equiv.swap a b (x.2 j i)
  simp only [Function.update_self]

private theorem read_swapRequestValue_of_ne (j : J) (i : Fin (slots j).length) (a b : C j)
    (x : ColoringSample (C := C) slots) {o : ColoringObservation slots} (ho : o ≠ .inr ⟨j, i⟩) :
    readColoringObservation slots (swapRequestValue j i a b x) o = readColoringObservation slots x o := by
  cases o with
  | inl p => rfl
  | inr p =>
      obtain ⟨k, t⟩ := p
      change Function.update x.2 j (Function.update (x.2 j) i (Equiv.swap a b (x.2 j i))) k t = x.2 k t
      by_cases hk : k = j
      · subst k
        have ht : t ≠ i := fun he => ho (by rw [he])
        simp only [Function.update_self, Function.update_of_ne ht]
      · simp only [Function.update_of_ne hk]

variable [Fintype J] [∀ j, DecidableEq (A j)] [∀ j, Fintype (A j ↪ C j)] [∀ j, Fintype (C j)]
variable [∀ j, Fintype (A j)]
variable {P : Type*} [DecidableEq P]

/-- The request increment bound for the joint coloring history, with
arbitrary prior observations of the other coordinates. -/
theorem abs_historyAverage_repeatedColorsInSample_request_step_le
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (prior : Finset (ColoringObservation slots)) (j : J) (i : Fin (slots j).length)
    (fresh : Sum.inr ⟨j, i⟩ ∉ prior) (x y : ColoringSample (C := C) slots)
    (same : ∀ o ∈ prior, readColoringObservation slots x o = readColoringObservation slots y o) :
    let score := repeatedColorsInSample color pairs blocked common slots
    let history := observedValues (readColoringObservation slots) (insert (Sum.inr ⟨j, i⟩) prior)
    |historyAverage history score x - historyAverage history score y| ≤ 4 := by
  let a := x.2 j i
  let b := y.2 j i
  let o : ColoringObservation slots := .inr ⟨j, i⟩
  let read := readColoringObservation (C := C) slots
  let history := observedValues read (insert o prior)
  let score := repeatedColorsInSample color pairs blocked common slots
  let e := swapRequestValue j i a b
  change |historyAverage history score x - historyAverage history score y| ≤ 4
  apply abs_historyAverage_sub_le_of_coupling history score x y e
  · intro z
    dsimp only [history]
    rw [observedValues_eq_iff, observedValues_eq_iff]
    have hNew : read (e z) o = Equiv.swap a b (read z o) := read_swapRequestValue_self j i a b z
    have hOld (k : ColoringObservation slots) (hk : k ∈ prior) : read (e z) k = read z k :=
      read_swapRequestValue_of_ne j i a b z (fun h => fresh (h ▸ hk))
    have hx : read x o = a := rfl
    have hy : read y o = b := rfl
    constructor
    · intro h k hk
      rcases Finset.mem_insert.mp hk with he | hk
      · subst k
        rw [hNew, h o (Finset.mem_insert_self ..), hx, hy, Equiv.swap_apply_left]
      · exact (hOld k hk).trans ((h k (Finset.mem_insert_of_mem hk)).trans (same k hk))
    · intro h k hk
      rcases Finset.mem_insert.mp hk with he | hk
      · subst k
        have h' := h o (Finset.mem_insert_self ..)
        rw [hNew, hy] at h'
        exact ((Equiv.swap a b).injective (h'.trans (Equiv.swap_apply_left a b).symm)).trans hx.symm
      · exact (hOld k hk).symm.trans ((h k (Finset.mem_insert_of_mem hk)).trans (same k hk).symm)
  · intro z _
    exact abs_card_cleanRepeatedColors_request_update_le color pairs blocked common z.1 slots z.2 j i
      (Equiv.swap a b (z.2 j i))

end RequestStep

section TailBound

variable {J : Type*} {A C : J → Type*} [Fintype J] [DecidableEq J] [∀ j, Fintype (A j)]
variable [∀ j, DecidableEq (A j)] [∀ j, DecidableEq (C j)] [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
variable [∀ j, Fintype (A j ↪ C j)] {P : Type*} [DecidableEq P]

variable [∀ j, Nonempty (A j ↪ C j)]

/-- The concrete coloring statistic in the finite exposure theorem.
Recording every palette slot and request determines the final count. -/
theorem finiteAverage_repeatedColorsInSample_low_le (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (slots : ∀ j, List (A j))
    (order : List (ColoringObservation slots)) (complete : ∀ o, o ∈ order)
    (bound : ℕ → ℝ) (threshold : ℝ) (hThreshold : 0 ≤ threshold)
    (pairwise : ∀ i < order.length, ∀ x y : ColoringSample (C := C) slots,
      (∀ k ∈ (order.take i).toFinset, readColoringObservation slots x k = readColoringObservation slots y k) →
      let score := repeatedColorsInSample color pairs blocked common slots
      let history := observedValues (readColoringObservation slots) (order.take (i + 1)).toFinset
      |historyAverage history score x - historyAverage history score y| ≤ bound i) :
    let score := repeatedColorsInSample color pairs blocked common slots
    (open Classical in finiteAverage (fun x => if threshold ≤ finiteAverage score - score x then (1 : ℝ) else 0)) ≤
      Real.exp (-(threshold ^ 2) / (2 * (∑ i ∈ Finset.range order.length, bound i ^ 2))) := by
  dsimp only
  refine finiteAverage_score_low_le_of_observationOrder (readColoringObservation slots) order _ bound threshold
    hThreshold ?_ pairwise
  intro x y h
  exact congrArg (repeatedColorsInSample color pairs blocked common slots)
    (coloringSample_eq_of_observations_eq slots x y (fun o => h o (List.mem_toFinset.mpr (complete o))))

private theorem list_toFinset_map_embedding {T U : Type*} [DecidableEq T] [DecidableEq U]
    (e : T ↪ U) (l : List T) : (l.map e).toFinset = l.toFinset.map e := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map]

/-- Exposing all initial slots followed by all requested colors gives the
lower-tail estimate for the actual joint coloring sample. -/
theorem finiteAverage_repeatedColorsInSample_low_le_twoStages
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (slots : ∀ j, List (A j)) (initial : List (Sigma A)) (requests : List (Σ j, Fin (slots j).length))
    (initialOnce : initial.Nodup) (requestsOnce : requests.Nodup)
    (initialComplete : ∀ p, p ∈ initial) (requestsComplete : ∀ p, p ∈ requests)
    (full : ∀ j (g : A j ↪ C j), Function.Surjective g)
    (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (endpoints : ∀ p ∈ pairs, p.1.2 ∈ slots p.1.1 ∧ p.2.2 ∈ slots p.2.1)
    (cost bound : ℕ → ℝ) (nonneg : ∀ i, 0 ≤ cost i)
    (outsideBound : ∀ i (hi : i < initial.length),
      let p := initial[i]
      p.2 ∉ slots p.1 → ∀ w : RemainingSlots (priorInGroup (initial.take i).toFinset p.1) p.2, w.val ∉ slots p.1 →
        ∑ z ∈ ({p.2, w.val} : Finset (A p.1)), blockingWeight C pairs blocked p.1 z ≤ cost i)
    (initialBound : ∀ i (hi : i < initial.length),
      let p := initial[i]
      let remaining := RemainingSlots (priorInGroup (initial.take i).toFinset p.1) p.2
      let near := (Finset.univ : Finset remaining).filter (fun w => w.val ∈ slots p.1)
      (if p.2 ∈ slots p.1 then 2 else cost i + 2 * (near.card : ℝ) / (Fintype.card remaining : ℝ)) ≤ bound i)
    (threshold : ℝ) (hThreshold : 0 ≤ threshold) :
    let score := repeatedColorsInSample color pairs blocked common slots
    (open Classical in finiteAverage (fun x => if threshold ≤ finiteAverage score - score x then (1 : ℝ) else 0)) ≤
      Real.exp (-(threshold ^ 2) /
        (2 * ((∑ i ∈ Finset.range initial.length, bound i ^ 2) + 16 * (requests.length : ℝ)))) := by
  let first : List (ColoringObservation slots) := initial.map Function.Embedding.inl
  let second : List (ColoringObservation slots) := requests.map Function.Embedding.inr
  let order := first ++ second
  let step (i : ℕ) := if i < initial.length then bound i else 4
  have hFirst : first.length = initial.length := List.length_map ..
  have hLength : order.length = initial.length + requests.length := by simp [order, first, second]
  have hComplete (o : ColoringObservation slots) : o ∈ order := by
    cases o with
    | inl p => exact List.mem_append_left _ (List.mem_map.mpr ⟨p, initialComplete p, rfl⟩)
    | inr p => exact List.mem_append_right _ (List.mem_map.mpr ⟨p, requestsComplete p, rfl⟩)
  have hOnce : order.Nodup := by
    apply (initialOnce.map Function.Embedding.inl.injective).append
      (requestsOnce.map Function.Embedding.inr.injective)
    intro p hp hq
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hp
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hq
    have h : (Sum.inl a : ColoringObservation slots) = Sum.inr b := ha.trans hb.symm
    exact Sum.inl_ne_inr h
  have hCost : (∑ i ∈ Finset.range order.length, step i ^ 2) =
      (∑ i ∈ Finset.range initial.length, bound i ^ 2) + 16 * (requests.length : ℝ) := by
    rw [hLength, Finset.sum_range_add]
    have hLeft : (∑ i ∈ Finset.range initial.length, step i ^ 2) =
        ∑ i ∈ Finset.range initial.length, bound i ^ 2 := by
      exact Finset.sum_congr rfl fun i hi => by simp only [step, if_pos (Finset.mem_range.mp hi)]
    have hRight : (∑ i ∈ Finset.range requests.length, step (initial.length + i) ^ 2) =
        16 * (requests.length : ℝ) := by
      calc
        _ = ∑ _ ∈ Finset.range requests.length, (4 : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [step, if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _))]
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
    rw [hLeft, hRight]
  dsimp only
  rw [← hCost]
  apply finiteAverage_repeatedColorsInSample_low_le color pairs blocked common slots order hComplete step threshold hThreshold
  intro i hi x y same
  dsimp only
  by_cases hInit : i < initial.length
  · have hTake (k : ℕ) (hk : k ≤ initial.length) :
        (order.take k).toFinset = (initial.take k).toFinset.map Function.Embedding.inl := by
      change ((first ++ second).take k).toFinset = _
      rw [List.take_append_of_le_length (hFirst.symm ▸ hk)]
      change ((initial.map Function.Embedding.inl).take k).toFinset = _
      rw [← List.map_take, list_toFinset_map_embedding]
    have hSame (p : Sigma A) (hp : p ∈ (initial.take i).toFinset) : readInitialColor x.1 p = readInitialColor y.1 p :=
      same (.inl p) (by rw [hTake i hInit.le]; exact Finset.mem_map.mpr ⟨p, hp, rfl⟩)
    rw [hTake (i + 1) (Nat.succ_le_of_lt hInit), take_succ_toFinset_eq_insert hInit, show step i = bound i from if_pos hInit]
    have hFresh := getElem_not_mem_take_toFinset hInit initialOnce
    have hOutside := outsideBound i hInit
    have hBound := initialBound i hInit
    generalize initial[i] = p at hFresh hOutside hBound ⊢
    obtain ⟨j, v⟩ := p
    exact (abs_historyAverage_repeatedColorsInSample_initial_step_le color pairs blocked common slots
      (initial.take i).toFinset j v hFresh x y hSame (full j) different endpoints (cost i) (nonneg i) hOutside).trans hBound
  · have hRight : first.length ≤ i := hFirst.symm ▸ (Nat.le_of_not_gt hInit)
    have hRequest : order[i] ∈ second := by
      change (first ++ second)[i] ∈ second
      rw [List.getElem_append_right hRight]
      exact List.getElem_mem ..
    obtain ⟨⟨j, k⟩, _, hk⟩ := List.mem_map.mp hRequest
    change Sum.inr ⟨j, k⟩ = order[i] at hk
    have hFresh : Sum.inr ⟨j, k⟩ ∉ (order.take i).toFinset := hk.symm ▸ getElem_not_mem_take_toFinset hi hOnce
    rw [take_succ_toFinset_eq_insert hi, ← hk, show step i = 4 from if_neg hInit]
    exact abs_historyAverage_repeatedColorsInSample_request_step_le color pairs blocked common
      (order.take i).toFinset j k hFresh x y same

end TailBound

end MolloyReed.RandomClassColors
