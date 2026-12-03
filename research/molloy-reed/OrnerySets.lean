import DenseColorClasses

/-! Bounds for dense clusters whose color classes nearly fill the palette.
This uses short augmentations of a maximum matching to obtain the kernel
bounds used in §2.2 of Molloy and Reed's total coloring proof. -/

namespace MolloyReed

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V)

/-- A maximum matching in the complement has one endpoint of each matched
pair that sees all but at most one unmatched vertex. Simultaneously keeping
those endpoints and removing the exceptions gives a common set of full
neighbors among the unmatched vertices. -/
theorem exists_matching_kernel {S : Finset V} {M : Finset (V × V)}
    (hM : IsComplementMatching G S M)
    (hMax : ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card) :
    ∃ A X : Finset V, A ⊆ S ∧ X ⊆ S ∧ Disjoint A X ∧ X.card = M.card ∧
      (S \ A).card ≤ 3 * M.card ∧ (∀ a ∈ A, ∀ b ∈ S \ X, a ≠ b → G.Adj a b) ∧
      A ⊆ S \ matchingVertices M := by
  classical
  let U := S \ matchingVertices M
  let weak (p : V × V) := if ∃ u ∈ U, ¬G.Adj p.1 u then p.1 else p.2
  let strong (p : V × V) := if ∃ u ∈ U, ¬G.Adj p.1 u then p.2 else p.1
  let misses (p : V × V) := U.filter fun u => ¬G.Adj (strong p) u
  let X := M.image weak
  let bad := M.biUnion misses
  let A := U \ bad
  have hWeak (p : V × V) : weak p ∈ pairVertices p := by
    by_cases h : ∃ u ∈ U, ¬G.Adj p.1 u <;> simp [weak, pairVertices, h]
  have hStrong (p : V × V) (v : V) (hv : v ∈ pairVertices p) (hne : v ≠ weak p) :
      v = strong p := by
    have h := (show v = p.1 ∨ v = p.2 by simpa [pairVertices] using hv)
    by_cases he : ∃ u ∈ U, ¬G.Adj p.1 u
    · have := h.resolve_left (by simpa [weak, he] using hne)
      simpa [strong, he] using this
    · have := h.resolve_right (by simpa [weak, he] using hne)
      simpa [strong, he] using this
  have hAtMost (p : V × V) (hp : p ∈ M) : (misses p).card ≤ 1 := by
    by_cases he : ∃ u ∈ U, ¬G.Adj p.1 u
    · obtain ⟨u, hu, huAdj⟩ := he
      have hExist : ∃ z ∈ U, ¬G.Adj p.1 z := ⟨u, hu, huAdj⟩
      have hSub : misses p ⊆ {u} := by
        intro w hw
        obtain ⟨hwU, hwAdj⟩ := Finset.mem_filter.mp hw
        apply Finset.mem_singleton.mpr
        by_contra hne
        apply hM.no_two_replacements hMax hp hu hwU (Ne.symm hne) huAdj
        simpa [strong, hExist] using hwAdj
      simpa using Finset.card_le_card hSub
    · have hEmpty : misses p = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨huU, huAdj⟩ := Finset.mem_filter.mp hu
        exact he ⟨u, huU, by simpa [strong, he] using huAdj⟩
      simp [hEmpty]
  have hBadSub : bad ⊆ U := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  have hBad : bad.card ≤ M.card := calc
    _ ≤ ∑ p ∈ M, (misses p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ M, 1 := Finset.sum_le_sum hAtMost
    _ = _ := by simp
  have hACount : A.card + bad.card = U.card := Finset.card_sdiff_add_card_eq_card hBadSub
  have hU : U.card + 2 * M.card = S.card := hM.card_unmatched
  have hASub : A ⊆ S := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hXSub : X ⊆ matchingVertices M := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_biUnion.mpr ⟨p, hp, hWeak p⟩
  have hXCard : X.card = M.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    by_contra hne
    exact Finset.disjoint_left.mp (hM.disjoint hp hq hne) (hWeak p) (he.symm ▸ hWeak q)
  have hDisj : Disjoint A X := Finset.disjoint_left.mpr fun v hv hvX =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2 (hXSub hvX)
  have hCount := Finset.card_sdiff_add_card_eq_card hASub
  refine ⟨A, X, hASub, hXSub.trans hM.vertices_subset, hDisj, hXCard, by omega, ?_, Finset.sdiff_subset⟩
  intro a ha b hb hne
  obtain ⟨haU, haBad⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbS, hbX⟩ := Finset.mem_sdiff.mp hb
  by_cases hbCov : b ∈ matchingVertices M
  · obtain ⟨p, hp, hbp⟩ := Finset.mem_biUnion.mp hbCov
    have hbStrong : b = strong p :=
      hStrong p b hbp (fun he => hbX (Finset.mem_image.mpr ⟨p, hp, he.symm⟩))
    by_contra hab
    exact haBad (Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_filter.mpr ⟨haU, fun h => hab (hbStrong ▸ h.symm)⟩⟩)
  · exact hM.adj_of_unmatched hMax haU (Finset.mem_sdiff.mpr ⟨hbS, hbCov⟩) hne

variable [Fintype V] [DecidableRel G.Adj]

/-- Counting the same crossing edges from their two endpoints. -/
theorem sum_insideDegree_comm (S T : Finset V) :
    (∑ v ∈ S, insideDegree G T v) = ∑ v ∈ T, insideDegree G S v := by
  simp_rw [insideDegree_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : G.Adj w v
  · simp [h, h.symm]
  · have h' : ¬G.Adj v w := fun hvw => h hvw.symm
    simp [h, h']

private theorem insideDegree_sdiff_add (S T : Finset V) (hT : T ⊆ S) (v : V) :
    insideDegree G (S \ T) v + insideDegree G T v = insideDegree G S v := by
  let N := G.neighborFinset v
  have hSub : N ∩ T ⊆ N ∩ S := Finset.inter_subset_inter_left hT
  have hEq : N ∩ (S \ T) = (N ∩ S) \ (N ∩ T) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  unfold insideDegree
  change #(N ∩ (S \ T)) + #(N ∩ T) = #(N ∩ S)
  rw [hEq, Finset.card_sdiff_add_card_eq_card hSub]

private theorem insideDegree_full_on (S : Finset V) (a : V) (ha : a ∈ S)
    (hAdj : ∀ b ∈ S, a ≠ b → G.Adj a b) :
    insideDegree G S a + 1 = S.card := by
  have hEq : G.neighborFinset a ∩ S = S.erase a := by
    ext b
    simp only [Finset.mem_inter, Finset.mem_erase, G.mem_neighborFinset]
    exact ⟨fun ⟨hab, hb⟩ => ⟨hab.ne.symm, hb⟩,
      fun ⟨hne, hb⟩ => ⟨hAdj b hb hne.symm, hb⟩⟩
  rw [insideDegree, hEq, Finset.card_erase_add_one ha]

/-- A dense cluster that uses almost all the palette has few pairs, few
vertices outside its kernel, and a small cut. The parameter \(k\) is the
number of spare palette entries allowed. -/
theorem near_full_palette_kernel_bounds {S : Finset V} {M : Finset (V × V)}
    (d k : ℕ) (hd : 0 < d) (reg : G.IsRegularOfDegree d)
    (hS : ∀ v ∈ S, 3 * d ≤ 4 * insideDegree G S v) (size : S.card ≤ 2 * d)
    (hM : IsComplementMatching G S M)
    (hMax : ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card)
    (few : 12 * M.card ≤ d) (palette : (matchingClasses S M).card ≤ d + 1)
    (full : d + 1 ≤ (matchingClasses S M).card + k) :
    ∃ A : Finset V, A ⊆ S ∧
      (∀ a ∈ A, outsideDegree G S a ≤ k ∧
        (matchingClasses S M).card + outsideDegree G S a ≤ d + 1) ∧
      M.card ≤ 4 * k ∧ S.card ≤ d + 1 + 4 * k ∧
      (S \ A).card ≤ 12 * k ∧ cutSize G S ≤ 14 * k * d ∧ A ⊆ S \ matchingVertices M := by
  obtain ⟨A, X, hASub, hXSub, hAX, hX, hFew, hAdj, hUnmatched⟩ := exists_matching_kernel G hM hMax
  have hSX : (S \ X).card = (matchingClasses S M).card := by
    rw [Finset.card_sdiff_of_subset hXSub, hX, hM.card_classes]
  have hc (a : V) (ha : a ∈ A) : insideDegree G (S \ X) a + 1 = (matchingClasses S M).card := by
    have haX : a ∈ S \ X := Finset.mem_sdiff.mpr
      ⟨hASub ha, fun hx => Finset.disjoint_left.mp hAX ha hx⟩
    rw [← hSX]
    exact insideDegree_full_on G _ a haX (hAdj a ha)
  have hBudgets (a : V) (ha : a ∈ A) :
      insideDegree G X a + outsideDegree G S a ≤ k := by
    have hPart := insideDegree_sdiff_add G S X hXSub a
    have hTotal := insideDegree_add_outsideDegree G S a
    rw [reg.degree_eq] at hTotal
    have := hc a ha
    omega
  have hHalf (v : V) (hv : v ∈ X) : d ≤ 2 * insideDegree G A v := by
    have hIn := hS v (hXSub hv)
    have hLoss := insideDegree_le_add_sdiff G S A v
    omega
  have hAUpper : A.card ≤ 2 * d := (Finset.card_le_card hASub).trans size
  have hMatchCount : d * M.card ≤ (4 * k) * d := calc
    _ = ∑ _ ∈ X, d := by simp [hX, Nat.mul_comm]
    _ ≤ ∑ v ∈ X, 2 * insideDegree G A v := Finset.sum_le_sum hHalf
    _ = ∑ v ∈ A, 2 * insideDegree G X v := by rw [← Finset.mul_sum, ← Finset.mul_sum, sum_insideDegree_comm]
    _ ≤ ∑ _ ∈ A, 2 * k := Finset.sum_le_sum fun v hv =>
      Nat.mul_le_mul_left _ (by have := hBudgets v hv; omega)
    _ = (2 * k) * A.card := by simp [Nat.mul_comm]
    _ ≤ (2 * k) * (2 * d) := Nat.mul_le_mul_left _ hAUpper
    _ = _ := by ring
  have hPairs : M.card ≤ 4 * k := by
    apply Nat.le_of_mul_le_mul_left _ hd
    simpa [Nat.mul_comm] using hMatchCount
  have hAOut (a : V) (ha : a ∈ A) : outsideDegree G S a ≤ k ∧
      (matchingClasses S M).card + outsideDegree G S a ≤ d + 1 := by
    have hK := hBudgets a ha
    have hPart := insideDegree_sdiff_add G S X hXSub a
    have hTotal := insideDegree_add_outsideDegree G S a
    rw [reg.degree_eq] at hTotal
    have hFull := hc a ha
    omega
  have hRemainder : (S \ A).card ≤ 12 * k := by omega
  have hSize : S.card ≤ d + 1 + 4 * k := by
    have hClass := hM.card_classes
    have hCount := hM.card_unmatched
    omega
  refine ⟨A, hASub, hAOut, hPairs, hSize, hRemainder, ?_, hUnmatched⟩
  have hOther (v : V) : outsideDegree G S v ≤ d := by
    have hTotal := insideDegree_add_outsideDegree G S v
    rw [reg.degree_eq] at hTotal
    omega
  calc
    cutSize G S = (∑ v ∈ S \ A, outsideDegree G S v) +
        (∑ v ∈ A, outsideDegree G S v) := by
      unfold cutSize
      rw [Finset.sum_sdiff hASub]
    _ ≤ (∑ _ ∈ S \ A, d) + ∑ _ ∈ A, k :=
      Nat.add_le_add (Finset.sum_le_sum fun v _ => hOther v)
        (Finset.sum_le_sum fun v hv => (hAOut v hv).1)
    _ = (S \ A).card * d + A.card * k := by simp
    _ ≤ (12 * k) * d + (2 * d) * k :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hRemainder) (Nat.mul_le_mul_right _ hAUpper)
    _ = _ := by ring

/-- The cap cannot bind when the dense cluster's classes leave very few
spare colors. Consequently the selected matching gives the kernel and cut
bounds in this case. -/
theorem denseCluster_near_full_unmatched_kernel {S : Finset V} {M : Finset (V × V)} {center : V}
    (d k : ℕ) (hd : 0 < d) (reg : G.IsRegularOfDegree d)
    (hCenter : IsDenseCenter G d 2000000 center) (hCluster : DenseCluster G d center S)
    (hM : IsComplementMatching G S M) (cap : M.card ≤ d / 100000)
    (cappedOrMax : M.card = d / 100000 ∨
      ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card)
    (palette : (matchingClasses S M).card ≤ d + 1)
    (full : d + 1 ≤ (matchingClasses S M).card + k) (smallGap : 2000000 * k ≤ d) :
    ∃ A : Finset V, A ⊆ S ∧
      (∀ a ∈ A, outsideDegree G S a ≤ k ∧
        (matchingClasses S M).card + outsideDegree G S a ≤ d + 1) ∧
      M.card ≤ 4 * k ∧ S.card ≤ d + 1 + 4 * k ∧
      (S \ A).card ≤ 12 * k ∧ cutSize G S ≤ 14 * k * d ∧ A ⊆ S \ matchingVertices M := by
  let N := G.neighborFinset center
  have hN : N.card = d := reg.degree_eq center
  have hGain : 1000000 * (S \ N).card ≤ 9 * d := by
    apply Nat.le_of_mul_le_mul_left _ hd
    have hSource : 2000000 * cutSize G N ≤ d * d := by simpa [IsDenseCenter, N, pow_two] using hCenter
    calc
      _ = 1000000 * (d * (S \ N).card) := by ring
      _ ≤ 1000000 * (18 * cutSize G N) := Nat.mul_le_mul_left _ hCluster.gained
      _ = 9 * (2000000 * cutSize G N) := by ring
      _ ≤ 9 * (d * d) := Nat.mul_le_mul_left _ hSource
      _ = _ := by ring
  have hSize : S.card ≤ d + (S \ N).card := by
    have hSplit := Finset.card_sdiff_add_card_inter S N
    have hInter : (S ∩ N).card ≤ N.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hMax : ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card := by
    rcases cappedOrMax with hCap | hMax
    · exfalso
      have hFloor : d < (M.card + 1) * 100000 := by
        rw [hCap]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 100000)).mp (Nat.lt_succ_self _)
      have hClass := hM.card_classes
      have hUnmatched := hM.card_unmatched
      omega
    · exact hMax
  exact near_full_palette_kernel_bounds G d k hd reg hCluster.inside (by omega)
    hM hMax (by omega) palette full

/-- The degree and cut bounds of the near-full kernel. -/
theorem denseCluster_near_full_kernel {S : Finset V} {M : Finset (V × V)} {center : V}
    (d k : ℕ) (hd : 0 < d) (reg : G.IsRegularOfDegree d)
    (hCenter : IsDenseCenter G d 2000000 center) (hCluster : DenseCluster G d center S)
    (hM : IsComplementMatching G S M) (cap : M.card ≤ d / 100000)
    (cappedOrMax : M.card = d / 100000 ∨
      ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card)
    (palette : (matchingClasses S M).card ≤ d + 1)
    (full : d + 1 ≤ (matchingClasses S M).card + k) (smallGap : 2000000 * k ≤ d) :
    ∃ A : Finset V, A ⊆ S ∧
      (∀ a ∈ A, outsideDegree G S a ≤ k ∧
        (matchingClasses S M).card + outsideDegree G S a ≤ d + 1) ∧
      M.card ≤ 4 * k ∧ S.card ≤ d + 1 + 4 * k ∧
      (S \ A).card ≤ 12 * k ∧ cutSize G S ≤ 14 * k * d := by
  obtain ⟨A, hSub, hDegree, hPairs, hSize, hRest, hCut, _⟩ :=
    denseCluster_near_full_unmatched_kernel G d k hd reg hCenter hCluster hM cap cappedOrMax palette full smallGap
  exact ⟨A, hSub, hDegree, hPairs, hSize, hRest, hCut⟩

/-- Colors of the edges from a vertex to the complement of its cluster. -/
def externalColors {P : Type*} [DecidableEq P] (S : Finset V) (label : V → V → P) (v : V) :
    Finset P := ((G.neighborFinset v) \ S).image (label v)

/-- A color is overused if it appears at enough distinct internal endpoints
of crossing edges. For a proper edge coloring this also counts the crossing
edges of that color. -/
def overusedColors {P : Type*} [Fintype P] [DecidableEq P] (S : Finset V)
    (label : V → V → P) (threshold : ℕ) : Finset P :=
  Finset.univ.filter fun a => threshold ≤ (S.filter fun v => a ∈ externalColors G S label v).card

private theorem sum_externalColor_incidence_le_cut {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset V) (label : V → V → P) :
    (∑ a : P, (S.filter fun v => a ∈ externalColors G S label v).card) ≤ cutSize G S := by
  have hCol (a : P) : (S.filter fun v => a ∈ externalColors G S label v).card =
      ∑ v ∈ S, if a ∈ externalColors G S label v then 1 else 0 :=
    (Finset.sum_boole _ _).symm
  simp_rw [hCol]
  rw [Finset.sum_comm, cutSize]
  apply Finset.sum_le_sum
  intro v _
  rw [Finset.sum_boole]
  have hFilter : (Finset.univ : Finset P).filter (fun a => a ∈ externalColors G S label v) =
      externalColors G S label v := by ext a; simp
  change ((Finset.univ : Finset P).filter (fun a => a ∈ externalColors G S label v)).card ≤ _
  rw [hFilter]
  exact Finset.card_image_le

/-- The number of colors that reach a given crossing-edge frequency is
bounded by the cut size divided by that frequency. -/
theorem threshold_mul_card_overusedColors_le_cut {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset V) (label : V → V → P) (threshold : ℕ) :
    threshold * (overusedColors G S label threshold).card ≤ cutSize G S := by
  let frequent := overusedColors G S label threshold
  let usedAt (a : P) := S.filter fun v => a ∈ externalColors G S label v
  calc
    _ = ∑ _ ∈ frequent, threshold := by simp [frequent, Nat.mul_comm]
    _ ≤ ∑ a ∈ frequent, (usedAt a).card := Finset.sum_le_sum fun _ ha => (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a : P, (usedAt a).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := sum_externalColor_incidence_le_cut G S label

/-- Excluding the overused colors leaves room for every class. The
arithmetic assumptions are satisfied by the polylogarithmic thresholds
in the dense-cluster construction at sufficiently large degree. -/
theorem palette_after_excluding_overused {S : Finset V} {M : Finset (V × V)} {center : V}
    (d k limit : ℕ) (hd : 0 < d) (reg : G.IsRegularOfDegree d)
    (label : V → V → Fin (d + 1))
    (hCenter : IsDenseCenter G d 2000000 center) (hCluster : DenseCluster G d center S)
    (hM : IsComplementMatching G S M) (cap : M.card ≤ d / 100000)
    (cappedOrMax : M.card = d / 100000 ∨
      ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card)
    (palette : (matchingClasses S M).card ≤ d + 1)
    (full : d + 1 ≤ (matchingClasses S M).card + k) (smallGap : 2000000 * k ≤ d)
    (smallLimit : 2 * limit ≤ d)
    (enough : 28 * k * (limit + 4 * k + 1) + 13 * k ≤ d) :
    (matchingClasses S M).card + (overusedColors G S label (d - limit)).card ≤ d + 1 := by
  obtain ⟨A, hASub, hAOut, _, hSize, hRemainder, hCut⟩ :=
    denseCluster_near_full_kernel G d k hd reg hCenter hCluster hM cap cappedOrMax palette full smallGap
  let overused := overusedColors G S label (d - limit)
  let usedAt (a : Fin (d + 1)) := S.filter fun v => a ∈ externalColors G S label v
  have hMany (a : Fin (d + 1)) (ha : a ∈ overused) : d - limit ≤ (usedAt a).card :=
    (Finset.mem_filter.mp ha).2
  have hBudget := threshold_mul_card_overusedColors_le_cut G S label (d - limit)
  have hOverused : overused.card ≤ 28 * k := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d * overused.card ≤ (2 * (d - limit)) * overused.card := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((d - limit) * overused.card) := by ring
      _ ≤ 2 * cutSize G S := Nat.mul_le_mul_left _ hBudget
      _ ≤ 2 * (14 * k * d) := Nat.mul_le_mul_left _ hCut
      _ = _ := by ring
  have hMiss (a : Fin (d + 1)) (ha : a ∈ overused) :
      (S \ usedAt a).card ≤ limit + 4 * k + 1 := by
    have hSub : usedAt a ⊆ S := Finset.filter_subset _ _
    have hCount := Finset.card_sdiff_add_card_eq_card hSub
    have h := hMany a ha
    omega
  let missing := overused.biUnion fun a => S \ usedAt a
  have hMissing : missing.card ≤ 28 * k * (limit + 4 * k + 1) := calc
    _ ≤ ∑ a ∈ overused, (S \ usedAt a).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ overused, (limit + 4 * k + 1) := Finset.sum_le_sum hMiss
    _ = overused.card * (limit + 4 * k + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hOverused
  have hClass := hM.card_classes
  have hCount := Finset.card_sdiff_add_card_eq_card hASub
  obtain ⟨v, hv⟩ := Finset.sdiff_nonempty_of_card_lt_card (by omega : missing.card < A.card)
  obtain ⟨hvA, hvGood⟩ := Finset.mem_sdiff.mp hv
  have hContains : overused ⊆ externalColors G S label v := by
    intro a ha
    by_contra hNot
    apply hvGood
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_sdiff.mpr
      ⟨hASub hvA, fun h => hNot (Finset.mem_filter.mp h).2⟩⟩
  have hOutside : overused.card ≤ outsideDegree G S v :=
    (Finset.card_le_card hContains).trans Finset.card_image_le
  exact (Nat.add_le_add_left hOutside _).trans (hAOut v hvA).2

end MolloyReed
