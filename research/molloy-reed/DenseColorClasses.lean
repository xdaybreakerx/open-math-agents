import DenseSets

/-! The singleton and pair color classes of §2.1 in Molloy and Reed,
*A Bound on the Total Chromatic Number*. -/

namespace MolloyReed

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V)

/-- The endpoint set of a represented pair. -/
def pairVertices (p : V × V) : Finset V := {p.1, p.2}

/-- A matching of nonedges in a set. Each pair is given an orientation to
represent it, and distinct pairs have disjoint endpoints. -/
structure IsComplementMatching (S : Finset V) (M : Finset (V × V)) : Prop where
  pair : ∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2
  disjoint : (M : Set (V × V)).PairwiseDisjoint pairVertices

/-- The set of vertices covered by the pairs of a matching. -/
def matchingVertices (M : Finset (V × V)) : Finset V := M.biUnion pairVertices

/-- The unmatched vertices give singleton classes, and the matched nonedges
give classes of size two. -/
def matchingClasses (S : Finset V) (M : Finset (V × V)) : Finset (Finset V) :=
  M.image pairVertices ∪ (S \ matchingVertices M).image singleton

namespace IsComplementMatching

variable {G} {S : Finset V} {M : Finset (V × V)}

theorem mono (h : IsComplementMatching G S M) {M' : Finset (V × V)} (hm : M' ⊆ M) :
    IsComplementMatching G S M' :=
  ⟨fun p hp => h.pair p (hm hp), fun _ ha _ hb hab => h.disjoint (hm ha) (hm hb) hab⟩

theorem vertices_subset (h : IsComplementMatching G S M) : matchingVertices M ⊆ S := by
  apply Finset.biUnion_subset.mpr
  intro p hp v hv
  have he := h.pair p hp
  rcases (show v = p.1 ∨ v = p.2 by simpa [pairVertices] using hv) with rfl | rfl
  · exact he.1
  · exact he.2.1

theorem card_vertices (h : IsComplementMatching G S M) : (matchingVertices M).card = 2 * M.card := by
  rw [matchingVertices, Finset.card_biUnion h.disjoint]
  calc
    _ = ∑ _ ∈ M, 2 := Finset.sum_congr rfl fun p hp => by
      have hne := (h.pair p hp).2.2.1
      simp [pairVertices, hne]
    _ = _ := by simp [Nat.mul_comm]

theorem card_unmatched (h : IsComplementMatching G S M) :
    (S \ matchingVertices M).card + 2 * M.card = S.card := by
  rw [← h.card_vertices, Finset.card_sdiff_add_card_eq_card h.vertices_subset]

private theorem insert_pair (h : IsComplementMatching G S M) (p : V × V)
    (hPair : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2)
    (hFree : Disjoint (pairVertices p) (matchingVertices M)) :
    IsComplementMatching G S (insert p M) := by
  have disjointOld (q : V × V) (hq : q ∈ M) :
      Disjoint (pairVertices p) (pairVertices q) :=
    hFree.mono_right (fun _ hv => Finset.mem_biUnion.mpr ⟨q, hq, hv⟩)
  constructor
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact hPair
    · exact h.pair q hq'
  · intro q hq r hr hqr
    rcases Finset.mem_insert.mp hq with heq | hq'
    · subst q
      rcases Finset.mem_insert.mp hr with her | hr'
      · exact (hqr her.symm).elim
      · exact disjointOld r hr'
    · rcases Finset.mem_insert.mp hr with her | hr'
      · subst r
        exact (disjointOld q hq').symm
      · exact h.disjoint hq' hr' hqr

private theorem pair_notMem_of_disjoint {p : V × V}
    (hFree : Disjoint (pairVertices p) (matchingVertices M)) : p ∉ M := by
  intro hp
  have hv : p.1 ∈ pairVertices p := by simp [pairVertices]
  exact Finset.disjoint_left.mp hFree hv (Finset.mem_biUnion.mpr ⟨p, hp, hv⟩)

private theorem disjoint_erase (h : IsComplementMatching G S M) {p : V × V} (hp : p ∈ M) :
    Disjoint (pairVertices p) (matchingVertices (M.erase p)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hvRest
  obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp hvRest
  obtain ⟨hne, hqM⟩ := Finset.mem_erase.mp hq
  exact Finset.disjoint_left.mp (h.disjoint hp hqM hne.symm) hv hvq

private theorem replace_with_unmatched (h : IsComplementMatching G S M) {p : V × V} (hp : p ∈ M)
    {u : V} (hu : u ∈ S \ matchingVertices M) (hNonedge : ¬G.Adj p.1 u) :
    IsComplementMatching G S (insert (p.1, u) (M.erase p)) ∧
      (insert (p.1, u) (M.erase p)).card = M.card := by
  obtain ⟨huS, huFree⟩ := Finset.mem_sdiff.mp hu
  let rest := M.erase p
  have hRest := h.mono (Finset.erase_subset p M)
  have hAvoid := h.disjoint_erase hp
  have hSub : matchingVertices rest ⊆ matchingVertices M :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
  have hpFree : p.1 ∉ matchingVertices rest := fun h =>
    Finset.disjoint_left.mp hAvoid (by simp [pairVertices]) h
  have hFree : Disjoint (pairVertices (p.1, u)) (matchingVertices rest) := by
    exact Finset.disjoint_left.mpr (by simpa [pairVertices] using ⟨hpFree, fun h => huFree (hSub h)⟩)
  have hne : p.1 ≠ u := by
    intro he
    have hm : p.1 ∈ matchingVertices M := Finset.mem_biUnion.mpr ⟨p, hp, by simp [pairVertices]⟩
    exact huFree (he ▸ hm)
  refine ⟨hRest.insert_pair (p.1, u) ⟨(h.pair p hp).1, huS, hne, hNonedge⟩ hFree, ?_⟩
  rw [Finset.card_insert_of_notMem (pair_notMem_of_disjoint hFree)]
  exact Finset.card_erase_add_one hp

end IsComplementMatching

/-- A maximum matching exists even when the set has no nonedges. -/
theorem exists_max_complement_matching [Fintype V] (S : Finset V) :
    ∃ M : Finset (V × V), IsComplementMatching G S M ∧
      ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card := by
  classical
  let choices := (Finset.univ : Finset (Finset (V × V))).filter (IsComplementMatching G S)
  have hEmpty : ∅ ∈ choices := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    constructor
    · simp
    · simp
  obtain ⟨M, hM, hMax⟩ := Finset.exists_max_image choices Finset.card ⟨∅, hEmpty⟩
  exact ⟨M, (Finset.mem_filter.mp hM).2,
    fun M' hm => hMax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩

namespace IsComplementMatching

variable {G} {S : Finset V} {M : Finset (V × V)}

/-- Distinct unmatched vertices in a maximum complement matching must be
adjacent in the original graph. -/
theorem adj_of_unmatched (h : IsComplementMatching G S M)
    (hMax : ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card)
    {u w : V} (hu : u ∈ S \ matchingVertices M) (hw : w ∈ S \ matchingVertices M)
    (hne : u ≠ w) : G.Adj u w := by
  classical
  by_contra hMissing
  obtain ⟨huS, huFree⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hwS, hwFree⟩ := Finset.mem_sdiff.mp hw
  have hf : Disjoint (pairVertices (u, w)) (matchingVertices M) := by
    exact Finset.disjoint_left.mpr (by simpa [pairVertices] using ⟨huFree, hwFree⟩)
  have hNew := h.insert_pair (u, w) ⟨huS, hwS, hne, hMissing⟩ hf
  have hCard := hMax _ hNew
  rw [Finset.card_insert_of_notMem (pair_notMem_of_disjoint hf)] at hCard
  omega

/-- A matched pair cannot be replaced by two disjoint nonedges linking its
endpoints to distinct unmatched vertices. -/
theorem no_two_replacements (h : IsComplementMatching G S M)
    (hMax : ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card)
    {p : V × V} (hp : p ∈ M) {u w : V}
    (hu : u ∈ S \ matchingVertices M) (hw : w ∈ S \ matchingVertices M) (hne : u ≠ w)
    (ha : ¬G.Adj p.1 u) (hb : ¬G.Adj p.2 w) : False := by
  obtain ⟨huS, huFree⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hwS, hwFree⟩ := Finset.mem_sdiff.mp hw
  have hpS := h.pair p hp
  have hUncovered (v : V) (hv : v ∈ pairVertices p) : v ∈ matchingVertices M :=
    Finset.mem_biUnion.mpr ⟨p, hp, hv⟩
  have hp₁ := hUncovered p.1 (by simp [pairVertices])
  have hp₂ := hUncovered p.2 (by simp [pairVertices])
  have hpu : p.1 ≠ u := fun he => huFree (he ▸ hp₁)
  have hpw : p.2 ≠ w := fun he => hwFree (he ▸ hp₂)
  have hpu' : p.2 ≠ u := fun he => huFree (he ▸ hp₂)
  have hpw' : p.1 ≠ w := fun he => hwFree (he ▸ hp₁)
  let rest := M.erase p
  have hRest := h.mono (Finset.erase_subset p M)
  have hAvoid : Disjoint (pairVertices p) (matchingVertices rest) := h.disjoint_erase hp
  have hSubset : matchingVertices rest ⊆ matchingVertices M :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
  let a := (p.1, u)
  let b := (p.2, w)
  have haFree : Disjoint (pairVertices a) (matchingVertices rest) := by
    rw [Finset.disjoint_left]
    intro z hz hzRest
    rcases (show z = p.1 ∨ z = u by simpa [a, pairVertices] using hz) with rfl | rfl
    · exact Finset.disjoint_left.mp hAvoid (by simp [pairVertices]) hzRest
    · exact huFree (hSubset hzRest)
  have hbFree : Disjoint (pairVertices b) (matchingVertices (insert a rest)) := by
    rw [matchingVertices, Finset.biUnion_insert, Finset.disjoint_union_right]
    constructor
    · simp [a, b, pairVertices, hpS.2.2.1, hpu'.symm, hpw', hne]
    · rw [Finset.disjoint_left]
      intro z hz hzRest
      rcases (show z = p.2 ∨ z = w by simpa [b, pairVertices] using hz) with rfl | rfl
      · exact Finset.disjoint_left.mp hAvoid (by simp [pairVertices]) hzRest
      · exact hwFree (hSubset hzRest)
  have hA := hRest.insert_pair a ⟨hpS.1, huS, hpu, ha⟩ haFree
  have hB := hA.insert_pair b ⟨hpS.2.1, hwS, hpw, hb⟩ hbFree
  have hCard := hMax _ hB
  rw [Finset.card_insert_of_notMem (pair_notMem_of_disjoint hbFree),
    Finset.card_insert_of_notMem (pair_notMem_of_disjoint haFree)] at hCard
  dsimp [rest] at hCard
  have hErase := Finset.card_erase_add_one hp
  omega

/-- The nonedge classes cover exactly the original set. -/
theorem classes_cover (h : IsComplementMatching G S M) :
    (matchingClasses S M).biUnion id = S := by
  ext v
  constructor
  · intro hv
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv
    rcases Finset.mem_union.mp hC with hPair | hSingle
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hPair
      exact h.vertices_subset (Finset.mem_biUnion.mpr ⟨p, hp, hvC⟩)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hSingle
      have hvw : v = w := Finset.mem_singleton.mp hvC
      exact hvw ▸ (Finset.mem_sdiff.mp hw).1
  · intro hv
    by_cases hm : v ∈ matchingVertices M
    · obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hm
      exact Finset.mem_biUnion.mpr ⟨pairVertices p,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩), hvp⟩
    · exact Finset.mem_biUnion.mpr ⟨{v}, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv, hm⟩, rfl⟩), by simp⟩

private theorem pair_singleton_disjoint {p : V × V} (hp : p ∈ M) {v : V}
    (hv : v ∈ S \ matchingVertices M) : Disjoint (pairVertices p) {v} := by
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  have hEq : w = v := Finset.mem_singleton.mp hw'
  exact (Finset.mem_sdiff.mp hv).2 (hEq ▸ Finset.mem_biUnion.mpr ⟨p, hp, hw⟩)

theorem classes_disjoint (h : IsComplementMatching G S M) :
    (matchingClasses S M : Set (Finset V)).PairwiseDisjoint id := by
  intro A hA B hB hne
  change A ∈ matchingClasses S M at hA
  change B ∈ matchingClasses S M at hB
  rcases Finset.mem_union.mp hA with ha | ha
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_union.mp hB with hb | hb
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact h.disjoint hp hq (fun he => hne (congrArg pairVertices he))
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
      exact pair_singleton_disjoint hp hw
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_union.mp hB with hb | hb
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact (pair_singleton_disjoint hq hv).symm
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.disjoint_singleton.mpr (fun he => hne (congrArg singleton he))

theorem class_properties (h : IsComplementMatching G S M) {C : Finset V}
    (hC : C ∈ matchingClasses S M) :
    C.Nonempty ∧ C.card ≤ 2 ∧ ∀ u ∈ C, ∀ v ∈ C, ¬G.Adj u v := by
  rcases Finset.mem_union.mp hC with hp | hs
  · obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hp
    have hp' := h.pair p hpM
    refine ⟨⟨p.1, by simp [pairVertices]⟩, by simp [pairVertices, hp'.2.2.1], ?_⟩
    intro u hu v hv
    rcases (show u = p.1 ∨ u = p.2 by simpa [pairVertices] using hu) with rfl | rfl <;>
      rcases (show v = p.1 ∨ v = p.2 by simpa [pairVertices] using hv) with rfl | rfl
    · exact G.irrefl
    · exact hp'.2.2.2
    · exact fun hv => hp'.2.2.2 hv.symm
    · exact G.irrefl
  · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨by simp, by simp, ?_⟩
    intro u hu v hv
    rw [Finset.mem_singleton] at hu hv
    subst u
    subst v
    exact G.irrefl

theorem card_classes (h : IsComplementMatching G S M) :
    (matchingClasses S M).card = S.card - M.card := by
  have hPairs : (M.image pairVertices).card = M.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    by_contra hne
    have hv : p.1 ∈ pairVertices p := by simp [pairVertices]
    exact Finset.disjoint_left.mp (h.disjoint hp hq hne) hv (he ▸ hv)
  have hSingles : ((S \ matchingVertices M).image (fun v => ({v} : Finset V))).card =
      (S \ matchingVertices M).card := by
    exact Finset.card_image_of_injective _ Finset.singleton_injective
  have hDisj : Disjoint (M.image pairVertices) ((S \ matchingVertices M).image singleton) := by
    apply Finset.disjoint_left.mpr
    intro C hC hC'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hC'
    have hv : w ∈ pairVertices p := he ▸ Finset.mem_singleton_self w
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_biUnion.mpr ⟨p, hp, hv⟩)
  rw [matchingClasses, Finset.card_union_of_disjoint hDisj, hPairs, hSingles]
  have hCount := h.card_unmatched
  omega

/-- If fewer than a third of the vertices are matched edges, some unmatched
vertex has a neighbor in every color class other than its own. -/
theorem exists_adjacent_to_other_classes (h : IsComplementMatching G S M)
    (hMax : ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card)
    (small : 3 * M.card < S.card) :
    ∃ u ∈ S \ matchingVertices M, ∀ C ∈ matchingClasses S M, C ≠ {u} →
      ∃ v ∈ C, G.Adj u v := by
  classical
  let U := S \ matchingVertices M
  let misses (p : V × V) := U.filter fun u => ¬G.Adj p.1 u ∧ ¬G.Adj p.2 u
  have hAtMost (p : V × V) (hp : p ∈ M) : (misses p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    obtain ⟨hu', huAdj⟩ := Finset.mem_filter.mp hu
    obtain ⟨hw', hwAdj⟩ := Finset.mem_filter.mp hw
    by_contra hne
    exact h.no_two_replacements hMax hp hu' hw' hne huAdj.1 hwAdj.2
  let bad := M.biUnion misses
  have hBad : bad.card ≤ M.card := calc
    _ ≤ ∑ p ∈ M, (misses p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ M, 1 := Finset.sum_le_sum hAtMost
    _ = _ := by simp
  have hUnmatched : U.card + 2 * M.card = S.card := h.card_unmatched
  have hFind : (U \ bad).Nonempty := Finset.sdiff_nonempty_of_card_lt_card (by omega)
  obtain ⟨u, hu⟩ := hFind
  obtain ⟨huU, huBad⟩ := Finset.mem_sdiff.mp hu
  refine ⟨u, huU, ?_⟩
  intro C hC hOther
  rcases Finset.mem_union.mp hC with hp | hv
  · obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hp
    by_cases hFirst : G.Adj p.1 u
    · exact ⟨p.1, by simp [pairVertices], hFirst.symm⟩
    · have hSecond : G.Adj p.2 u := by
        by_contra hSecond
        exact huBad (Finset.mem_biUnion.mpr
          ⟨p, hpM, Finset.mem_filter.mpr ⟨huU, hFirst, hSecond⟩⟩)
      exact ⟨p.2, by simp [pairVertices], hSecond.symm⟩
  · obtain ⟨v, hvU, rfl⟩ := Finset.mem_image.mp hv
    have hne : u ≠ v := fun he => hOther (he ▸ rfl)
    exact ⟨v, by simp, h.adj_of_unmatched hMax huU hvU hne⟩

/-- A small maximum matching of nonedges gives at most one more color class
than the maximum degree. -/
theorem card_classes_le_of_small_max [Fintype V] [DecidableRel G.Adj]
    (h : IsComplementMatching G S M)
    (hMax : ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card)
    (small : 3 * M.card < S.card) (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d) :
    (matchingClasses S M).card ≤ d + 1 := by
  obtain ⟨u, hu, hMeet⟩ := h.exists_adjacent_to_other_classes hMax small
  let classes := matchingClasses S M
  let others := classes.erase ({u} : Finset V)
  have huClass : {u} ∈ classes := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  have hPick (C : others) : ∃ v ∈ (C : Finset V), v ∈ G.neighborFinset u := by
    obtain ⟨hOther, hC⟩ := Finset.mem_erase.mp C.property
    obtain ⟨v, hvC, huv⟩ := hMeet C hC hOther
    exact ⟨v, hvC, G.mem_neighborFinset u v |>.mpr huv⟩
  choose rep hRep using hPick
  let f (C : others) : G.neighborFinset u := ⟨rep C, (hRep C).2⟩
  have hInj : Function.Injective f := by
    intro A B he
    by_contra hne
    have hAB : (A : Finset V) ≠ (B : Finset V) := fun hh => hne (Subtype.ext hh)
    have hA : (A : Finset V) ∈ classes := (Finset.mem_erase.mp A.property).2
    have hB : (B : Finset V) ∈ classes := (Finset.mem_erase.mp B.property).2
    have hd := h.classes_disjoint hA hB hAB
    have hRepEq : rep A = rep B := congrArg Subtype.val he
    exact Finset.disjoint_left.mp hd (hRep A).1 (hRepEq ▸ (hRep B).1)
  have hCount : others.card ≤ G.degree u := by
    have hCard := Fintype.card_le_of_injective f hInj
    rw [Fintype.card_coe, Fintype.card_coe, G.card_neighborFinset_eq_degree] at hCard
    exact hCard
  have hTotal := Finset.card_erase_add_one huClass
  change others.card + 1 = (matchingClasses S M).card at hTotal
  have hDegree := degreeBound u
  omega

end IsComplementMatching

/-- Cap the matching so that most classes are singletons. A maximum matching
below the cap already fits the palette by the augmentation argument. -/
theorem exists_capped_class_matching [Fintype V] [DecidableRel G.Adj]
    (S : Finset V) (d cap : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (size : S.card ≤ d + 1 + cap) (smallCap : 3 * cap < S.card) :
    ∃ M : Finset (V × V), IsComplementMatching G S M ∧
      M.card ≤ cap ∧ (matchingClasses S M).card ≤ d + 1 ∧
      (M.card = cap ∨ ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card) := by
  obtain ⟨M, hM, hMax⟩ := exists_max_complement_matching G S
  by_cases hSize : cap ≤ M.card
  · obtain ⟨M', hSub, hCard⟩ := Finset.exists_subset_card_eq hSize
    have hM' := hM.mono hSub
    refine ⟨M', hM', hCard.le, ?_, Or.inl hCard⟩
    rw [hM'.card_classes, hCard]
    omega
  · have hSmall : 3 * M.card < S.card := by omega
    exact ⟨M, hM, by omega, hM.card_classes_le_of_small_max hMax hSmall d degreeBound, Or.inr hMax⟩

open scoped Classical in
/-- Pairs with two selected endpoints can be eliminated while keeping the
size of a matching. Each selected vertex needs more available partners
outside the selected set than the matching can cover. -/
theorem exists_class_matching_avoiding_selected [Fintype V] [DecidableRel G.Adj] {S : Finset V}
    (selected : Set V) [DecidablePred (· ∈ selected)]
    (M₀ : Finset (V × V)) (h₀ : IsComplementMatching G S M₀)
    (plenty : ∀ v ∈ S, v ∈ selected →
      2 * M₀.card < (S.filter fun u => u ∉ selected ∧ ¬G.Adj v u).card) :
    ∃ M : Finset (V × V), IsComplementMatching G S M ∧ M.card = M₀.card ∧
      ∀ p ∈ M, ¬(p.1 ∈ selected ∧ p.2 ∈ selected) := by
  classical
  let bad (p : V × V) := p.1 ∈ selected ∧ p.2 ∈ selected
  let choices := (Finset.univ : Finset (Finset (V × V))).filter fun M =>
    IsComplementMatching G S M ∧ M.card = M₀.card
  have hInit : M₀ ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, rfl⟩
  obtain ⟨M, hM', hMin⟩ := Finset.exists_min_image choices
    (fun M => (M.filter bad).card) ⟨M₀, hInit⟩
  obtain ⟨hM, hCard⟩ := (Finset.mem_filter.mp hM').2
  refine ⟨M, hM, hCard, ?_⟩
  intro p hp hBad
  let partners := S.filter fun u => u ∉ selected ∧ ¬G.Adj p.1 u
  have hEnough : (matchingVertices M).card < partners.card := by
    rw [hM.card_vertices, hCard]
    exact plenty p.1 (hM.pair p hp).1 hBad.1
  obtain ⟨u, hu⟩ := Finset.sdiff_nonempty_of_card_lt_card hEnough
  obtain ⟨huPartners, huFree⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨huS, huLight, huNonedge⟩ := Finset.mem_filter.mp huPartners
  let q := (p.1, u)
  let M' := insert q (M.erase p)
  obtain ⟨hNew, hNewCard⟩ := hM.replace_with_unmatched hp (Finset.mem_sdiff.mpr ⟨huS, huFree⟩)
    huNonedge
  have hNewMem : M' ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNew, hNewCard.trans hCard⟩
  have hNewBad : M'.filter bad = (M.filter bad).erase p := by
    have hq : ¬bad q := fun h => huLight h.2
    ext r
    rw [show M' = insert q (M.erase p) from rfl, Finset.filter_insert, if_neg hq]
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact and_assoc
  have hOldBad : p ∈ M.filter bad := Finset.mem_filter.mpr ⟨hp, hBad⟩
  have hErase := Finset.card_erase_add_one hOldBad
  have hLe := hMin M' hNewMem
  rw [hNewBad] at hLe
  omega

/-- Dense clusters with the cutoff used for the cross-cut pair count can be
partitioned into independent classes using the palette, with at most
\(d/100000\) classes of size two. -/
theorem exists_denseCluster_class_matching [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (hD : 0 < d) (reg : G.IsRegularOfDegree d) {center : V} {S : Finset V}
    (hCenter : IsDenseCenter G d 2000000 center) (hCluster : DenseCluster G d center S) :
    ∃ M : Finset (V × V), IsComplementMatching G S M ∧ M.card ≤ d / 100000 ∧
      d - (d / 250000 + d / 100000) ≤ (matchingClasses S M).card ∧
      (matchingClasses S M).card ≤ d + 1 ∧
      (M.card = d / 100000 ∨
        ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card) := by
  let N := G.neighborFinset center
  have hN : N.card = d := reg.degree_eq center
  have hCut : 2000000 * cutSize G N ≤ d * d := by
    change 2000000 * cutSize G N ≤ d ^ 2 at hCenter
    simpa [pow_two] using hCenter
  have gained : (S \ N).card ≤ d / 100000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 100000)).mpr
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      _ = 100000 * (d * (S \ N).card) := by ring
      _ ≤ 100000 * (18 * cutSize G N) := Nat.mul_le_mul_left _ hCluster.gained
      _ ≤ 2000000 * cutSize G N := by omega
      _ ≤ _ := hCut
  have lost : (N \ S).card ≤ d / 250000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 250000)).mpr
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      _ = 250000 * (d * (N \ S).card) := by ring
      _ ≤ 250000 * (8 * cutSize G N) := Nat.mul_le_mul_left _ hCluster.lost
      _ = 2000000 * cutSize G N := by ring
      _ ≤ _ := hCut
  have hUpper : S.card ≤ d + d / 100000 := by
    have hSplit := Finset.card_sdiff_add_card_inter S N
    have hInter : (S ∩ N).card ≤ N.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hLower : d ≤ S.card + d / 250000 := by
    have hSplit := Finset.card_sdiff_add_card_inter N S
    have hInter : (N ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨M, hM, hCap, hColors, hMax⟩ := exists_capped_class_matching G S d (d / 100000)
    (fun v => (reg.degree_eq v).le) (by omega) (by omega)
  have hClass := hM.card_classes
  exact ⟨M, hM, hCap, by omega, hColors, hMax⟩

/-- A dense cluster admits a matching in which each pair has an endpoint
with fewer than \(d/250\) neighbors outside the cluster. -/
theorem exists_denseCluster_class_matching_with_small_external_degree
    [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (hD : 0 < d) (reg : G.IsRegularOfDegree d) {center : V} {S : Finset V}
    (hCenter : IsDenseCenter G d 2000000 center) (hCluster : DenseCluster G d center S) :
    ∃ M : Finset (V × V), IsComplementMatching G S M ∧ M.card ≤ d / 100000 ∧
      d - (d / 250000 + d / 100000) ≤ (matchingClasses S M).card ∧
      (matchingClasses S M).card ≤ d + 1 ∧
      (M.card = d / 100000 ∨
        ∀ M' : Finset (V × V), IsComplementMatching G S M' → M'.card ≤ M.card) ∧
      ∀ p ∈ M, 250 * outsideDegree G S p.1 < d ∨ 250 * outsideDegree G S p.2 < d := by
  classical
  obtain ⟨M₀, h₀, hCap, hLower, hColors, hMax⟩ :=
    exists_denseCluster_class_matching G d hD reg hCenter hCluster
  let selected : Set V := {v | d ≤ 250 * outsideDegree G S v}
  let heavy := S.filter fun v => v ∈ selected
  have hHeavyCut : d * heavy.card ≤ 250 * cutSize G S := calc
    _ = ∑ _ ∈ heavy, d := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ heavy, 250 * outsideDegree G S v :=
      Finset.sum_le_sum fun _ hv => (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ S, 250 * outsideDegree G S v :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by rw [cutSize, Finset.mul_sum]
  have hSmallHeavy : heavy.card ≤ d / 800 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 800)).mpr
    apply Nat.le_of_mul_le_mul_left _ hD
    have hCut := hCluster.cut_le
    have hSource : 2000000 * cutSize G (G.neighborFinset center) ≤ d * d := by
      simpa [IsDenseCenter, pow_two] using hCenter
    calc
      _ = 800 * (d * heavy.card) := by ring
      _ ≤ 800 * (250 * cutSize G S) := Nat.mul_le_mul_left _ hHeavyCut
      _ ≤ _ := by omega
  have hPlenty (v : V) (_hv : v ∈ S) (hHeavy : v ∈ selected) :
      2 * M₀.card < (S.filter fun u => u ∉ selected ∧ ¬G.Adj v u).card := by
    let partners := S.filter fun u => u ∉ selected ∧ ¬G.Adj v u
    let inside := G.neighborFinset v ∩ S
    have hCover : S ⊆ (inside ∪ heavy) ∪ partners := by
      intro w hw
      by_cases hAdj : G.Adj v w
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hAdj, hw⟩))
      by_cases hSel : w ∈ selected
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hw, hSel⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hSel, hAdj⟩)
    have hCount := (Finset.card_le_card hCover).trans <|
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hSplit := insideDegree_add_outsideDegree G S v
    rw [reg.degree_eq] at hSplit
    change inside.card + outsideDegree G S v = d at hSplit
    change d ≤ 250 * outsideDegree G S v at hHeavy
    change 2 * M₀.card < partners.card
    rw [h₀.card_classes] at hLower
    omega
  obtain ⟨M, hM, hCard, hAvoid⟩ := exists_class_matching_avoiding_selected G selected M₀ h₀ hPlenty
  have hSame : (matchingClasses S M).card = (matchingClasses S M₀).card := by
    rw [hM.card_classes, h₀.card_classes, hCard]
  refine ⟨M, hM, hCard.trans_le hCap, hSame.trans_ge hLower, hSame.trans_le hColors, ?_, ?_⟩
  · rw [hCard]
    exact hMax
  · intro p hp
    by_contra! h
    exact hAvoid p hp h

/-- The matching with a low-external-degree endpoint in each pair gives
each class at most a third of the degree in distinct external neighbors. -/
theorem IsComplementMatching.class_externalNeighbors_le_third
    [Fintype V] [DecidableRel G.Adj] (d : ℕ) (reg : G.IsRegularOfDegree d)
    {center : V} (hCluster : DenseCluster G d center S) (hM : IsComplementMatching G S M)
    (light : ∀ p ∈ M, 250 * outsideDegree G S p.1 < d ∨ 250 * outsideDegree G S p.2 < d)
    {C : Finset V} (hC : C ∈ matchingClasses S M) :
    3 * ((C.biUnion (fun u => G.neighborFinset u)) \ S).card ≤ d := by
  have hOutside (w : V) (hw : w ∈ S) : 4 * outsideDegree G S w ≤ d := by
    have hInside := hCluster.inside w hw
    have hTotal := insideDegree_add_outsideDegree G S w
    rw [reg.degree_eq] at hTotal
    omega
  rcases Finset.mem_union.mp hC with hPair | hSingle
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hPair
    have hCover : ((pairVertices p).biUnion (fun u => G.neighborFinset u)) \ S ⊆
        (G.neighborFinset p.1 \ S) ∪ (G.neighborFinset p.2 \ S) := by
      intro w hw
      obtain ⟨hw, hwOutside⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨u, hu, hw⟩ := Finset.mem_biUnion.mp hw
      rcases (show u = p.1 ∨ u = p.2 by simpa [pairVertices] using hu) with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwOutside⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwOutside⟩)
    have hCard : (((pairVertices p).biUnion (fun u => G.neighborFinset u)) \ S).card ≤
        outsideDegree G S p.1 + outsideDegree G S p.2 :=
      (Finset.card_le_card hCover).trans (Finset.card_union_le _ _)
    have hFirst := hOutside p.1 (hM.pair p hp).1
    have hSecond := hOutside p.2 (hM.pair p hp).2.1
    rcases light p hp with hLight | hLight <;> omega
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hSingle
    have hUnion : ({w} : Finset V).biUnion (fun u => G.neighborFinset u) = G.neighborFinset w := by
      ext u
      simp
    rw [hUnion]
    have hSingle := hOutside w (Finset.mem_sdiff.mp hw).1
    change 3 * outsideDegree G S w ≤ d
    omega

end MolloyReed
