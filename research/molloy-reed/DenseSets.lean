import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-! Dense sets around dense neighborhoods, as used in §2.1 of
Molloy and Reed, *A Bound on the Total Chromatic Number*. -/

namespace MolloyReed

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbors of a vertex inside a set. -/
def insideDegree (S : Finset V) (v : V) : ℕ := ((G.neighborFinset v) ∩ S).card

/-- The number of neighbors of a vertex outside a set. -/
def outsideDegree (S : Finset V) (v : V) : ℕ := ((G.neighborFinset v) \ S).card

/-- The number of edges from a set to its complement, counted once. -/
def cutSize (S : Finset V) : ℕ := ∑ v ∈ S, outsideDegree G S v

theorem insideDegree_add_outsideDegree (S : Finset V) (v : V) :
    insideDegree G S v + outsideDegree G S v = G.degree v := by
  exact Finset.card_inter_add_card_sdiff _ _

theorem outsideDegree_insert_add (S : Finset V) (x v : V) (hx : x ∉ S) :
    outsideDegree G (insert x S) v + (if G.Adj v x then 1 else 0) = outsideDegree G S v := by
  have hErase : G.neighborFinset v \ insert x S = (G.neighborFinset v \ S).erase x := by
    ext y
    simp [and_assoc, and_comm]
  unfold outsideDegree
  rw [hErase]
  by_cases h : G.Adj v x
  · have hMem : x ∈ G.neighborFinset v \ S := by simp [h, hx]
    rw [if_pos h, Finset.card_erase_add_one hMem]
  · have hNot : x ∉ G.neighborFinset v \ S := by simp [h]
    rw [if_neg h, Nat.add_zero, Finset.erase_eq_of_notMem hNot]

theorem cutSize_insert_add (S : Finset V) (x : V) (hx : x ∉ S) :
    cutSize G (insert x S) + insideDegree G S x =
      cutSize G S + outsideDegree G S x := by
  have hDeg : insideDegree G S x = ∑ v ∈ S, if G.Adj v x then 1 else 0 := by
    rw [Finset.sum_boole]
    unfold insideDegree
    congr 1
    ext v
    simp [G.adj_comm v x, and_comm]
  have hxDeg : outsideDegree G (insert x S) x = outsideDegree G S x := by
    simpa using outsideDegree_insert_add G S x x hx
  rw [cutSize, Finset.sum_insert hx, hDeg, hxDeg, add_assoc, ← Finset.sum_add_distrib, cutSize]
  simp_rw [outsideDegree_insert_add G S x _ hx]
  exact Nat.add_comm _ _

/-- Losing a set of vertices changes any outside degree by at most the size
of the deleted set. -/
theorem outsideDegree_sdiff_le (S U : Finset V) (v : V) :
    outsideDegree G (S \ U) v ≤ outsideDegree G S v + U.card := by
  have hSub : G.neighborFinset v \ (S \ U) ⊆ (G.neighborFinset v \ S) ∪ U := by
    intro w hw
    obtain ⟨hn, hw⟩ := Finset.mem_sdiff.mp hw
    by_cases hs : w ∈ S
    · exact Finset.mem_union_right _ (by simpa [hs] using hw)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn, hs⟩)
  exact (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)

theorem cutSize_sdiff_le (S U : Finset V) :
    cutSize G (S \ U) ≤ cutSize G S + S.card * U.card := calc
  _ ≤ ∑ v ∈ S \ U, (outsideDegree G S v + U.card) :=
    Finset.sum_le_sum fun v _ => outsideDegree_sdiff_le G S U v
  _ ≤ ∑ v ∈ S, (outsideDegree G S v + U.card) :=
    Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
  _ = _ := by simp [cutSize, Finset.sum_add_distrib]

/-- A set of minimum internal degree at least three quarters can be enlarged
until all remaining outside vertices have at most that many neighbors inside.
Each insertion pays for itself by decreasing the cut by at least half a degree. -/
theorem exists_closed_dense_superset (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (core : Finset V) (hCore : ∀ v ∈ core, 3 * d ≤ 4 * insideDegree G core v) :
    ∃ S : Finset V, core ⊆ S ∧
      (∀ v ∈ S, 3 * d ≤ 4 * insideDegree G S v) ∧
      (∀ v ∉ S, 4 * insideDegree G S v ≤ 3 * d) ∧
      2 * cutSize G S + d * (S \ core).card ≤ 2 * cutSize G core := by
  classical
  let candidates := (Finset.univ : Finset (Finset V)).filter fun S =>
    core ⊆ S ∧ (∀ v ∈ S, 3 * d ≤ 4 * insideDegree G S v) ∧
      2 * cutSize G S + d * (S \ core).card ≤ 2 * cutSize G core
  have hMem : core ∈ candidates := by simpa [candidates] using hCore
  obtain ⟨S, hS, hMax⟩ := Finset.exists_max_image candidates Finset.card ⟨core, hMem⟩
  rcases (Finset.mem_filter.mp hS).2 with ⟨hSub, hInside, hCut⟩
  refine ⟨S, hSub, hInside, ?_, hCut⟩
  intro v hv
  by_contra! hHigh
  have hMono (w : V) : insideDegree G S w ≤ insideDegree G (insert v S) w :=
    Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert _ _))
  have hin : ∀ w ∈ insert v S, 3 * d ≤ 4 * insideDegree G (insert v S) w := by
    intro w hw
    apply le_trans _ (Nat.mul_le_mul_left 4 (hMono w))
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hHigh.le
    · exact hInside w hw
  have hDiff : (insert v S \ core).card = (S \ core).card + 1 := by
    have hNot : v ∉ core := fun h => hv (hSub h)
    rw [Finset.insert_sdiff_of_notMem _ hNot, Finset.card_insert_of_notMem]
    exact fun h => hv (Finset.mem_sdiff.mp h).1
  have hBalance := cutSize_insert_add G S v hv
  have hSplit := insideDegree_add_outsideDegree G S v
  have hDecrease : 2 * cutSize G (insert v S) + d ≤ 2 * cutSize G S := by
    have hvDegree := degreeBound v
    omega
  have hInsertCut : 2 * cutSize G (insert v S) + d * (insert v S \ core).card ≤
      2 * cutSize G core := by
    rw [hDiff, Nat.mul_add, Nat.mul_one]
    omega
  have hInsert : insert v S ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hSub.trans (Finset.subset_insert _ _), hin, hInsertCut⟩
  have hMaxCard := hMax _ hInsert
  rw [Finset.card_insert_of_notMem hv] at hMaxCard
  omega

/-- A vertex whose neighborhood has a sufficiently small cut belongs to
a closed dense set. The bounds charge all removed and added vertices to
the cut of the original neighborhood. -/
theorem exists_dense_set_near_neighborhood (d : ℕ) (hD : 0 < d) (reg : G.IsRegularOfDegree d)
    (x : V) (hDense : 64 * cutSize G (G.neighborFinset x) ≤ d ^ 2) :
    ∃ S : Finset V, x ∈ S ∧
      (∀ v ∈ S, 3 * d ≤ 4 * insideDegree G S v) ∧
      (∀ v ∉ S, 4 * insideDegree G S v ≤ 3 * d) ∧
      d * (G.neighborFinset x \ S).card ≤ 8 * cutSize G (G.neighborFinset x) ∧
      d * (S \ G.neighborFinset x).card ≤ 18 * cutSize G (G.neighborFinset x) ∧
      cutSize G S ≤ 9 * cutSize G (G.neighborFinset x) := by
  let neighbors := G.neighborFinset x
  let bad := neighbors.filter fun v => d < 8 * outsideDegree G neighbors v
  let core := neighbors \ bad
  have hn : neighbors.card = d := reg.degree_eq x
  have hBadSub : bad ⊆ neighbors := Finset.filter_subset _ _
  have hBad : d * bad.card ≤ 8 * cutSize G neighbors := calc
    _ = ∑ _ ∈ bad, d := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ bad, 8 * outsideDegree G neighbors v :=
      Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2.le
    _ ≤ ∑ v ∈ neighbors, 8 * outsideDegree G neighbors v :=
      Finset.sum_le_sum_of_subset hBadSub
    _ = _ := by rw [cutSize, Finset.mul_sum]
  have hFewBad : 8 * bad.card ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      d * (8 * bad.card) = 8 * (d * bad.card) := by ring
      _ ≤ 8 * (8 * cutSize G neighbors) := Nat.mul_le_mul_left _ hBad
      _ = 64 * cutSize G neighbors := by ring
      _ ≤ d * d := by simpa [pow_two] using hDense
  have hCore : ∀ v ∈ core, 3 * d ≤ 4 * insideDegree G core v := by
    intro v hv
    obtain ⟨hvN, hvBad⟩ := Finset.mem_sdiff.mp hv
    have hOutside : 8 * outsideDegree G neighbors v ≤ d :=
      le_of_not_gt (fun h => hvBad (Finset.mem_filter.mpr ⟨hvN, h⟩))
    have hLoss := outsideDegree_sdiff_le G neighbors bad v
    have hDegree := insideDegree_add_outsideDegree G core v
    rw [reg.degree_eq] at hDegree
    change outsideDegree G core v ≤ _ at hLoss
    omega
  obtain ⟨S, hSub, hInside, hOutside, hGrowth⟩ :=
    exists_closed_dense_superset G d (fun v => (reg.degree_eq v).le) core hCore
  have hMissing : neighbors \ S ⊆ bad := by
    intro v hv
    obtain ⟨hvN, hvS⟩ := Finset.mem_sdiff.mp hv
    by_contra h
    exact hvS (hSub (Finset.mem_sdiff.mpr ⟨hvN, h⟩))
  have hAdded : S \ neighbors ⊆ S \ core := by
    intro v hv
    obtain ⟨hvS, hvN⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨hvS, fun hc => hvN ((Finset.mem_sdiff.mp hc).1)⟩
  have hCoreCut : cutSize G core ≤ 9 * cutSize G neighbors := by
    have h := cutSize_sdiff_le G neighbors bad
    rw [hn] at h
    change cutSize G core ≤ _ at h
    omega
  have hxInside : insideDegree G core x = d - bad.card := by
    unfold insideDegree
    change (neighbors ∩ (neighbors \ bad)).card = _
    rw [Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.card_sdiff_of_subset hBadSub, hn]
  have hxS : x ∈ S := by
    by_contra hx
    have hMono : insideDegree G core x ≤ insideDegree G S x :=
      Finset.card_le_card (Finset.inter_subset_inter_left hSub)
    have hClosed := hOutside x hx
    omega
  refine ⟨S, hxS, hInside, hOutside, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left d (Finset.card_le_card hMissing)).trans hBad
  · have h := Nat.mul_le_mul_left d (Finset.card_le_card hAdded)
    change d * (S \ neighbors).card ≤ 18 * cutSize G neighbors
    omega
  · change cutSize G S ≤ 9 * cutSize G neighbors
    omega

private theorem outsideDegree_eq_sum (S : Finset V) (v : V) :
    outsideDegree G S v = ∑ w ∈ Sᶜ, if G.Adj v w then 1 else 0 := by
  rw [Finset.sum_boole]
  unfold outsideDegree
  congr 1
  ext w
  simp [and_comm]

/-- The edges of the cut, counted from their endpoints outside the set. -/
theorem cutSize_eq_sum_outside (S : Finset V) :
    cutSize G S = ∑ v ∈ Sᶜ, insideDegree G S v := by
  simp only [cutSize, outsideDegree_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_boole, insideDegree]
  apply congrArg Finset.card
  ext w
  simp [G.adj_comm w v, and_comm]

theorem insideDegree_le_add_sdiff (S T : Finset V) (v : V) :
    insideDegree G S v ≤ insideDegree G T v + (S \ T).card := by
  apply (Finset.card_le_card (t := (G.neighborFinset v ∩ T) ∪ (S \ T)) ?_).trans
    (Finset.card_union_le _ _)
  intro w hw
  obtain ⟨hn, hs⟩ := Finset.mem_inter.mp hw
  by_cases ht : w ∈ T
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hn, ht⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hs, ht⟩)

/-- The neighborhood cut bound used to select a disjoint family of dense sets. -/
def IsDenseCenter (d scale : ℕ) (x : V) : Prop :=
  scale * cutSize G (G.neighborFinset x) ≤ d ^ 2

/-- A dense set with its distinguished center and quantitative bounds. -/
structure DenseCluster (d : ℕ) (x : V) (S : Finset V) : Prop where
  center_mem : x ∈ S
  inside : ∀ v ∈ S, 3 * d ≤ 4 * insideDegree G S v
  outside : ∀ v ∉ S, 4 * insideDegree G S v ≤ 3 * d
  lost : d * (G.neighborFinset x \ S).card ≤ 8 * cutSize G (G.neighborFinset x)
  gained : d * (S \ G.neighborFinset x).card ≤ 18 * cutSize G (G.neighborFinset x)
  cut_le : cutSize G S ≤ 9 * cutSize G (G.neighborFinset x)

theorem exists_denseCluster (d scale : ℕ) (hD : 0 < d) (hScale : 1024 ≤ scale) (reg : G.IsRegularOfDegree d)
    (x : V) (hd : IsDenseCenter G d scale x) : ∃ S, DenseCluster G d x S := by
  have hSmall : 64 * cutSize G (G.neighborFinset x) ≤ d ^ 2 := by
    exact (Nat.mul_le_mul_right _ (show 64 ≤ scale by omega)).trans hd
  obtain ⟨S, hx, hIn, hOut, hLost, hGained, hCut⟩ :=
    exists_dense_set_near_neighborhood G d hD reg x hSmall
  exact ⟨S, hx, hIn, hOut, hLost, hGained, hCut⟩

private theorem card_inter_of_dense_sets (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    {S T : Finset V} (hS : ∀ v ∈ S, 3 * d ≤ 4 * insideDegree G S v)
    (hT : ∀ v ∈ T, 3 * d ≤ 4 * insideDegree G T v) (hOverlap : (S ∩ T).Nonempty) :
    d ≤ 2 * (S ∩ T).card := by
  obtain ⟨v, hv⟩ := hOverlap
  obtain ⟨hvS, hvT⟩ := Finset.mem_inter.mp hv
  let A := G.neighborFinset v ∩ S
  let B := G.neighborFinset v ∩ T
  have hUnion : (A ∪ B).card ≤ d := by
    have hDeg : (G.neighborFinset v).card ≤ d := degreeBound v
    exact (Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)).trans hDeg
  have hInter : (A ∩ B).card ≤ (S ∩ T).card :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_right Finset.inter_subset_right)
  have hCount := Finset.card_union_add_card_inter A B
  have hA : 3 * d ≤ 4 * A.card := hS v hvS
  have hB : 3 * d ≤ 4 * B.card := hT v hvT
  omega

/-- If two dense clusters intersect, the center of the second lies in the
first. The overlap is already large, and the small cut forces the difference
of the sets to be small. -/
theorem denseCluster_center_mem_of_overlap (d scale : ℕ) (hD : 0 < d) (hScale : 1024 ≤ scale) (reg : G.IsRegularOfDegree d)
    {x y : V} {S T : Finset V} (hx : IsDenseCenter G d scale x) (hy : IsDenseCenter G d scale y)
    (hS : DenseCluster G d x S) (hT : DenseCluster G d y T) (hOverlap : (S ∩ T).Nonempty) :
    y ∈ S := by
  have hxCount : 1024 * cutSize G (G.neighborFinset x) ≤ d * d :=
    (Nat.mul_le_mul_right _ hScale).trans (pow_two d ▸ hx)
  have hyCount : 1024 * cutSize G (G.neighborFinset y) ≤ d * d :=
    (Nat.mul_le_mul_right _ hScale).trans (pow_two d ▸ hy)
  have hCut : 64 * cutSize G S ≤ d * d := by
    have h := hS.cut_le
    omega
  let neighbors := G.neighborFinset y
  have hn : neighbors.card = d := reg.degree_eq y
  have hyLost : 16 * (neighbors \ T).card ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      d * (16 * (neighbors \ T).card) = 16 * (d * (neighbors \ T).card) := by ring
      _ ≤ 16 * (8 * cutSize G neighbors) := Nat.mul_le_mul_left _ hT.lost
      _ ≤ d * d := by
        change 16 * (8 * cutSize G (G.neighborFinset y)) ≤ d * d
        omega
  have hyGained : 8 * (T \ neighbors).card ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      d * (8 * (T \ neighbors).card) = 8 * (d * (T \ neighbors).card) := by ring
      _ ≤ 8 * (18 * cutSize G neighbors) := Nat.mul_le_mul_left _ hT.gained
      _ ≤ d * d := by
        change 8 * (18 * cutSize G (G.neighborFinset y)) ≤ d * d
        omega
  have hTSize : 8 * T.card ≤ 9 * d := by
    have hSub : T ⊆ neighbors ∪ (T \ neighbors) := by
      intro v hv
      by_cases h : v ∈ neighbors
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
    have h := (Finset.card_le_card hSub).trans (Finset.card_union_le neighbors (T \ neighbors))
    omega
  have hCommon := card_inter_of_dense_sets G d (fun v => (reg.degree_eq v).le)
    hS.inside hT.inside hOverlap
  let diff := T \ S
  have hDiff : 8 * diff.card ≤ 5 * d := by
    have h := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm T S] at h
    change diff.card + (S ∩ T).card = T.card at h
    omega
  have hDegree (v : V) (hv : v ∈ diff) : d ≤ 8 * insideDegree G S v := by
    have h := hT.inside v (Finset.mem_sdiff.mp hv).1
    have hLoss : insideDegree G T v ≤ insideDegree G S v + diff.card :=
      insideDegree_le_add_sdiff G T S v
    omega
  have hDiffCut : d * diff.card ≤ 8 * cutSize G S := calc
    _ = ∑ _ ∈ diff, d := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ diff, 8 * insideDegree G S v := Finset.sum_le_sum hDegree
    _ ≤ ∑ v ∈ Sᶜ, 8 * insideDegree G S v :=
      Finset.sum_le_sum_of_subset (fun v hv => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2)
    _ = _ := by rw [cutSize_eq_sum_outside, Finset.mul_sum]
  have hSmallDiff : 8 * diff.card ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      d * (8 * diff.card) = 8 * (d * diff.card) := by ring
      _ ≤ 8 * (8 * cutSize G S) := Nat.mul_le_mul_left _ hDiffCut
      _ ≤ _ := by omega
  by_contra hyS
  have hLoss : insideDegree G neighbors y ≤ insideDegree G T y + (neighbors \ T).card :=
    insideDegree_le_add_sdiff G neighbors T y
  have hLoss' : insideDegree G T y ≤ insideDegree G S y + diff.card :=
    insideDegree_le_add_sdiff G T S y
  have hFull : insideDegree G neighbors y = d := by
    simpa [insideDegree, neighbors] using reg.degree_eq y
  have hOutside := hS.outside y hyS
  omega

/-- A pairwise disjoint family of dense clusters covers all dense centers.
Its complement contains only vertices whose original neighborhoods are sparse. -/
theorem exists_dense_partition (d scale : ℕ) (hD : 0 < d) (hScale : 1024 ≤ scale) (reg : G.IsRegularOfDegree d) :
    ∃ (centers : Finset V) (cluster : V → Finset V),
      (∀ x ∈ centers, IsDenseCenter G d scale x ∧ DenseCluster G d x (cluster x)) ∧
      (∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → Disjoint (cluster x) (cluster y)) ∧
      (∀ x, IsDenseCenter G d scale x → ∃ y ∈ centers, x ∈ cluster y) := by
  classical
  have hExists (x : V) : ∃ S, IsDenseCenter G d scale x → DenseCluster G d x S := by
    by_cases hx : IsDenseCenter G d scale x
    · obtain ⟨S, hS⟩ := exists_denseCluster G d scale hD hScale reg x hx
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose cluster hCluster using hExists
  let families := (Finset.univ : Finset (Finset V)).filter fun centers =>
    (∀ x ∈ centers, IsDenseCenter G d scale x) ∧
      (∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → Disjoint (cluster x) (cluster y))
  have hEmpty : ∅ ∈ families := by simp [families]
  obtain ⟨centers, hCenters, hMax⟩ := Finset.exists_max_image families Finset.card ⟨∅, hEmpty⟩
  obtain ⟨hDense, hDisj⟩ := (Finset.mem_filter.mp hCenters).2
  refine ⟨centers, cluster, fun x hx => ⟨hDense x hx, hCluster x (hDense x hx)⟩, hDisj, ?_⟩
  intro x hx
  by_contra! hMissing
  have hx' : x ∉ centers := fun h => hMissing x h (hCluster x hx).center_mem
  have hNewDisj (y : V) (hy : y ∈ centers) : Disjoint (cluster x) (cluster y) := by
    by_contra h
    have hOverlap : (cluster y ∩ cluster x).Nonempty :=
      Finset.not_disjoint_iff_nonempty_inter.mp (fun h' => h h'.symm)
    exact hMissing y hy (denseCluster_center_mem_of_overlap G d scale hD hScale reg
      (hDense y hy) hx (hCluster y (hDense y hy)) (hCluster x hx) hOverlap)
  have hAdd : insert x centers ∈ families := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hDense y hy
    · intro y hy z hz hne
      rcases Finset.mem_insert.mp hy with hyx | hy'
      · subst y
        rcases Finset.mem_insert.mp hz with hzx | hz'
        · exact (hne hzx.symm).elim
        · exact hNewDisj z hz'
      · rcases Finset.mem_insert.mp hz with hzx | hz'
        · subst z
          exact (hNewDisj y hy').symm
        · exact hDisj y hy' z hz' hne
  have h := hMax _ hAdd
  rw [Finset.card_insert_of_notMem hx'] at h
  omega

/-- Product form of the cut count, with the endpoint inside the set first. -/
theorem cutSize_eq_card_crossing_pairs (S : Finset V) :
    cutSize G S = ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card := by
  unfold cutSize
  simp_rw [outsideDegree_eq_sum]
  calc
    _ = ∑ p ∈ S ×ˢ Sᶜ, if G.Adj p.1 p.2 then 1 else 0 := by
      rw [Finset.sum_product]
    _ = _ := Finset.sum_boole _ _

theorem insideDegree_eq_sum (S : Finset V) (v : V) :
    insideDegree G S v = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
  rw [Finset.sum_boole, insideDegree]
  apply congrArg Finset.card
  ext w
  simp [and_comm]

/-- For a regular graph, the cut of a set counts the missing ordered pairs
relative to a complete square when the set has size equal to the degree. -/
theorem cutSize_add_card_internal_pairs (d : ℕ) (reg : G.IsRegularOfDegree d) (S : Finset V) :
    cutSize G S + ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card = S.card * d := by
  have hCount : (∑ v ∈ S, insideDegree G S v) =
      ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card := calc
    _ = ∑ p ∈ S ×ˢ S, if G.Adj p.1 p.2 then 1 else 0 := by
      rw [Finset.sum_product]
      simp_rw [insideDegree_eq_sum]
    _ = _ := Finset.sum_boole _ _
  rw [cutSize, ← hCount, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ ∈ S, d := Finset.sum_congr rfl fun v _ => by
      rw [Nat.add_comm, insideDegree_add_outsideDegree, reg.degree_eq]
    _ = _ := by simp

/-- A vertex outside the dense clusters has many ordered pairs of distinct
nonadjacent neighbors. This is the missing-pair bound before accounting for
the dense-set color classes. -/
theorem card_nonadjacent_pairs_of_not_dense (d scale : ℕ) (reg : G.IsRegularOfDegree d)
    (large : 2 * scale ≤ d) (x : V) (hx : ¬ IsDenseCenter G d scale x) :
    d ^ 2 < 2 * scale *
      ((G.neighborFinset x ×ˢ G.neighborFinset x).filter
        fun p => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2).card := by
  classical
  let N := G.neighborFinset x
  let pairs := N ×ˢ N
  let nonedges := pairs.filter fun p => ¬G.Adj p.1 p.2
  let distinct := nonedges.filter fun p => p.1 ≠ p.2
  let diagonal := nonedges.filter fun p => p.1 = p.2
  have hn : N.card = d := reg.degree_eq x
  have hComplement := Finset.card_filter_add_card_filter_not
    (s := pairs) (fun p => G.Adj p.1 p.2)
  have hCut := cutSize_add_card_internal_pairs G d reg N
  rw [hn] at hCut
  have hAll : pairs.card = d * d := by
    simp [pairs, hn]
  have hNonedges : nonedges.card = cutSize G N := by
    change _ + nonedges.card = pairs.card at hComplement
    change cutSize G N + (pairs.filter fun p => G.Adj p.1 p.2).card = d * d at hCut
    omega
  have hDiag : diagonal.card = N.card := by
    let embed : V ↪ V × V := ⟨fun v => (v, v), fun _ _ h => congrArg Prod.fst h⟩
    have hMap : diagonal = N.map embed := by
      ext p
      rcases p with ⟨v, w⟩
      by_cases h : v = w
      · subst w
        have hMem : (v, v) ∈ diagonal ↔ v ∈ N := by simp [diagonal, nonedges, pairs]
        rw [hMem]
        constructor
        · exact fun hv => Finset.mem_map.mpr ⟨v, hv, rfl⟩
        · intro hv
          obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp hv
          have he : a = v := congrArg Prod.fst heq
          exact he ▸ ha
      · refine iff_of_false (by simp [diagonal, h]) ?_
        intro hp
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hp
        have hv : a = v := congrArg Prod.fst ha
        have hw : a = w := congrArg Prod.snd ha
        exact h (hv.symm.trans hw)
    rw [hMap, Finset.card_map]
  have hSplit : diagonal.card + distinct.card = cutSize G N := by
    rw [← hNonedges]
    exact Finset.card_filter_add_card_filter_not (s := nonedges) (fun (p : V × V) => p.1 = p.2)
  rw [hDiag, hn] at hSplit
  have hDense : d ^ 2 < scale * cutSize G N := Nat.lt_of_not_ge hx
  have hDouble : d ^ 2 + d ^ 2 < 2 * scale * cutSize G N := by
    rw [pow_two, Nat.mul_assoc, two_mul]
    rw [pow_two] at hDense
    exact Nat.add_lt_add hDense hDense
  rw [← hSplit, Nat.mul_add] at hDouble
  have hScale : 2 * scale * d ≤ d ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ large
  have hGoal : d ^ 2 < 2 * scale * distinct.card := by omega
  have hSame : distinct = pairs.filter (fun p => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2) := by
    ext p
    simp [distinct, nonedges, and_left_comm, and_comm]
  rwa [hSame] at hGoal

end MolloyReed
