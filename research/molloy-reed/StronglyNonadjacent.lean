import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import DenseSets

/-! The counting bounds for strongly nonadjacent pairs across a dense-set cut
in Molloy and Reed, *A Bound on the Total Chromatic Number*, Lemma 2.9. -/

namespace MolloyReed

open Finset

variable {V : Type*} [DecidableEq V]

/-- A pair is strongly nonadjacent across a cut if there is no edge between its
two color classes. The classes lie on opposite sides of the cut. -/
def StronglyNonadjacent (G : SimpleGraph V) (colorClass : V → Finset V) (x y : V) : Prop :=
  ∀ u ∈ colorClass x, ∀ w ∈ colorClass y, ¬ G.Adj u w

open scoped Classical in
/-- Each edge crossing the cut can rule out at most `k²` ordered pairs of
vertices, where there are at most `k` vertices per color class. -/
theorem stronglyNonadjacent_cross_card (G : SimpleGraph V) (colorClass : V → Finset V)
    (inside outside X Y : Finset V) (k : ℕ)
    (hX : ∀ x ∈ X, colorClass x ⊆ inside) (hY : ∀ y ∈ Y, colorClass y ⊆ outside)
    (hSymm : ∀ {u x}, u ∈ colorClass x → x ∈ colorClass u)
    (hSize : ∀ x, (colorClass x).card ≤ k) :
    X.card * Y.card ≤
      ((X ×ˢ Y).filter fun p => StronglyNonadjacent G colorClass p.1 p.2).card +
        k ^ 2 * ((inside ×ˢ outside).filter fun p => G.Adj p.1 p.2).card := by
  classical
  let cut := (inside ×ˢ outside).filter fun p => G.Adj p.1 p.2
  let good (p : V × V) := StronglyNonadjacent G colorClass p.1 p.2
  let pairsFor (e : V × V) := colorClass e.1 ×ˢ colorClass e.2
  have hCover : (X ×ˢ Y).filter (fun p => ¬ good p) ⊆ cut.biUnion pairsFor := by
    intro p hp
    obtain ⟨hp, hBad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    have hEdge : ∃ u ∈ colorClass p.1, ∃ w ∈ colorClass p.2, G.Adj u w := by
      simpa [good, StronglyNonadjacent] using hBad
    obtain ⟨u, hu, w, hw, huw⟩ := hEdge
    apply Finset.mem_biUnion.mpr
    refine ⟨(u, w), Finset.mem_filter.mpr ⟨?_, huw⟩, ?_⟩
    · exact Finset.mem_product.mpr ⟨hX _ hx hu, hY _ hy hw⟩
    · exact Finset.mem_product.mpr ⟨hSymm hu, hSymm hw⟩
  have hBadCount : ((X ×ˢ Y).filter fun p => ¬ good p).card ≤ k ^ 2 * cut.card := calc
    _ ≤ (cut.biUnion pairsFor).card := Finset.card_le_card hCover
    _ ≤ ∑ e ∈ cut, (pairsFor e).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ cut, k ^ 2 := Finset.sum_le_sum fun e _ => by
      simpa [pairsFor, pow_two] using Nat.mul_le_mul (hSize e.1) (hSize e.2)
    _ = _ := by simp [Nat.mul_comm]
  calc
    X.card * Y.card = ((X ×ˢ Y).filter good).card +
        ((X ×ˢ Y).filter fun p => ¬ good p).card := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_product]
    _ ≤ _ := Nat.add_le_add_left hBadCount _

open scoped Classical in
/-- The cut estimate in the first case of Lemma 2.9. Here `X` and `Y` are
the neighbors of the sparse vertex inside and outside its dense set. -/
theorem stronglyNonadjacent_dense_cut_card (G : SimpleGraph V) (colorClass : V → Finset V)
    (inside outside X Y : Finset V) (d : ℕ)
    (hX : ∀ x ∈ X, colorClass x ⊆ inside) (hY : ∀ y ∈ Y, colorClass y ⊆ outside)
    (hSymm : ∀ {u x}, u ∈ colorClass x → x ∈ colorClass u)
    (hSize : ∀ x, (colorClass x).card ≤ 2)
    (hInternal : 3 * d ≤ 4 * X.card) (hExternal : d ≤ 10000 * Y.card)
    (hCut : 1000000 * ((inside ×ˢ outside).filter fun p => G.Adj p.1 p.2).card ≤
      5 * d ^ 2) :
    d ^ 2 ≤ 20000 * ((X ×ˢ Y).filter fun p => StronglyNonadjacent G colorClass p.1 p.2).card := by
  classical
  have hPairs := Nat.mul_le_mul hInternal hExternal
  have hProduct : 3 * d ^ 2 ≤ 40000 * (X.card * Y.card) := by
    convert hPairs using 1 <;> ring
  have hCount := stronglyNonadjacent_cross_card G colorClass inside outside X Y 2 hX hY hSymm hSize
  norm_num at hCount
  omega

open scoped Classical in
/-- A vertex in a dense cluster with at least a ten-thousandth of its
neighbors outside the cluster has many strongly nonadjacent pairs across
the cut. -/
theorem stronglyNonadjacent_denseCluster_card [Fintype V] (G : SimpleGraph V)
    [decAdj : DecidableRel G.Adj] (colorClass : V → Finset V) (d : ℕ) {center v : V}
    {S : Finset V} (hCenter : IsDenseCenter G d 2000000 center)
    (hCluster : DenseCluster G d center S) (hv : v ∈ S)
    (hExternal : d ≤ 10000 * (G.neighborFinset v \ S).card)
    (hInside : ∀ w ∈ G.neighborFinset v ∩ S, colorClass w ⊆ S)
    (hOutside : ∀ w ∈ G.neighborFinset v \ S, colorClass w ⊆ Sᶜ)
    (hSymm : ∀ {u w}, u ∈ colorClass w → w ∈ colorClass u)
    (hSize : ∀ w, (colorClass w).card ≤ 2) :
    d ^ 2 ≤ 20000 *
      (((G.neighborFinset v ∩ S) ×ˢ (G.neighborFinset v \ S)).filter
        fun p => StronglyNonadjacent G colorClass p.1 p.2).card := by
  apply stronglyNonadjacent_dense_cut_card G colorClass S Sᶜ _ _ d
    hInside hOutside hSymm hSize (hCluster.inside v hv) hExternal
  rw [@Finset.filter_congr_decidable _ (S ×ˢ Sᶜ) (fun p => G.Adj p.1 p.2)
    (fun _ => Classical.propDecidable _) (fun p => decAdj p.1 p.2)]
  rw [← cutSize_eq_card_crossing_pairs]
  have hCut := hCluster.cut_le
  unfold IsDenseCenter at hCenter
  omega

open scoped Classical in
/-- For a fixed vertex across the cut, each external neighbor of its color
class rules out at most `k` candidate partners. -/
theorem stronglyNonadjacent_partner_card (G : SimpleGraph V) (colorClass : V → Finset V)
    (x : V) (Y externalNeighbors : Finset V) (k : ℕ)
    (hExternal : ∀ y ∈ Y, ∀ u ∈ colorClass x, ∀ w ∈ colorClass y,
      G.Adj u w → w ∈ externalNeighbors)
    (hSymm : ∀ {u y}, u ∈ colorClass y → y ∈ colorClass u)
    (hSize : ∀ y, (colorClass y).card ≤ k) :
    Y.card ≤ (Y.filter fun y => StronglyNonadjacent G colorClass x y).card +
      k * externalNeighbors.card := by
  classical
  let good := StronglyNonadjacent G colorClass x
  have hCover : Y.filter (fun y => ¬ good y) ⊆ externalNeighbors.biUnion colorClass := by
    intro y hy
    obtain ⟨hy, hBad⟩ := Finset.mem_filter.mp hy
    have hEdge : ∃ u ∈ colorClass x, ∃ w ∈ colorClass y, G.Adj u w := by
      simpa [good, StronglyNonadjacent] using hBad
    obtain ⟨u, hu, w, hw, huw⟩ := hEdge
    exact Finset.mem_biUnion.mpr ⟨w, hExternal y hy u hu w hw huw, hSymm hw⟩
  have hBadCount : (Y.filter fun y => ¬ good y).card ≤ k * externalNeighbors.card := calc
    _ ≤ (externalNeighbors.biUnion colorClass).card := Finset.card_le_card hCover
    _ ≤ ∑ w ∈ externalNeighbors, (colorClass w).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ externalNeighbors, k := Finset.sum_le_sum fun w _ => hSize w
    _ = _ := by simp [Nat.mul_comm]
  calc
    Y.card = (Y.filter good).card + (Y.filter fun y => ¬ good y).card :=
      (Finset.card_filter_add_card_filter_not good).symm
    _ ≤ _ := Nat.add_le_add_left hBadCount _

open scoped Classical in
/-- A sparse neighborhood supplies many strongly nonadjacent pairs
whose endpoints belong to different groups. Dense groups have small
cuts, and a class in such a group has at most a third of the degree in
external neighbors. -/
theorem stronglyNonadjacent_sparse_neighborhood_card [Fintype V] (G : SimpleGraph V)
    [decAdj : DecidableRel G.Adj] {J : Type*} (groupOf : V → J) (colorClass : V → Finset V)
    (block : J → Finset V) (dense : J → Prop)
    (block_mem : ∀ j w, w ∈ block j ↔ groupOf w = j)
    (classGroup : ∀ w u, u ∈ colorClass w → groupOf u = groupOf w)
    (classSymm : ∀ {u w}, u ∈ colorClass w → w ∈ colorClass u)
    (classSize : ∀ w, (colorClass w).card ≤ 2)
    (sparseSingle : ∀ w, ¬dense (groupOf w) → ∀ u, groupOf u = groupOf w → u = w)
    (d : ℕ) (large : 4000000 ≤ d) (reg : G.IsRegularOfDegree d) (x : V)
    (sparse : ¬ IsDenseCenter G d 2000000 x)
    (cutBound : ∀ j, dense j → 2000000 * cutSize G (block j) ≤ 9 * d ^ 2)
    (outsideCount : ∀ j, dense j → d ≤ 4 * (G.neighborFinset x \ block j).card)
    (classBudget : ∀ w, dense (groupOf w) →
      3 * (((colorClass w).biUnion (fun u => G.neighborFinset u)) \ block (groupOf w)).card ≤ d) :
    d ^ 2 ≤ 36000000 * (((G.neighborFinset x) ×ˢ (G.neighborFinset x)).filter
      fun p : V × V => groupOf p.1 ≠ groupOf p.2 ∧ StronglyNonadjacent G colorClass p.1 p.2).card := by
  classical
  let N := G.neighborFinset x
  let good := (N ×ˢ N).filter fun p =>
    groupOf p.1 ≠ groupOf p.2 ∧ StronglyNonadjacent G colorClass p.1 p.2
  have hN : N.card = d := reg.degree_eq x
  change d ^ 2 ≤ 36000000 * good.card
  by_cases many : ∃ j, dense j ∧ d ≤ 2000 * (N ∩ block j).card
  · obtain ⟨j, hj, hInside⟩ := many
    let X := N ∩ block j
    let Y := N \ block j
    let cross := (X ×ˢ Y).filter fun p => StronglyNonadjacent G colorClass p.1 p.2
    have hStay {u w : V} (hu : u ∈ colorClass w) : u ∈ block j ↔ w ∈ block j := by
      rw [block_mem, block_mem, classGroup w u hu]
    have hX : ∀ w ∈ X, colorClass w ⊆ block j := fun _ hw _ hu =>
      (hStay hu).mpr (Finset.mem_inter.mp hw).2
    have hY : ∀ w ∈ Y, colorClass w ⊆ (block j)ᶜ := fun _ hw _ hu =>
      Finset.mem_compl.mpr (fun h => (Finset.mem_sdiff.mp hw).2 ((hStay hu).mp h))
    have hProduct : d ^ 2 ≤ 8000 * (X.card * Y.card) := by
      simpa only [pow_two, show (2000 : ℕ) * 4 = 8000 by decide, mul_mul_mul_comm] using
        Nat.mul_le_mul hInside (outsideCount j hj)
    have hCross := stronglyNonadjacent_cross_card G colorClass (block j) (block j)ᶜ X Y 2
      hX hY classSymm classSize
    rw [@Finset.filter_congr_decidable _ (block j ×ˢ (block j)ᶜ) (fun p => G.Adj p.1 p.2)
      (fun _ => Classical.propDecidable _) (fun _ => decAdj _ _)] at hCross
    rw [← cutSize_eq_card_crossing_pairs] at hCross
    have hEstimate : X.card * Y.card ≤ cross.card + 4 * cutSize G (block j) := by
      simpa only [cross, show (2 : ℕ) ^ 2 = 4 by decide] using hCross
    have hSubset : cross ⊆ good := by
      intro p hp
      obtain ⟨hp, hStrong⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpLeft, hpRight⟩ := Finset.mem_product.mp hp
      obtain ⟨hu, huBlock⟩ := Finset.mem_inter.mp hpLeft
      obtain ⟨hw, hwBlock⟩ := Finset.mem_sdiff.mp hpRight
      have hDiff : groupOf p.1 ≠ groupOf p.2 := fun h =>
        hwBlock ((block_mem _ _).mpr (h.symm.trans ((block_mem _ _).mp huBlock)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hw⟩, hDiff, hStrong⟩
    have hCard := Finset.card_le_card hSubset
    have hCut := cutBound j hj
    omega
  · let denseNeighbors := N.filter fun w => dense (groupOf w)
    let raw := (N ×ˢ N).filter fun p => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2
    have hRawLower : d ^ 2 < 4000000 * raw.card :=
      card_nonadjacent_pairs_of_not_dense G d 2000000 reg large x sparse
    have hRawCover : raw ⊆ good ∪ ((denseNeighbors ×ˢ N) ∪ (N ×ˢ denseNeighbors)) := by
      intro p hp
      obtain ⟨hp, hDistinct, hNonedge⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hw⟩ := Finset.mem_product.mp hp
      by_cases hDenseLeft : dense (groupOf p.1)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu, hDenseLeft⟩, hw⟩))
      by_cases hDenseRight : dense (groupOf p.2)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨hu, Finset.mem_filter.mpr ⟨hw, hDenseRight⟩⟩))
      apply Finset.mem_union_left _
      refine Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩
      · exact fun h => hDistinct (sparseSingle p.1 hDenseLeft _ h.symm).symm
      · intro a ha b hb
        rwa [sparseSingle p.1 hDenseLeft a (classGroup _ _ ha),
          sparseSingle p.2 hDenseRight b (classGroup _ _ hb)]
    have hRaw : raw.card ≤ good.card + 2 * (d * denseNeighbors.card) := calc
      _ ≤ (good ∪ ((denseNeighbors ×ˢ N) ∪ (N ×ˢ denseNeighbors))).card :=
        Finset.card_le_card hRawCover
      _ ≤ good.card + ((denseNeighbors ×ˢ N).card + (N ×ˢ denseNeighbors).card) :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ = _ := by simp only [Finset.card_product, hN]; ring
    let fromDense := good.filter fun p => p.1 ∈ denseNeighbors
    let fiber (w : V) := fromDense.filter fun p => p.1 = w
    have hFiber (w : V) (hw : w ∈ denseNeighbors) : d ≤ 4 * (fiber w).card := by
      let S := block (groupOf w)
      let Y := N \ S
      let external := ((colorClass w).biUnion (fun u => G.neighborFinset u)) \ S
      let partners := Y.filter fun y => StronglyNonadjacent G colorClass w y
      obtain ⟨hwN, hwDense⟩ := Finset.mem_filter.mp hw
      have hInside : 2000 * (N ∩ S).card < d := by
        exact lt_of_not_ge (fun h => many ⟨groupOf w, hwDense, h⟩)
      have hOutside : Y.card + (N ∩ S).card = d :=
        (Finset.card_sdiff_add_card_inter N S).trans hN
      have hBudget : 3 * external.card ≤ d := classBudget w hwDense
      have hPartner : Y.card ≤ partners.card + 2 * external.card := by
        apply stronglyNonadjacent_partner_card G colorClass w Y external 2 _ classSymm classSize
        intro y hy u hu z hz hAdj
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, (G.mem_neighborFinset _ _).mpr hAdj⟩, ?_⟩
        intro hzS
        exact (Finset.mem_sdiff.mp hy).2 ((block_mem _ _).mpr
          ((classGroup y z hz).symm.trans ((block_mem _ _).mp hzS)))
      let pairWith : V ↪ V × V := ⟨fun y => (w, y), fun _ _ h => congrArg Prod.snd h⟩
      have hMap : partners.map pairWith ⊆ fiber w := by
        intro p hp
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hp
        obtain ⟨hy, hStrong⟩ := Finset.mem_filter.mp hy
        obtain ⟨hyN, hyOut⟩ := Finset.mem_sdiff.mp hy
        have hDiff : groupOf w ≠ groupOf y := fun h => hyOut ((block_mem _ _).mpr h.symm)
        have hGood : (w, y) ∈ good := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hwN, hyN⟩, hDiff, hStrong⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hGood, hw⟩, rfl⟩
      have hCard : partners.card ≤ (fiber w).card := by
        simpa only [Finset.card_map] using Finset.card_le_card hMap
      omega
    have hDense : d * denseNeighbors.card ≤ 4 * good.card := calc
      _ = ∑ _ ∈ denseNeighbors, d := by simp [Nat.mul_comm]
      _ ≤ ∑ w ∈ denseNeighbors, 4 * (fiber w).card := Finset.sum_le_sum hFiber
      _ = 4 * fromDense.card := by
        rw [← Finset.mul_sum]
        congr 1
        exact (Finset.card_eq_sum_card_fiberwise (fun p hp => (Finset.mem_filter.mp hp).2)).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))
    omega

end MolloyReed
