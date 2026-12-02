import InitialRejects
import LinearReserveCompletion

/-! A Phase 3 recoloring may change old true colors. Each change can
destroy at most one repeated color in a given neighborhood. -/

namespace MolloyReed

open InitialRejects

section Recoloring

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- Newly colored vertices are free. Only changes to previously
assigned colors count against repeated-color witnesses. -/
noncomputable def changedColoredVertices (neighbors : Finset V) (before after : V → Option C) :
    Finset V :=
  open Classical in
  neighbors.filter fun v => ∃ a, before v = some a ∧ after v ≠ some a

omit [DecidableEq V] in
/-- If Phase 2 preserves the Phase 1 true colors, the final witness loss
can be bounded using only the changes made during Phase 3. -/
theorem changedColoredVertices_subset_of_extends (neighbors : Finset V)
    (before middle after : V → Option C) (h : Sparsification.Extends before middle) :
    changedColoredVertices neighbors before after ⊆ changedColoredVertices neighbors middle after := by
  classical
  intro v hv
  obtain ⟨hNeighbor, a, hBefore, hAfter⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hNeighbor, a, h v a hBefore, hAfter⟩

theorem card_repeatedColorsIn_le_after_recoloring (neighbors : Finset V) (palette : Finset C)
    (before after : V → Option C) :
    (repeatedColorsIn before neighbors palette).card ≤
      (repeatedColorsIn after neighbors palette).card + (changedColoredVertices neighbors before after).card := by
  classical
  let repeated := repeatedColorsIn before neighbors palette
  let changed := changedColoredVertices neighbors before after
  let oldColors := changed.image before
  let damaged := repeated.filter fun a => some a ∈ oldColors
  have hDamaged : damaged.card ≤ changed.card := by
    refine (Finset.card_le_card_of_injOn (t := oldColors) some (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ h => Option.some.inj h)).trans ?_
    exact Finset.card_image_le
  have hKeep (v : V) (hv : v ∈ neighbors) {a : C} (hBefore : before v = some a)
      (hNot : some a ∉ oldColors) : after v = some a := by
    by_contra hAfter
    apply hNot
    apply Finset.mem_image.mpr
    refine ⟨v, ?_, hBefore⟩
    exact Finset.mem_filter.mpr ⟨hv, ⟨a, hBefore, hAfter⟩⟩
  have hSurvive : repeated \ damaged ⊆ repeatedColorsIn after neighbors palette := by
    intro a ha
    obtain ⟨haBefore, haUndamaged⟩ := Finset.mem_sdiff.mp ha
    have hNot : some a ∉ oldColors := fun h =>
      haUndamaged (Finset.mem_filter.mpr ⟨haBefore, h⟩)
    obtain ⟨haPalette, u, hu, v, hv, huv, huc, hvc⟩ := Finset.mem_filter.mp haBefore
    exact Finset.mem_filter.mpr ⟨haPalette, u, hu, v, hv, huv, hKeep u hu huc hNot, hKeep v hv hvc hNot⟩
  calc
    repeated.card = (repeated \ damaged).card + damaged.card :=
      (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).symm
    _ ≤ _ := Nat.add_le_add (Finset.card_le_card hSurvive) hDamaged

end Recoloring

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Phase 3 can use the Phase 1 witnesses if every remaining uncolored
vertex is eligible and recoloring consumes at most half the reserve. -/
theorem persistent_reserve_after_recoloring (reg : G.IsRegularOfDegree d)
    (K : ℕ) (before after : V → Option (Fin (d + 1))) (eligible : V → Prop)
    (hRepeated : ∀ v, eligible v →
      d / K ≤ (repeatedColorsIn before (G.neighborFinset v) Finset.univ).card)
    (hEligible : ∀ v, after v = none → eligible v)
    (hChanged : ∀ v, after v = none →
      (changedColoredVertices (G.neighborFinset v) before after).card ≤ d / (2 * K)) :
    ∀ p : V → Option (Fin (d + 1)), (∀ v a, after v = some a → p v = some a) →
      ∀ v, p v = none → d / (2 * K) ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard := by
  classical
  apply graph_reserve_from_repeated_colors G d reg after
  intro v hv
  let repeated := repeatedColorsIn after (G.neighborFinset v) Finset.univ
  have hLost := card_repeatedColorsIn_le_after_recoloring (G.neighborFinset v)
    Finset.univ before after
  have hCount := (hRepeated v (hEligible v hv)).trans hLost
  have hHalf : d / (2 * K) + d / (2 * K) ≤ d / K := by
    rw [Nat.mul_comm 2 K, ← Nat.div_div_eq_div_mul]
    omega
  have hBound : d / (2 * K) ≤ repeated.card := by
    have h := (hHalf.trans hCount).trans (Nat.add_le_add_left (hChanged v hv) repeated.card)
    exact Nat.le_of_add_le_add_right h
  exact ⟨repeated, hBound, fun _ ha => (Finset.mem_filter.mp ha).2⟩

end Graph

open SimpleGraph in
/-- A Phase 3 construction with bounded reject degree, eligible survivors,
and bounded loss of old colors proves the registered earlier-phase goal. -/
theorem phase123_of_phase3_recoloring (K : ℕ) (hK : 0 < K)
    (construction : ∃ D B : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), D ≤ d → G.IsRegularOfDegree d →
      ∀ e : G.edgeSet → Fin (d + 1),
        (∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b) →
        ∃ (before after : V → Option (Fin (d + 1))) (eligible : V → Prop),
          Sparsification.Proper G after ∧
          (∀ u, (Sparsification.incomingRejects G (Sparsification.edgeLabel G e) after u).card ≤ B) ∧
          (∀ v, eligible v →
            d / K ≤ (repeatedColorsIn before (G.neighborFinset v) Finset.univ).card) ∧
          (∀ v, after v = none → eligible v) ∧
          ∀ v, after v = none →
            (changedColoredVertices (G.neighborFinset v) before after).card ≤ d / (2 * K)) :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H1 := by
  apply Sparsification.phase123_of_linear_reserve (2 * K) (by omega)
  obtain ⟨D, B, hConstruction⟩ := construction
  refine ⟨D, B, ?_⟩
  intro V _ _ G _ d hd reg e he
  obtain ⟨before, after, eligible, proper, rejects, repeats, uncolored, changed⟩ :=
    hConstruction G d hd reg e he
  refine ⟨after, proper, ?_, persistent_reserve_after_recoloring G d reg K before after eligible
    repeats uncolored changed⟩
  intro u
  rw [← Sparsification.incomingRejects_edge_card G e after u]
  exact rejects u

end MolloyReed
