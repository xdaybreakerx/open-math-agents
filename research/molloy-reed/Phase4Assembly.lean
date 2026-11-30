import Phase4Reduction
import Phase4Bounds
import FreezeLocalLemma

/-! Assembly of Phase 4 for any fixed positive linear color reserve. -/

namespace MolloyReed.Sparsification

open MeasureTheory SimpleGraph

/-- The Phase 4 statement with color reserve `d / R`. -/
def Phase4At (R : ℕ) : Prop :=
  ∃ D B : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D ≤ d → G.IsRegularOfDegree d → ∀ e : G.edgeSet → Fin (d + 1),
    (∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b) →
    ∀ c : V → Option (Fin (d + 1)),
      (∀ v w a, G.Adj v w → c v = some a → c w ≠ some a) →
      (∀ p : V → Option (Fin (d + 1)), (∀ v a, c v = some a → p v = some a) →
        ∀ v, p v = none → d / R ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard) →
      ∃ p : V → Option (Fin (d + 1)),
        (∀ v a, c v = some a → p v = some a) ∧
        (∀ v w a, G.Adj v w → p v = some a → p w ≠ some a) ∧
        (∀ u, {v | ∃ h : G.Adj u v, p v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)}.ncard ≤
          {v | ∃ h : G.Adj u v, c v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)}.ncard + B) ∧
        ∀ v, p v = none →
          2 * {w | p w = none ∧ w ≠ v ∧ (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w)}.ncard < d / R

theorem phase4_of_freeze_bounds (R : ℕ) (hR : 0 < R)
    (bounds : ∃ critical D : ℕ, ∀ d ≥ D, ∃ cap : ℕ, FreezeNumericalBoundsAt R d critical d.sqrt cap) :
    Phase4At R := by
  classical
  obtain ⟨critical, D, hd⟩ := bounds
  refine ⟨max D ((2 * R + 1) ^ 2), critical + 10, ?_⟩
  intro V _ _ G _ d hDegree hRegular e he seed hProper hReserve
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let label := edgeLabel G e
  let t := d.sqrt
  let μ := uniformTrials V (Fin (d + 1)) t
  obtain ⟨cap, h⟩ := hd d ((le_max_left _ _).trans hDegree)
  have degreeBound (v : V) : G.degree v ≤ d := (hRegular.degree_eq v).le
  have labels : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v :=
    edgeLabel_ne_of_common_neighbor G e he
  let final (x : V → Fin t → Fin (d + 1)) :=
    freezeRun G label seed seed (List.ofFn fun i w => x w i) critical 10 cap
  have hProb (v : V) : μ.real (freezeBad G d label seed t critical 10 cap v) ≤
      1 / (4 * ((freezeDependencyCount d t : ℝ) + 1)) := by
    let survivors : Set (V → Fin t → Fin (d + 1)) :=
      {x | d.sqrt < (uncoloredUnfrozenNear G d label seed (final x) critical cap v).card}
    let saturated : Set (V → Fin t → Fin (d + 1)) :=
      {x | cap < (saturatedNeighbors G label seed (final x) critical v).card}
    have hSurvive : μ.real survivors ≤ freezeSurvivorBound R d t := by
      have hEq : survivors = {x | d.sqrt + 1 ≤
          (uncoloredUnfrozenNear G d label seed (final x) critical cap v).card} := by
        ext x
        exact Nat.succ_le_iff.symm
      rw [hEq]
      exact measureReal_many_uncoloredUnfrozenNear_le G R hR d label seed critical 10 cap t (d.sqrt + 1) v
        h.degree_large (by decide) h.small_cap degreeBound labels hReserve h.small_group
    have hSat : μ.real saturated ≤ freezeSaturationBound R d critical t cap :=
      measureReal_many_saturatedNeighbors_le G R hR d label seed critical 10 cap t v h.positive_time
        h.degree_large (by decide) h.small_cap degreeBound labels hReserve h.small_witnesses
    change μ.real (survivors ∪ saturated) ≤ _
    exact (measureReal_union_le _ _).trans ((add_le_add hSurvive hSat).trans h.probability_bound)
  obtain ⟨trials, hSmall⟩ := exists_sparse_freezeRun_of_bound G d label seed t critical 10 cap degreeBound hProb
  let p := freezeRun G label seed seed trials critical 10 cap
  refine ⟨p, freezeRun_extends G label seed seed trials critical 10 cap,
    freezeRun_proper G label seed seed trials critical 10 cap hProper, ?_, ?_⟩
  · intro u
    rw [← incomingRejects_edge_card G e p u, ← incomingRejects_edge_card G e seed u]
    exact freezeRun_incomingRejects_card_le G label seed trials critical 10 cap u
  · intro v _
    rw [← uncoloredNear_card_eq G p v]
    exact sparse_neighborhood_below_reserve_at hR ((le_max_right _ _).trans hDegree) (hSmall v)

theorem phase4_at (R : ℕ) (hR : 0 < R) : Phase4At R :=
  phase4_of_freeze_bounds R hR (exists_freezeNumericalBoundsAt R hR)

theorem phase4_freeze :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H2 :=
  phase4_at 1024 (by decide)

end MolloyReed.Sparsification
