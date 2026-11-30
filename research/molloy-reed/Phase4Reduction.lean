import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1
import PersistentReserve
import SparsificationProbability

/-! A sparse sequence of trials supplies the Phase 4 hypothesis in the
Molloy–Reed reduction. The color reserve is the input to finding such a
sequence. The round invariants handle its effect on incoming rejects. -/

namespace MolloyReed.Sparsification

open SimpleGraph

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

def edgeLabel (e : G.edgeSet → Fin (d + 1)) (u v : V) : Fin (d + 1) :=
  if h : G.Adj u v then e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩ else default

theorem edgeLabel_ne_of_common_neighbor (e : G.edgeSet → Fin (d + 1))
    (proper : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (v u w : V) (hu : G.Adj u v) (hw : G.Adj w v) (hne : u ≠ w) :
    edgeLabel G e u v ≠ edgeLabel G e w v := by
  simp only [edgeLabel, hu, hw, dite_true]
  exact proper _ _ (fun h => hne (Sym2.congr_left.mp (congrArg Subtype.val h)))
    ⟨v, by simp, by simp⟩

theorem incomingRejects_edge_card [Fintype V] (e : G.edgeSet → Fin (d + 1))
    (p : V → Option (Fin (d + 1))) (u : V) :
    (incomingRejects G (edgeLabel G e) p u).card =
      {v | ∃ h : G.Adj u v, p v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)}.ncard := by
  have hSet : (incomingRejects G (edgeLabel G e) p u : Set V) =
      {v | ∃ h : G.Adj u v, p v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)} := by
    ext v
    by_cases h : G.Adj u v <;> simp [incomingRejects, edgeLabel, G.mem_neighborFinset, h]
  rw [← hSet, Set.ncard_coe_finset]

/-- The remaining existence claim for a sequence of trials. It uses the
reserve of available colors and asks for a square-root bound on survivors. -/
def HasSparseTrials (D critical batch : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D ≤ d → G.IsRegularOfDegree d → ∀ e : G.edgeSet → Fin (d + 1),
    (∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b) →
    ∀ c : V → Option (Fin (d + 1)), Proper G c →
      (∀ p : V → Option (Fin (d + 1)), Extends c p →
        ∀ v, p v = none → d / 1024 ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard) →
      ∃ trials : List (V → Fin (d + 1)), ∀ v,
        (uncoloredNear G (run G (edgeLabel G e) c c trials critical batch) v).card ≤ d.sqrt

theorem phase4_of_sparse_trials (D critical batch : ℕ) (hSparse : HasSparseTrials D critical batch) :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H2 := by
  refine ⟨max D (2049 ^ 2), critical + batch, ?_⟩
  intro V _ _ G _ d hDegree hRegular e hEdge c hProper hReserve
  obtain ⟨trials, hTrials⟩ :=
    hSparse G d ((le_max_left _ _).trans hDegree) hRegular e hEdge c hProper hReserve
  let label := edgeLabel G e
  let p := run G label c c trials critical batch
  refine ⟨p, run_extends G label c c trials critical batch,
    run_proper G label c c trials critical batch hProper, ?_, ?_⟩
  · intro u
    rw [← incomingRejects_edge_card G e p u, ← incomingRejects_edge_card G e c u]
    exact run_incomingRejects_card_le G label c trials critical batch u
  · intro v _
    rw [← uncoloredNear_card_eq G p v]
    exact sparse_neighborhood_below_reserve ((le_max_right _ _).trans hDegree) (hTrials v)

/-- A per-vertex probability bound for the uniform process suffices for the
exact Phase 4 statement in the reduction. -/
theorem phase4_of_uniform_bound (D critical batch : ℕ)
    (hProb : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), D ≤ d → G.IsRegularOfDegree d → ∀ e : G.edgeSet → Fin (d + 1),
      (∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b) →
      ∀ c : V → Option (Fin (d + 1)), Proper G c →
        (∀ p : V → Option (Fin (d + 1)), Extends c p →
          ∀ v, p v = none → d / 1024 ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard) →
        ∃ t : ℕ, ∀ v, (uniformTrials V (Fin (d + 1)) t).real
          (badSparsification G (edgeLabel G e) c t critical batch d.sqrt v) ≤
          1 / (4 * (((d + 1 : ℕ) : ℝ) ^ ((2 * t + 2) + (2 * t + 2)) + 1))) :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H2 := by
  apply phase4_of_sparse_trials D critical batch
  intro V _ _ G _ d hDegree hRegular e hEdge c hProper hReserve
  obtain ⟨t, hSmall⟩ := hProb G d hDegree hRegular e hEdge c hProper hReserve
  obtain ⟨trials, _, hSparse⟩ := exists_sparse_trials_of_uniform_bound G (edgeLabel G e)
    c t critical batch d.sqrt d (fun v => (hRegular.degree_eq v).le) hSmall
  exact ⟨trials, hSparse⟩

end MolloyReed.Sparsification
