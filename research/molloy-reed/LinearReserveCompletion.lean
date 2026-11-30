import FinishPartialColoring
import Phase4Assembly

/-! A linear reserve with any positive coefficient suffices for the
Molloy–Reed reduction, via the freezing rounds and greedy completion. -/

namespace MolloyReed.Sparsification

open SimpleGraph

/-- A partial proper coloring with bounded rejects and a reserve of `d / R`
colors that persists under extensions. -/
def Phase123At (R : ℕ) : Prop :=
  ∃ D B : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D ≤ d → G.IsRegularOfDegree d → ∀ e : G.edgeSet → Fin (d + 1),
    (∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b) →
    ∃ c : V → Option (Fin (d + 1)),
      (∀ v w a, G.Adj v w → c v = some a → c w ≠ some a) ∧
      (∀ u, {v | ∃ h : G.Adj u v, c v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)}.ncard ≤ B) ∧
      ∀ p : V → Option (Fin (d + 1)), (∀ v a, c v = some a → p v = some a) →
        ∀ v, p v = none → d / R ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard

/-- The remaining part of the Molloy–Reed construction. Each uncolored
vertex needs enough distinct repeated colors among its neighbors. -/
def Phase123RepeatedAt (R : ℕ) : Prop :=
  ∃ D B : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D ≤ d → G.IsRegularOfDegree d → ∀ e : G.edgeSet → Fin (d + 1),
    (∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b) →
    ∃ c : V → Option (Fin (d + 1)),
      (∀ v w a, G.Adj v w → c v = some a → c w ≠ some a) ∧
      (∀ u, {v | ∃ h : G.Adj u v, c v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)}.ncard ≤ B) ∧
      ∀ v, c v = none → ∃ repeated : Finset (Fin (d + 1)),
        d / R ≤ repeated.card ∧ ∀ a ∈ repeated, ∃ w ∈ G.neighborFinset v, ∃ x ∈ G.neighborFinset v,
          w ≠ x ∧ c w = some a ∧ c x = some a

theorem phase123_at_of_repeated_colors (R : ℕ) (initial : Phase123RepeatedAt R) : Phase123At R := by
  obtain ⟨D, B, h⟩ := initial
  refine ⟨D, B, ?_⟩
  intro V _ _ G _ d hd hReg e he
  obtain ⟨c, hProper, hIncoming, hRepeats⟩ := h G d hd hReg e he
  exact ⟨c, hProper, hIncoming, graph_reserve_from_repeated_colors G d hReg c hRepeats⟩

/-- The generalized freezing argument followed by deterministic completion
gives the required vertex coloring with uniformly bounded rejects. -/
theorem bounded_rejects_of_linear_reserve (R : ℕ) (hR : 0 < R) (initial : Phase123At R) :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2.H2 := by
  classical
  obtain ⟨D₁, B₁, h₁⟩ := initial
  obtain ⟨D₂, B₂, h₂⟩ := phase4_at R hR
  refine ⟨max D₁ D₂, B₁ + B₂ + 2, ?_⟩
  intro V _ _ G _ d hD hReg e he
  obtain ⟨c, hProper, hIncoming, hReserve⟩ := h₁ G d ((le_max_left _ _).trans hD) hReg e he
  obtain ⟨p, hpExt, hpProper, hpIncoming, hpNear⟩ :=
    h₂ G d ((le_max_right _ _).trans hD) hReg e he c hProper hReserve
  let available (v : V) : Finset (Fin (d + 1)) :=
    Finset.univ.filter fun a => ∀ w, G.Adj v w → p w ≠ some a
  apply MolloyReed.complete_from_available_colors G e he p available (B₁ + B₂) hpProper
  · intro u
    change (incomingRejects G (edgeLabel G e) p u).card ≤ _
    rw [incomingRejects_edge_card]
    exact (hpIncoming u).trans (Nat.add_le_add_right (hIncoming u) B₂)
  · exact fun v _ a ha => (Finset.mem_filter.mp ha).2
  · intro v hv
    have hNear : (nearbyUncolored G p v : Set V) =
        {w | p w = none ∧ w ≠ v ∧ (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w)} := by
      ext w
      simp [nearbyUncolored]
    have hAvail : (available v : Set (Fin (d + 1))) =
        {a | ∀ w, G.Adj v w → p w ≠ some a} := by
      ext a
      simp [available]
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hNear, hAvail]
    exact (hpNear v hv).trans_le (hReserve p hpExt v hv)

/-- The earlier phases can establish the registered hypothesis using a
reserve with any positive linear coefficient. -/
theorem phase123_of_linear_reserve (R : ℕ) (hR : 0 < R) (initial : Phase123At R) :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H1 := by
  obtain ⟨D, B, h⟩ := bounded_rejects_of_linear_reserve R hR initial
  refine ⟨D, B, ?_⟩
  intro V _ _ G _ d hd hReg e he
  obtain ⟨k, hkProper, hkBound⟩ := h G d hd hReg e he
  refine ⟨fun v => some (k v), ?_, ?_, ?_⟩
  · intro v w a hvw hv hw
    exact hkProper v w hvw (Option.some.inj (hv.trans hw.symm))
  · intro u
    apply (Set.ncard_le_ncard_of_injOn (fun v => s(u, v)) ?_ ?_).trans (hkBound u)
    · rintro v ⟨hv, hcolor⟩
      exact ⟨by simp, ⟨(G.mem_edgeSet).mpr hv, v, by simp, Option.some.inj hcolor⟩⟩
    · exact fun _ _ _ _ heq => Sym2.congr_right.mp heq
  · intro p hp v hv
    have hColor := hp v (k v) rfl
    simp [hv] at hColor

/-- Any degree-independent positive linear bound on repeated colors proves
the registered hypothesis for the earlier phases. -/
theorem phase123_of_repeated_colors (R : ℕ) (hR : 0 < R) (initial : Phase123RepeatedAt R) :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H1 :=
  phase123_of_linear_reserve R hR (phase123_at_of_repeated_colors R initial)

end MolloyReed.Sparsification
