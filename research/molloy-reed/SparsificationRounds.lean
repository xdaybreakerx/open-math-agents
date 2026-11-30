import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Deterministic part of Molloy–Reed sparsification

Section 7.1 of *A Bound on the Total Chromatic Number* assigns trial colors to
uncolored vertices, then discards trials that would conflict or overload a
center. These lemmas isolate the rules that hold for every sequence of trials.
A separate probabilistic argument must show that some sequence leaves few
uncolored vertices in every distance-two neighborhood.
-/

namespace MolloyReed.Sparsification

open Finset SimpleGraph

variable {V P : Type*} [Fintype V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

def Proper (c : V → Option P) : Prop :=
  ∀ v w a, G.Adj v w → c v = some a → c w ≠ some a

def Extends (seed c : V → Option P) : Prop :=
  ∀ v a, seed v = some a → c v = some a

/-- An incoming reject at `u` is caused by the color at the other endpoint. -/
def incomingRejects (c : V → Option P) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun v => c v = some (label u v)

/-- Incoming rejects whose other endpoint was uncolored before Phase 4. -/
def newRejects (seed c : V → Option P) (u : V) : Finset V :=
  (incomingRejects G label c u).filter fun v => seed v = none

/-- Count trials matching their edge into `u` before discarding any trials. -/
def trialHits (c : V → Option P) (trial : V → P) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun v => c v = none ∧ trial v = label u v

def Retains (seed c : V → Option P) (trial : V → P) (critical batch : ℕ) (v : V) : Prop :=
  c v = none ∧
    (∀ w, G.Adj v w → c w ≠ some (trial v)) ∧
    (∀ w, G.Adj v w → c w = none → trial w ≠ trial v) ∧
    ∀ u, G.Adj u v → trial v = label u v →
      (newRejects G label seed c u).card < critical ∧ (trialHits G label c trial u).card ≤ batch

noncomputable def round (seed c : V → Option P) (trial : V → P) (critical batch : ℕ) :
    V → Option P :=
  open Classical in
  fun v => if Retains G label seed c trial critical batch v then some (trial v) else c v

theorem round_extends (seed c : V → Option P) (trial : V → P) (critical batch : ℕ) :
    Extends c (round G label seed c trial critical batch) := by
  classical
  intro v a hc
  have h : ¬ Retains G label seed c trial critical batch v := fun h => by
    simpa [hc] using h.1
  simp [round, h, hc]

theorem round_proper (seed c : V → Option P) (trial : V → P) (critical batch : ℕ)
    (proper : Proper G c) : Proper G (round G label seed c trial critical batch) := by
  classical
  intro v w a hadj hv hw
  by_cases keepV : Retains G label seed c trial critical batch v
  · have colorV : trial v = a := by simpa [round, keepV] using hv
    by_cases keepW : Retains G label seed c trial critical batch w
    · have colorW : trial w = a := by simpa [round, keepW] using hw
      exact keepV.2.2.1 w hadj keepW.1 (colorW.trans colorV.symm)
    · have hc : c w = some a := by simpa [round, keepW] using hw
      exact keepV.2.1 w hadj (hc.trans (congrArg some colorV.symm))
  · have hc : c v = some a := by simpa [round, keepV] using hv
    by_cases keepW : Retains G label seed c trial critical batch w
    · have colorW : trial w = a := by simpa [round, keepW] using hw
      exact keepW.2.1 v hadj.symm (hc.trans (congrArg some colorW.symm))
    · exact proper v w a hadj hc (by simpa [round, keepW] using hw)

theorem newRejects_round_card_le (seed c : V → Option P) (trial : V → P)
    (critical batch : ℕ) (u : V) :
    (newRejects G label seed (round G label seed c trial critical batch) u).card ≤
      max (newRejects G label seed c u).card (critical + batch) := by
  classical
  let old := newRejects G label seed c u
  let fresh := newRejects G label seed (round G label seed c trial critical batch) u \ old
  have freshHit {v : V} (hv : v ∈ fresh) :
      Retains G label seed c trial critical batch v ∧ v ∈ trialHits G label c trial u := by
    obtain ⟨after, notOld⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨incoming, wasUncolored⟩ := Finset.mem_filter.mp after
    obtain ⟨neighbor, hColor⟩ := Finset.mem_filter.mp incoming
    by_cases keep : Retains G label seed c trial critical batch v
    · have hMatch : trial v = label u v := by simpa [round, keep] using hColor
      exact ⟨keep, Finset.mem_filter.mpr ⟨neighbor, keep.1, hMatch⟩⟩
    · have hOld : c v = some (label u v) := by simpa [round, keep] using hColor
      exact (notOld (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨neighbor, hOld⟩, wasUncolored⟩)).elim
  have hUnion : newRejects G label seed (round G label seed c trial critical batch) u ⊆ old ∪ fresh := by
    intro v hv
    by_cases h : v ∈ old
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
  have hSum := (Finset.card_le_card hUnion).trans (Finset.card_union_le old fresh)
  by_cases hEmpty : fresh.Nonempty
  · obtain ⟨v, hv⟩ := hEmpty
    obtain ⟨keep, hit⟩ := freshHit hv
    obtain ⟨hAdj, _, matchColor⟩ := Finset.mem_filter.mp hit
    have bounds := keep.2.2.2 u ((G.mem_neighborFinset u v).mp hAdj) matchColor
    have hBatch : fresh.card ≤ batch :=
      (Finset.card_le_card fun _ h => (freshHit h).2).trans bounds.2
    exact hSum.trans ((Nat.add_le_add bounds.1.le hBatch).trans (le_max_right _ _))
  · rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, Finset.card_empty, Nat.add_zero] at hSum
    exact hSum.trans (le_max_left _ _)

noncomputable def run (seed c : V → Option P) (trials : List (V → P)) (critical batch : ℕ) : V → Option P :=
  trials.foldl (fun state trial => round G label seed state trial critical batch) c

theorem run_extends (seed c : V → Option P) (trials : List (V → P))
    (critical batch : ℕ) : Extends c (run G label seed c trials critical batch) := by
  induction trials generalizing c with
  | nil => exact fun _ _ h => h
  | cons trial trials ih =>
    exact fun v a h => ih _ v a (round_extends G label seed c trial critical batch v a h)

theorem run_proper (seed c : V → Option P) (trials : List (V → P))
    (critical batch : ℕ) (proper : Proper G c) :
    Proper G (run G label seed c trials critical batch) := by
  induction trials generalizing c with
  | nil => exact proper
  | cons trial trials ih =>
    exact ih _ (round_proper G label seed c trial critical batch proper)

theorem run_newRejects_card_le (seed c : V → Option P) (trials : List (V → P))
    (critical batch : ℕ) (u : V) (hInitial : (newRejects G label seed c u).card ≤ critical + batch) :
    (newRejects G label seed (run G label seed c trials critical batch) u).card ≤ critical + batch := by
  induction trials generalizing c with
  | nil => exact hInitial
  | cons trial trials ih =>
    exact ih _ ((newRejects_round_card_le G label seed c trial critical batch u).trans
      (max_le hInitial le_rfl))

/-- The reject budget is independent of the number of rounds. -/
theorem run_incomingRejects_card_le (seed : V → Option P) (trials : List (V → P))
    (critical batch : ℕ) (u : V) :
    (incomingRejects G label (run G label seed seed trials critical batch) u).card ≤
      (incomingRejects G label seed u).card + (critical + batch) := by
  classical
  let final := run G label seed seed trials critical batch
  have hZero : newRejects G label seed seed u = ∅ := by
    ext v
    cases h : seed v <;> simp [newRejects, incomingRejects, h]
  have hNew : (newRejects G label seed final u).card ≤ critical + batch :=
    run_newRejects_card_le G label seed seed trials critical batch u (by simp [hZero])
  have hSub : incomingRejects G label final u ⊆
      incomingRejects G label seed u ∪ newRejects G label seed final u := by
    intro v hv
    obtain ⟨adj, hColor⟩ := Finset.mem_filter.mp hv
    cases hSeed : seed v with
    | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hSeed⟩)
    | some a =>
      have hExt := run_extends G label seed seed trials critical batch v a hSeed
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨adj, hSeed.trans (hExt.symm.trans hColor)⟩)
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hNew _))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem edist_le_two_of_adj {u v : V} (h : G.Adj u v) : G.edist u v ≤ 2 := by
  rw [G.edist_eq_one_iff_adj.mpr h]
  decide

omit [Fintype V] [DecidableRel G.Adj] in
private theorem edist_le_two_of_common_neighbor {u v w : V}
    (hv : G.Adj v u) (hw : G.Adj u w) : G.edist v w ≤ 2 := by
  simpa [G.edist_eq_one_iff_adj.mpr hv, G.edist_eq_one_iff_adj.mpr hw, one_add_one_eq_two] using
    (G.edist_triangle (u := v) (v := u) (w := w))

/-- A round only reads colors and trials at graph distance at most two from
the output vertex. This holds across components by using extended distance. -/
theorem round_local (seed₁ seed₂ c₁ c₂ : V → Option P) (trial₁ trial₂ : V → P)
    (critical batch : ℕ) (v : V)
    (hSeed : ∀ w, G.edist v w ≤ 2 → seed₁ w = seed₂ w)
    (hColor : ∀ w, G.edist v w ≤ 2 → c₁ w = c₂ w)
    (hTrial : ∀ w, G.edist v w ≤ 2 → trial₁ w = trial₂ w) :
    round G label seed₁ c₁ trial₁ critical batch v = round G label seed₂ c₂ trial₂ critical batch v := by
  classical
  have here : G.edist v v ≤ 2 := by simp
  have counts (u : V) (adj : G.Adj u v) :
      newRejects G label seed₁ c₁ u = newRejects G label seed₂ c₂ u ∧
      trialHits G label c₁ trial₁ u = trialHits G label c₂ trial₂ u := by
    constructor <;> ext w <;> by_cases h : G.Adj u w
    · have near := edist_le_two_of_common_neighbor G adj.symm h
      simp [newRejects, incomingRejects, h, hSeed w near, hColor w near]
    · simp [newRejects, incomingRejects, h]
    · have near := edist_le_two_of_common_neighbor G adj.symm h
      simp [trialHits, h, hColor w near, hTrial w near]
    · simp [trialHits, h]
  have hKeep : Retains G label seed₁ c₁ trial₁ critical batch v ↔
      Retains G label seed₂ c₂ trial₂ critical batch v := by
    unfold Retains
    rw [hColor v here, hTrial v here]
    constructor <;> rintro ⟨hv, old, concurrent, capacity⟩ <;> refine ⟨hv, ?_, ?_, ?_⟩
    · intro w h
      simpa only [hColor w (edist_le_two_of_adj G h)] using old w h
    · intro w h uncolored
      have near := edist_le_two_of_adj G h
      simpa only [hTrial w near] using concurrent w h ((hColor w near).trans uncolored)
    · intro u adj hit
      simpa only [(counts u adj).1, (counts u adj).2] using capacity u adj hit
    · intro w h
      simpa only [← hColor w (edist_le_two_of_adj G h)] using old w h
    · intro w h uncolored
      have near := edist_le_two_of_adj G h
      simpa only [← hTrial w near] using concurrent w h ((hColor w near).symm.trans uncolored)
    · intro u adj hit
      simpa only [← (counts u adj).1, ← (counts u adj).2] using capacity u adj hit
  simp [round, hKeep, hTrial v here, hColor v here]

/-- After `t` rounds a vertex only depends on trials within distance `2t`.
The paired lists give corresponding trials for the same rounds. -/
theorem run_local (seed₁ seed₂ c₁ c₂ : V → Option P) (trials₁ trials₂ : List (V → P))
    (critical batch : ℕ) (v : V)
    (hSeed : ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) → seed₁ w = seed₂ w)
    (hColor : ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) → c₁ w = c₂ w)
    (hTrials : List.Forall₂
      (fun f g => ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) → f w = g w) trials₁ trials₂) :
    run G label seed₁ c₁ trials₁ critical batch v = run G label seed₂ c₂ trials₂ critical batch v := by
  induction trials₁ generalizing trials₂ c₁ c₂ with
  | nil =>
    cases hTrials
    exact hColor v (by simp)
  | cons f fs ih =>
    cases hTrials with
    | @cons _ g _ gs hfg hRest =>
      have narrow (w : V) (hw : G.edist v w ≤ (↑(2 * fs.length) : ℕ∞)) :
          G.edist v w ≤ (↑(2 * (f :: fs).length) : ℕ∞) := by
        exact hw.trans (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_succ fs.length))
      change run G label seed₁ (round G label seed₁ c₁ f critical batch) fs critical batch v =
        run G label seed₂ (round G label seed₂ c₂ g critical batch) gs critical batch v
      apply ih _ _ _ (fun w hw => hSeed w (narrow w hw))
      · intro w hw
        have around (x : V) (hx : G.edist w x ≤ 2) :
            G.edist v x ≤ (↑(2 * (f :: fs).length) : ℕ∞) := by
          have hDist := (G.edist_triangle (u := v) (v := w) (w := x)).trans (add_le_add hw hx)
          simpa [List.length_cons, Nat.mul_succ, Nat.cast_add] using hDist
        exact round_local G label seed₁ seed₂ c₁ c₂ f g critical batch w
          (fun x hx => hSeed x (around x hx)) (fun x hx => hColor x (around x hx))
          (fun x hx => hfg x (around x hx))
      · exact hRest.imp (fun _ _ h w hw => h w (narrow w hw))

/-- The uncolored vertices at distance at most two, excluding the center. -/
noncomputable def uncoloredNear (c : V → Option P) (v : V) : Finset V :=
  open Classical in
  Finset.univ.filter fun w => c w = none ∧ w ≠ v ∧ G.edist v w ≤ 2

omit [DecidableEq P] [DecidableRel G.Adj] in
/-- The distance-based count agrees with the adjacency formulation of Phase 4. -/
theorem uncoloredNear_card_eq (c : V → Option P) (v : V) :
    (uncoloredNear G c v).card =
      {w | c w = none ∧ w ≠ v ∧ (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w)}.ncard := by
  have hSet : (uncoloredNear G c v : Set V) =
      {w | c w = none ∧ w ≠ v ∧ (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w)} := by
    ext w
    simp only [uncoloredNear, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨hw, hne, hDist⟩ => ⟨hw, hne, ?_⟩, fun ⟨hw, hne, hNear⟩ => ⟨hw, hne, ?_⟩⟩
    · rcases lt_or_eq_of_le hDist with hLt | hTwo
      · exact Or.inl
          ((G.edist_le_one_iff_adj_or_eq.mp (ENat.lt_two_iff.mp hLt)).resolve_right hne.symm)
      · obtain ⟨u, hu⟩ := (G.edist_eq_two_iff.mp hTwo).2.2
        obtain ⟨hv, hw⟩ := G.mem_commonNeighbors.mp hu
        exact Or.inr ⟨u, hv.symm, hw.symm⟩
    · rcases hNear with hAdj | ⟨u, hv, hw⟩
      · exact edist_le_two_of_adj G hAdj
      · exact edist_le_two_of_common_neighbor G hv.symm hw
  rw [← hSet, Set.ncard_coe_finset]

/-- Each bad sparsification event after `t` rounds reads only trials within
distance `2t + 2` of the center whose uncolored vertices are counted. -/
theorem run_uncoloredNear_local (seed : V → Option P) (trials₁ trials₂ : List (V → P))
    (critical batch : ℕ) (v : V)
    (hTrials : List.Forall₂
      (fun f g => ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) + 2 → f w = g w)
      trials₁ trials₂) :
    uncoloredNear G (run G label seed seed trials₁ critical batch) v =
      uncoloredNear G (run G label seed seed trials₂ critical batch) v := by
  ext w
  simp only [uncoloredNear, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hNear : G.edist v w ≤ 2
  · have hRun : run G label seed seed trials₁ critical batch w =
        run G label seed seed trials₂ critical batch w := by
      apply run_local G label seed seed seed seed trials₁ trials₂ critical batch w
        (fun _ _ => rfl) (fun _ _ => rfl)
      refine hTrials.imp (fun _ _ h x hx => h x ?_)
      exact (G.edist_triangle (u := v) (v := w) (w := x)).trans
        ((add_le_add hNear hx).trans_eq (add_comm _ _))
    rw [hRun]
  · simp [hNear]

/-- Vertices at extended graph distance at most a finite radius. -/
noncomputable def closedBall (r : ℕ) (v : V) : Finset V :=
  open Classical in
  Finset.univ.filter fun w => G.edist v w ≤ (r : ℕ∞)

omit [DecidableEq P] [DecidableRel G.Adj] in
@[simp] theorem mem_closedBall {r : ℕ} {v w : V} :
    w ∈ closedBall G r v ↔ G.edist v w ≤ (r : ℕ∞) := by
  simp [closedBall]

omit [DecidableEq P] in
theorem closedBall_card_le (d : ℕ) (maxDegree : ∀ v, G.degree v ≤ d) (r : ℕ) (v : V) :
    (closedBall G r v).card ≤ (d + 1) ^ r := by
  classical
  induction r generalizing v with
  | zero =>
    have hBall : closedBall G 0 v = {v} := by
      ext w
      simp [G.edist_eq_zero_iff, eq_comm]
    simp [hBall]
  | succ r ih =>
    let centers := insert v (G.neighborFinset v)
    have hSub : closedBall G (r + 1) v ⊆ centers.biUnion (closedBall G r) := by
      intro w hw
      rw [mem_closedBall] at hw
      obtain ⟨path, hLen⟩ := G.exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hw)
      cases path with
      | nil => exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_insert_self _ _, by simp⟩
      | cons hAdj path =>
        refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_insert_of_mem
          ((G.mem_neighborFinset _ _).mpr hAdj), (mem_closedBall G).mpr ?_⟩
        rw [← hLen, Walk.length_cons] at hw
        exact path.edist_le.trans (by
          exact_mod_cast Nat.le_of_succ_le_succ (by exact_mod_cast hw))
    have hCenters : centers.card ≤ d + 1 := by
      dsimp only [centers]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (by simpa using maxDegree v) 1)
    rw [pow_succ, Nat.mul_comm]
    exact (Finset.card_le_card hSub).trans
      ((Finset.card_biUnion_le_card_mul _ _ _ fun w _ => ih w).trans
        (Nat.mul_le_mul_right _ hCenters))

omit [DecidableEq P] [DecidableRel G.Adj] in
theorem closedBall_disjoint {r : ℕ} {v w : V} (hFar : (↑(r + r) : ℕ∞) < G.edist v w) :
    Disjoint (closedBall G r v) (closedBall G r w) := by
  refine Finset.disjoint_left.mpr fun x hv hw => hFar.not_ge ?_
  rw [mem_closedBall, G.edist_comm (u := w)] at hw
  exact (G.edist_triangle (u := v) (v := x) (w := w)).trans
    (by simpa only [Nat.cast_add] using add_le_add ((mem_closedBall G).mp hv) hw)

end MolloyReed.Sparsification
