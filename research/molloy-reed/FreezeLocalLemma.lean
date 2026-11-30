import SaturationTail

/-! The local lemma applied to the two final events of the freezing
process. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A center is bad if it sees too many unfrozen survivors or too many
saturated neighbors. -/
def freezeBad (d : ℕ) (label : V → V → Fin (d + 1)) (seed : V → Option (Fin (d + 1)))
    (t critical batch cap : ℕ) (v : V) : Set (V → Fin t → Fin (d + 1)) :=
  {x | let final := freezeRun G label seed seed (List.ofFn fun i w => x w i) critical batch cap
       d.sqrt < (uncoloredUnfrozenNear G d label seed final critical cap v).card ∨
         cap < (saturatedNeighbors G label seed final critical v).card}

theorem freezeBad_dependsOn (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (t critical batch cap : ℕ) (v : V) :
    DependsOn (fun x => x ∈ freezeBad G d label seed t critical batch cap v)
      (closedBall G (2 * t + 4) v : Set V) := by
  intro x y hxy
  let xs := List.ofFn fun (i : Fin t) w => x w i
  let ys := List.ofFn fun (i : Fin t) w => y w i
  have hLists : List.Forall₂ (fun f g : V → Fin (d + 1) => ∀ w,
      G.edist v w ≤ (↑(2 * t) : ℕ∞) + 4 → f w = g w) xs ys := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [xs, ys], ?_⟩
    intro i hi₁ hi₂ w hw
    simp only [xs, ys, List.get_eq_getElem, List.getElem_ofFn]
    have hEq := hxy w ((mem_closedBall G).mpr (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hw))
    exact congrFun hEq ⟨i, by simpa [xs] using hi₁⟩
  have hSurvive := uncoloredUnfrozenNear_local G d label seed critical batch cap v xs ys
    (by simpa only [xs, List.length_ofFn] using hLists)
  have hLists' : List.Forall₂ (fun f g : V → Fin (d + 1) => ∀ w,
      G.edist v w ≤ (↑(2 * t) : ℕ∞) + 2 → f w = g w) xs ys :=
    hLists.imp (fun _ _ h w hw => h w (hw.trans (add_le_add_right (show (2 : ℕ∞) ≤ 4 by decide) _)))
  have hSat := (freezeRun_neighborhood_local G label seed xs ys critical batch cap v
    (by simpa only [xs, List.length_ofFn] using hLists')).2
  change (d.sqrt < (uncoloredUnfrozenNear G d label seed
      (freezeRun G label seed seed xs critical batch cap) critical cap v).card ∨
    cap < (saturatedNeighbors G label seed (freezeRun G label seed seed xs critical batch cap) critical v).card) =
    (d.sqrt < (uncoloredUnfrozenNear G d label seed
      (freezeRun G label seed seed ys critical batch cap) critical cap v).card ∨
    cap < (saturatedNeighbors G label seed (freezeRun G label seed seed ys critical batch cap) critical v).card)
  rw [hSurvive, hSat]

/-- Small per-center failure probabilities supply a trial sequence that
is sparse and has no frozen vertices. -/
theorem exists_sparse_freezeRun_of_bound (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (t critical batch cap : ℕ) (maxDegree : ∀ v, G.degree v ≤ d)
    (prob : ∀ v, (uniformTrials V (Fin (d + 1)) t).real (freezeBad G d label seed t critical batch cap v) ≤
      1 / (4 * ((((d + 1) ^ ((2 * t + 4) + (2 * t + 4)) : ℕ) : ℝ) + 1))) :
    ∃ trials : List (V → Fin (d + 1)), ∀ v,
      (uncoloredNear G (freezeRun G label seed seed trials critical batch cap) v).card ≤ d.sqrt := by
  classical
  let μ := uniformTrials V (Fin (d + 1)) t
  let A := freezeBad G d label seed t critical batch cap
  let r := 2 * t + 4
  let ball := closedBall G r
  let X (v : V) (x : V → Fin t → Fin (d + 1)) := x v
  have hX : iIndepFun X μ := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hIndep (v : V) (s : Finset V) (_ : v ∉ s) (far : Disjoint s (closedBall G (r + r) v)) :
      IndepSet (A v) (avoidEvents A s) μ := by
    let region := s.biUnion ball
    have hSep : Disjoint (ball v) region := by
      refine Finset.disjoint_left.mpr fun w hv hw => ?_
      obtain ⟨u, hu, huw⟩ := Finset.mem_biUnion.mp hw
      have hFar : (↑(r + r) : ℕ∞) < G.edist v u :=
        lt_of_not_ge (fun h => Finset.disjoint_left.mp far hu ((mem_closedBall G).mpr h))
      exact Finset.disjoint_left.mp (closedBall_disjoint G hFar) hv huw
    have hAvoid : DependsOn (fun x => x ∈ avoidEvents A s) (region : Set V) := by
      intro x y hxy
      have hLocal u (hu : u ∈ s) :=
        freezeBad_dependsOn G d label seed t critical batch cap u
          (x := x) (y := y) (fun w hw => hxy w (Finset.mem_biUnion.mpr ⟨u, hu, hw⟩))
      apply propext
      exact ⟨fun h u hu => Eq.mp (congrArg Not (hLocal u hu)) (h u hu),
        fun h u hu => Eq.mp (congrArg Not (hLocal u hu)).symm (h u hu)⟩
    exact indepSet_of_dependsOn X hX (fun v => measurable_pi_apply v) (ball v) region hSep
      (A v) (avoidEvents A s) (freezeBad_dependsOn G d label seed t critical batch cap v) hAvoid
  let D := (d + 1) ^ (r + r)
  obtain ⟨p, hp, hp₁, hParam⟩ := localLemma_parameter D
  obtain ⟨x, hx⟩ := exists_avoid_of_local_lemma (μ := μ) A (closedBall G (r + r))
    (fun v => (Set.to_countable (A v)).measurableSet) D (closedBall_card_le G d maxDegree (r + r))
    p hp hp₁ (fun v => (prob v).trans hParam) hIndep
  let trials := List.ofFn fun i w => x w i
  let final := freezeRun G label seed seed trials critical batch cap
  have hSafe (v : V) : (saturatedNeighbors G label seed final critical v).card ≤ cap :=
    le_of_not_gt (fun h => hx v (Or.inr h))
  refine ⟨trials, fun v => ?_⟩
  have hEq : uncoloredUnfrozenNear G d label seed final critical cap v = uncoloredNear G final v := by
    ext w
    simp [uncoloredUnfrozenNear, hSafe w]
  have hSurvive : (uncoloredUnfrozenNear G d label seed final critical cap v).card ≤ d.sqrt :=
    le_of_not_gt (fun h => hx v (Or.inl h))
  rwa [hEq] at hSurvive

end MolloyReed.Sparsification
