import LocalLemma
import SparsificationRounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Logic.Function.DependsOn
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic

/-! For independent trial colors, a bad sparsification event is jointly
independent of the events outside its dependency neighborhood. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph

variable {V P : Type*} [Fintype V] [Fintype P] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- The trials are indexed by vertex and round in the sample space, and
passed to the coloring procedure in round order. -/
def badSparsification (seed : V → Option P) (t critical batch limit : ℕ) (v : V) :
    Set (V → Fin t → P) :=
  {x | limit < (uncoloredNear G
    (run G label seed seed (List.ofFn fun i w => x w i) critical batch) v).card}

omit [Fintype P] in
theorem badSparsification_dependsOn (seed : V → Option P) (t critical batch limit : ℕ) (v : V) :
    DependsOn (fun x => x ∈ badSparsification G label seed t critical batch limit v)
      (closedBall G (2 * t + 2) v : Set V) := by
  intro x y hxy
  have hLists : List.Forall₂ (fun f g : V → P => ∀ w,
      G.edist v w ≤ (↑(2 * t) : ℕ∞) + 2 → f w = g w)
      (List.ofFn fun i w => x w i) (List.ofFn fun i w => y w i) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp, ?_⟩
    intro i hi₁ hi₂ w hw
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    have hEq := hxy w ((mem_closedBall G).mpr (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hw))
    exact congrFun hEq ⟨i, by simpa using hi₁⟩
  have hNear := run_uncoloredNear_local G label seed (List.ofFn fun i w => x w i)
    (List.ofFn fun i w => y w i) critical batch v (by simpa only [List.length_ofFn] using hLists)
  simp only [badSparsification, Set.mem_ofPred_eq, hNear]

/-- Events supported on disjoint sets of independent coordinates are independent. -/
theorem indepSet_of_dependsOn {α Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    {μ : Measure Ω} (X : V → Ω → α) (hX : iIndepFun X μ) (hMeas : ∀ v, Measurable (X v))
    (s t : Finset V) (hDisjoint : Disjoint s t) (A B : Set (V → α))
    (hA : DependsOn (fun x => x ∈ A) (s : Set V))
    (hB : DependsOn (fun x => x ∈ B) (t : Set V)) :
    IndepSet {ω | (fun v => X v ω) ∈ A} {ω | (fun v => X v ω) ∈ B} μ := by
  obtain ⟨a, ha⟩ := dependsOn_iff_exists_comp.mp hA
  obtain ⟨b, hb⟩ := dependsOn_iff_exists_comp.mp hB
  let := hX.isProbabilityMeasure
  have h := (indepFun_iff_indepSet_preimage
    (measurable_pi_lambda (fun ω (i : s) => X i ω) (fun i => hMeas i))
    (measurable_pi_lambda (fun ω (i : t) => X i ω) (fun i => hMeas i))).mp
    (hX.indepFun_finset s t hDisjoint hMeas) {x | a x} {x | b x}
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  have haSet : {ω | (fun v => X v ω) ∈ A} = (fun ω (i : s) => X i ω) ⁻¹' {x | a x} := by
    ext ω
    change (fun v => X v ω) ∈ A ↔ a (fun (i : s) => X i ω)
    rw [congrFun ha (fun v => X v ω)]
    rfl
  have hbSet : {ω | (fun v => X v ω) ∈ B} = (fun ω (i : t) => X i ω) ⁻¹' {x | b x} := by
    ext ω
    change (fun v => X v ω) ∈ B ↔ b (fun (i : t) => X i ω)
    rw [congrFun hb (fun v => X v ω)]
    rfl
  rwa [← haSet, ← hbSet] at h

/-- Each bad event is independent of avoiding any collection whose centers
are farther than twice the trial radius. -/
theorem badSparsification_indep_avoidance {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace P] [MeasurableSingletonClass P] {μ : Measure Ω}
    (seed : V → Option P) (t critical batch limit : ℕ)
    (X : V → Ω → Fin t → P) (hX : iIndepFun X μ) (hMeas : ∀ v, Measurable (X v))
    (v : V) (centers : Finset V)
    (hFar : ∀ w ∈ centers, (↑((2 * t + 2) + (2 * t + 2)) : ℕ∞) < G.edist v w) :
    IndepSet
      {ω | (fun w => X w ω) ∈ badSparsification G label seed t critical batch limit v}
      {ω | ∀ w ∈ centers, (fun u => X u ω) ∉ badSparsification G label seed t critical batch limit w}
      μ := by
  classical
  let ball := closedBall G (2 * t + 2)
  let outside := centers.biUnion ball
  have hDisjoint : Disjoint (ball v) outside := by
    refine Finset.disjoint_left.mpr fun u hu hu' => ?_
    obtain ⟨w, hw, hu''⟩ := Finset.mem_biUnion.mp hu'
    exact Finset.disjoint_left.mp (closedBall_disjoint G (hFar w hw)) hu hu''
  let avoidance : Set (V → Fin t → P) :=
    {x | ∀ w ∈ centers, x ∉ badSparsification G label seed t critical batch limit w}
  have hAvoidance : DependsOn (fun x => x ∈ avoidance) (outside : Set V) := by
    intro x y hxy
    apply propext
    have hLocal w (hw : w ∈ centers) :=
      badSparsification_dependsOn G label seed t critical batch limit w
        (x := x) (y := y) (fun u hu => hxy u (Finset.mem_biUnion.mpr ⟨w, hw, hu⟩))
    exact ⟨fun h w hw => (congrArg Not (hLocal w hw)) ▸ h w hw,
      fun h w hw => (congrArg Not (hLocal w hw)).symm ▸ h w hw⟩
  exact indepSet_of_dependsOn X hX hMeas (ball v) outside hDisjoint
    (badSparsification G label seed t critical batch limit v) avoidance
    (badSparsification_dependsOn G label seed t critical batch limit v) hAvoidance

/-- Small per-vertex failure probabilities yield one sequence of trials that
meets the survivor bound at every vertex. -/
theorem exists_sparse_trials_of_bad_prob {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace P] [MeasurableSingletonClass P] {μ : Measure Ω}
    (seed : V → Option P) (t critical batch limit d : ℕ)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (X : V → Ω → Fin t → P) (hX : iIndepFun X μ) (hMeas : ∀ v, Measurable (X v))
    (x : ℝ) (hx : 0 < x) (hx₁ : x < 1)
    (hSmall : ∀ v,
      μ.real {ω | (fun w => X w ω) ∈ badSparsification G label seed t critical batch limit v} ≤
        x * (1 - x) ^ ((d + 1) ^ ((2 * t + 2) + (2 * t + 2)))) :
    ∃ trials : List (V → P), trials.length = t ∧
      ∀ v, (uncoloredNear G (run G label seed seed trials critical batch) v).card ≤ limit := by
  let := hX.isProbabilityMeasure
  let A (v : V) := {ω | (fun w => X w ω) ∈ badSparsification G label seed t critical batch limit v}
  let r := (2 * t + 2) + (2 * t + 2)
  have hEvent (v : V) : MeasurableSet (A v) :=
    (Set.to_countable (badSparsification G label seed t critical batch limit v)).measurableSet.preimage
      (measurable_pi_lambda (fun ω w => X w ω) hMeas)
  have hIndep (v : V) (s : Finset V) (_ : v ∉ s) (hSep : Disjoint s (closedBall G r v)) :
      IndepSet (A v) (avoidEvents A s) μ := by
    apply badSparsification_indep_avoidance G label seed t critical batch limit X hX hMeas v s
    intro w hw
    exact lt_of_not_ge fun hNear => Finset.disjoint_left.mp hSep hw ((mem_closedBall G).mpr hNear)
  obtain ⟨ω, hGood⟩ := exists_avoid_of_local_lemma A (closedBall G r)
    hEvent ((d + 1) ^ r) (closedBall_card_le G d maxDegree r) x hx hx₁ hSmall hIndep
  exact ⟨List.ofFn (fun i w => X w ω i), List.length_ofFn, fun v => Nat.le_of_not_gt (hGood v)⟩

/-- Independent uniform choices at every vertex and in every round. -/
noncomputable def uniformTrials (V P : Type*) [Fintype V] [Fintype P] [Nonempty P]
    [MeasurableSpace P] (t : ℕ) : Measure (V → Fin t → P) :=
  Measure.pi (fun _ : V => Measure.pi fun _ : Fin t => (PMF.uniformOfFintype P).toMeasure)

/-- A probability bound in terms of the degree and the number of rounds
suffices for the uniform trial process. -/
theorem exists_sparse_trials_of_uniform_bound [Nonempty P]
    [MeasurableSpace P] [MeasurableSingletonClass P]
    (seed : V → Option P) (t critical batch limit d : ℕ)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (hSmall : ∀ v, (uniformTrials V P t).real (badSparsification G label seed t critical batch limit v) ≤
      1 / (4 * (((d + 1 : ℕ) : ℝ) ^ ((2 * t + 2) + (2 * t + 2)) + 1))) :
    ∃ trials : List (V → P), trials.length = t ∧
      ∀ v, (uncoloredNear G (run G label seed seed trials critical batch) v).card ≤ limit := by
  let D := (d + 1) ^ ((2 * t + 2) + (2 * t + 2))
  let x : ℝ := 1 / (2 * ((D : ℝ) + 1))
  have hDen : 0 < 2 * ((D : ℝ) + 1) := by positivity
  have hx : 0 < x := one_div_pos.mpr hDen
  have hx₁ : x < 1 := by
    apply (div_lt_iff₀ hDen).mpr
    have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
    linarith
  have hDx : (D : ℝ) * x ≤ 1 / 2 := by
    rw [show (D : ℝ) * x = D / (2 * ((D : ℝ) + 1)) by
      dsimp only [x]
      rw [mul_one_div]]
    apply (div_le_iff₀ hDen).mpr
    linarith
  have hBernoulli : 1 + (D : ℝ) * (-x) ≤ (1 + (-x)) ^ D :=
    one_add_mul_le_pow (by linarith) D
  have hPow : 1 / 2 ≤ (1 - x) ^ D := by
    rw [sub_eq_add_neg]
    linarith
  have hCoeff : 1 / (4 * ((D : ℝ) + 1)) = x * (1 / 2) := by
    dsimp [x]
    have hD₁ : (D : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hBound : 1 / (4 * ((D : ℝ) + 1)) ≤ x * (1 - x) ^ D :=
    hCoeff.le.trans (mul_le_mul_of_nonneg_left hPow hx.le)
  have hInd : iIndepFun (fun (v : V) (ω : V → Fin t → P) => ω v) (uniformTrials V P t) := by
    exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  apply exists_sparse_trials_of_bad_prob G label (μ := uniformTrials V P t)
    seed t critical batch limit d maxDegree
    (fun v ω => ω v) hInd (fun v => measurable_pi_apply v) x hx hx₁
  intro v
  exact (hSmall v).trans (by simpa only [D, Nat.cast_pow] using hBound)

end MolloyReed.Sparsification
