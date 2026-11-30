import CandidateScreening
import Mathlib.Data.Finset.Max

/-! Moment and tail bounds for adaptively chosen palettes under independent
uniform trials. Each palette can depend on the fixed colors and on earlier
trials in the exposure order. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {V P : Type*} [Fintype V] [Fintype P] [Nonempty P] [DecidableEq P]
variable [LinearOrder V] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- The number of trials lying in their predicted palettes. -/
def adaptiveHits (group : Finset V) (choices : V → (V → P) → Finset P)
    (x : V → P) : ℕ :=
  (group.filter fun v => x v ∈ choices v x).card

omit [Nonempty P] [DecidableEq P] [MeasurableSpace P] [MeasurableSingletonClass P] in
private theorem sum_replace (v : V) (F : (V → P) → ℝ) :
    (∑ x : V → P, ∑ a : P, F (Function.update x v a)) =
      (Fintype.card P : ℝ) * ∑ x : V → P, F x := by
  let step (y : (V → P) × P) := (Function.update y.1 v y.2, y.1 v)
  have hStep : Function.Involutive step := by
    intro y
    rcases y with ⟨x, a⟩
    simp [step, Function.update_idem, Function.update_eq_self]
  let swap : ((V → P) × P) ≃ ((V → P) × P) := hStep.toPerm step
  have h := swap.sum_comp (fun y => F y.1)
  change (∑ y : (V → P) × P, F (Function.update y.1 v y.2)) =
    ∑ y : (V → P) × P, F y.1 at h
  simpa only [Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] using h

omit [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P] in
private theorem sum_choice_weight (choices : Finset P) (z : ℝ) :
    (∑ a : P, if a ∈ choices then z else 1) =
      (Fintype.card P : ℝ) + (z - 1) * choices.card := by
  classical
  have hs : (∑ a : P, if a ∈ choices then z else 1) =
      (∑ a ∈ choices, z) + ∑ a ∈ choicesᶜ, (1 : ℝ) := by
    have hUn : choices ∪ choicesᶜ = Finset.univ := by simp
    rw [← hUn, Finset.sum_union disjoint_compl_right]
    congr 1
    · exact Finset.sum_congr rfl fun _ ha => if_pos ha
    · exact Finset.sum_congr rfl fun _ ha => if_neg (Finset.mem_compl.mp ha)
  rw [hs, Finset.sum_const, Finset.sum_const, Finset.card_compl, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (Finset.card_le_univ choices)]
  ring

omit [MeasurableSpace P] [MeasurableSingletonClass P] in
open Classical in
private theorem sum_screen_weights_le (fixed group : Finset V) (known : V → P)
    (choices : V → (V → P) → Finset P) (apart : Disjoint fixed group)
    (locality : ∀ v ∈ group, ∀ x y, (∀ w ∈ fixed ∪ earlierVertices group v, x w = y w) →
      choices v x = choices v y)
    (z β : ℝ) (hz : 0 ≤ z) (hβ : 0 ≤ β)
    (meanBound : ∀ v ∈ group, ∀ x, x ∈ exposedColors fixed known →
      (Fintype.card P : ℝ) + (z - 1) * (choices v x).card ≤ (Fintype.card P : ℝ) * β) :
    (∑ x : V → P, if x ∈ exposedColors fixed known then z ^ adaptiveHits group choices x else 0) ≤
      β ^ group.card * ∑ x : V → P, (if x ∈ exposedColors fixed known then 1 else 0 : ℝ) := by
  classical
  let A := exposedColors fixed known
  let wt (v : V) (x : V → P) : ℝ := if x v ∈ choices v x then z else 1
  let W (s : Finset V) (x : V → P) : ℝ := if x ∈ A then ∏ v ∈ s, wt v x else 0
  have hProd (s : Finset V) (x : V → P) :
      (∏ v ∈ s, wt v x) = z ^ adaptiveHits s choices x := by
    rw [← Finset.prod_filter]
    simp only [adaptiveHits, Finset.prod_const]
  have hRec (s : Finset V) (hSub : s ⊆ group) :
      (∑ x : V → P, W s x) ≤ β ^ s.card * ∑ x : V → P, (if x ∈ A then 1 else 0 : ℝ) := by
    induction s using Finset.induction_on_max with
    | empty => simp [W]
    | insert v s hMax ih =>
      have hv : v ∈ group := hSub (Finset.mem_insert_self _ _)
      have hvNot : v ∉ s := fun h => (lt_irrefl v) (hMax v h)
      have hOld : s ⊆ group := (Finset.subset_insert v s).trans hSub
      have hvFixed : v ∉ fixed := fun h => Finset.disjoint_left.mp apart h hv
      have hKeep (x : V → P) (a : P) :
          Function.update x v a ∈ A ↔ x ∈ A := by
        change (∀ w ∈ fixed, Function.update x v a w = known w) ↔ ∀ w ∈ fixed, x w = known w
        have hEq (w : V) (hw : w ∈ fixed) : Function.update x v a w = x w := by
          apply Function.update_of_ne
          intro heq
          subst w
          exact hvFixed hw
        exact ⟨fun h w hw => (hEq w hw).symm.trans (h w hw),
          fun h w hw => (hEq w hw).trans (h w hw)⟩
      have hPool (w : V) (hw : w ∈ group) (hwv : w ≤ v) (x : V → P) (a : P) :
          choices w (Function.update x v a) = choices w x := by
        apply locality w hw
        intro u hu
        apply Function.update_of_ne
        intro hEq
        subst u
        rcases Finset.mem_union.mp hu with hFixed | hEarly
        · exact hvFixed hFixed
        · exact (not_lt_of_ge hwv) (Finset.mem_filter.mp hEarly).2
      have hFactor (x : V → P) (a : P) :
          W (insert v s) (Function.update x v a) = W s x * (if a ∈ choices v x then z else 1) := by
        have hWeights : (∏ w ∈ s, wt w (Function.update x v a)) = ∏ w ∈ s, wt w x := by
          apply Finset.prod_congr rfl
          intro w hw
          have hlt := hMax w hw
          simp only [wt, hPool w (hOld hw) hlt.le x a, Function.update_of_ne hlt.ne]
        by_cases hx : x ∈ A
        · simp only [W, if_pos hx, if_pos ((hKeep x a).mpr hx),
            Finset.prod_insert hvNot, hWeights, wt, Function.update_self, hPool v hv le_rfl x a, mul_comm]
        · simp only [W, if_neg hx, if_neg (fun h => hx ((hKeep x a).mp h)), zero_mul]
      have hMean (x : V → P) : (∑ a : P, W (insert v s) (Function.update x v a)) ≤
          (Fintype.card P : ℝ) * β * W s x := by
        simp only [hFactor, ← Finset.mul_sum, sum_choice_weight]
        by_cases hx : x ∈ A
        · rw [mul_comm ((Fintype.card P : ℝ) * β)]
          exact mul_le_mul_of_nonneg_left (meanBound v hv x hx) (by simp [W, hx, wt]; positivity)
        · simp [W, hx]
      have hPos : 0 < (Fintype.card P : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card P)
      have hNext : (∑ x : V → P, W (insert v s) x) ≤ β * ∑ x : V → P, W s x := by
        apply (mul_le_mul_iff_right₀ hPos).mp
        rw [← sum_replace v, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => hMean x
      rw [Finset.card_insert_of_notMem hvNot, pow_succ', mul_assoc]
      exact hNext.trans (mul_le_mul_of_nonneg_left (ih hOld) hβ)
  simpa only [W, hProd] using hRec group (fun _ hx => hx)

omit [DecidableEq P] in
open Classical in
private theorem measureReal_uniform_eq_sum (E : Set (V → P)) :
    (Occupancy.uniformRows V P).real E =
      (1 / (Fintype.card P : ℝ)) ^ Fintype.card V * ∑ x : V → P, (if x ∈ E then 1 else 0 : ℝ) := by
  let m := Occupancy.uniformRows V P
  let fiber := (Finset.univ : Finset (V → P)).filter fun x => x ∈ E
  have hUnion : E = ⋃ x ∈ fiber, ({x} : Set (V → P)) := by
    ext x
    simp [fiber]
  have hPair : (fiber : Set (V → P)).PairwiseDisjoint (fun x => ({x} : Set (V → P))) := by
    intro x _ y _ hne
    exact Set.disjoint_singleton.mpr hne
  have hMass (x : V → P) : m.real {x} = (1 / (Fintype.card P : ℝ)) ^ Fintype.card V := by
    change (Measure.pi (fun _ : V => (PMF.uniformOfFintype P).toMeasure)).real {x} = _
    rw [Measure.real, Measure.pi_singleton]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
    simp [one_div]
  have hSum : m.real E = ∑ x ∈ fiber, m.real {x} := by
    rw [hUnion, measureReal_biUnion_finset hPair (fun _ _ => measurableSet_singleton _)]
  change m.real E = _
  rw [hSum]
  simp_rw [hMass]
  rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  exact mul_comm _ _

private theorem measureReal_adaptive_tail_le (fixed group : Finset V) (known : V → P)
    (choices : V → (V → P) → Finset P) (apart : Disjoint fixed group)
    (locality : ∀ v ∈ group, ∀ x y, (∀ w ∈ fixed ∪ earlierVertices group v, x w = y w) →
      choices v x = choices v y)
    (z β cut : ℝ) (hz : 0 ≤ z) (hβ : 0 ≤ β) (hCut : 0 < cut)
    (meanBound : ∀ v ∈ group, ∀ x, x ∈ exposedColors fixed known →
      (Fintype.card P : ℝ) + (z - 1) * (choices v x).card ≤ (Fintype.card P : ℝ) * β)
    (E : Set (V → P)) (weight : ∀ x ∈ E, cut ≤ z ^ adaptiveHits group choices x) :
    (Occupancy.uniformRows V P).real (exposedColors fixed known ∩ E) ≤
      (Occupancy.uniformRows V P).real (exposedColors fixed known) * (β ^ group.card / cut) := by
  classical
  have hSum : cut * (∑ x : V → P, @ite ℝ (x ∈ exposedColors fixed known ∩ E)
        (Classical.propDecidable _) 1 0) ≤
      ∑ x : V → P, (if x ∈ exposedColors fixed known then z ^ adaptiveHits group choices x else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hAE : x ∈ exposedColors fixed known ∩ E
    · simpa only [if_pos hAE, if_pos hAE.1, mul_one] using weight x hAE.2
    · simp only [if_neg hAE, mul_zero]
      split <;> positivity
  have hMoment := sum_screen_weights_le fixed group known choices apart locality z β hz hβ meanBound
  have hResult := hSum.trans hMoment
  rw [measureReal_uniform_eq_sum, measureReal_uniform_eq_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hCut).mpr (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hResult)

/-- A lower bound on the fraction of admissible colors at each reveal
controls the probability of too few hits. -/
theorem measureReal_adaptive_few_le (fixed group : Finset V) (known : V → P)
    (choices : V → (V → P) → Finset P) (apart : Disjoint fixed group)
    (locality : ∀ v ∈ group, ∀ x y, (∀ w ∈ fixed ∪ earlierVertices group v, x w = y w) →
      choices v x = choices v y)
    (α : ℝ) (hα : α ≤ 1) (k : ℕ)
    (cardBound : ∀ v ∈ group, ∀ x, x ∈ exposedColors fixed known →
      α * Fintype.card P ≤ (choices v x).card) :
    (Occupancy.uniformRows V P).real
      (exposedColors fixed known ∩ {x | adaptiveHits group choices x ≤ k}) ≤
      (Occupancy.uniformRows V P).real (exposedColors fixed known) *
        ((1 - α / 2) ^ group.card / (1 / 2 : ℝ) ^ k) := by
  apply measureReal_adaptive_tail_le fixed group known choices apart locality
    (1 / 2) (1 - α / 2) ((1 / 2 : ℝ) ^ k) (by norm_num) (by linarith) (by positivity)
  · intro v hv x hx
    have h := cardBound v hv x hx
    linarith
  · intro x hx
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hx

/-- An upper bound on the fraction of marked colors at each reveal
controls the probability of too many hits. -/
theorem measureReal_adaptive_many_le (fixed group : Finset V) (known : V → P)
    (choices : V → (V → P) → Finset P) (apart : Disjoint fixed group)
    (locality : ∀ v ∈ group, ∀ x y, (∀ w ∈ fixed ∪ earlierVertices group v, x w = y w) →
      choices v x = choices v y)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ)
    (cardBound : ∀ v ∈ group, ∀ x, x ∈ exposedColors fixed known →
      ((choices v x).card : ℝ) ≤ ρ * Fintype.card P) :
    (Occupancy.uniformRows V P).real
      (exposedColors fixed known ∩ {x | k ≤ adaptiveHits group choices x}) ≤
      (Occupancy.uniformRows V P).real (exposedColors fixed known) * ((1 + ρ) ^ group.card / (2 : ℝ) ^ k) := by
  apply measureReal_adaptive_tail_le fixed group known choices apart locality
    2 (1 + ρ) ((2 : ℝ) ^ k) (by norm_num) (by positivity) (by positivity)
  · intro v hv x hx
    have h := cardBound v hv x hx
    linarith
  · intro x hx
    exact pow_le_pow_right₀ (by norm_num) hx

omit [DecidableEq P] in
private theorem measureReal_exposed_inter_fill (past : Finset V) (known : V → P) (E : Set (V → P)) :
    (Occupancy.uniformRows V P).real (exposedColors past known ∩ E) =
      (Occupancy.uniformRows V P).real (exposedColors past known) *
        (Occupancy.uniformRows V P).real (fillTrials past known ⁻¹' E) := by
  let μ := Occupancy.uniformRows V P
  let A := exposedColors past known
  let B := fillTrials past known ⁻¹' E
  let X (i : V) (x : V → P) := x i
  have hX : iIndepFun X μ := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hDependentA : DependsOn (fun x => x ∈ A) (past : Set V) := by
    intro x y hxy
    apply propext
    exact ⟨fun hx w hw => (hxy w hw).symm.trans (hx w hw),
      fun hy w hw => (hxy w hw).trans (hy w hw)⟩
  have hDependentB : DependsOn (fun x => x ∈ B) ((pastᶜ : Finset V) : Set V) := by
    intro x y hxy
    have hFill : fillTrials past known x = fillTrials past known y := by
      funext w
      by_cases hw : w ∈ past
      · simp [fillTrials, hw]
      · simpa only [fillTrials, if_neg hw] using hxy w (Finset.mem_compl.mpr hw)
    change (fillTrials past known x ∈ E) = (fillTrials past known y ∈ E)
    rw [hFill]
  have hInd : IndepSet A B μ :=
    indepSet_of_dependsOn X hX (fun i => measurable_pi_apply i)
      past pastᶜ disjoint_compl_right A B hDependentA hDependentB
  have hSame : A ∩ E = A ∩ B := by
    ext x
    change (x ∈ A ∧ x ∈ E) ↔ (x ∈ A ∧ fillTrials past known x ∈ E)
    have hFill (hx : x ∈ A) : fillTrials past known x = x := by
      funext w
      by_cases hw : w ∈ past
      · exact (if_pos hw).trans (hx w hw).symm
      · exact if_neg hw
    exact ⟨fun ⟨hx, he⟩ => ⟨hx, by simpa only [hFill hx] using he⟩,
      fun ⟨hx, he⟩ => ⟨hx, by simpa only [hFill hx] using he⟩⟩
  change μ.real (A ∩ E) = μ.real A * μ.real B
  rw [hSame]
  simp only [Measure.real, hInd.measure_inter_eq_mul, ENNReal.toReal_mul]

omit [DecidableEq P] in
/-- Integrate a uniform bound on the unseen trials over all qualifying
values of the exposed trials. -/
theorem measureReal_inter_le_of_exposure (past : Finset V) (good E : Set (V → P)) (q : ℝ)
    (locality : DependsOn (fun x => x ∈ good) (past : Set V))
    (outsideBound : ∀ known ∈ good,
      (Occupancy.uniformRows V P).real (fillTrials past known ⁻¹' E) ≤ q) :
    (Occupancy.uniformRows V P).real (good ∩ E) ≤ (Occupancy.uniformRows V P).real good * q := by
  classical
  let μ := Occupancy.uniformRows V P
  let Values := past → P
  let extend (a : Values) (v : V) : P :=
    if h : v ∈ past then a ⟨v, h⟩ else Classical.choice ‹Nonempty P›
  let cell (a : Values) := exposedColors past (extend a)
  let qualifying : Finset Values := Finset.univ.filter fun a => extend a ∈ good
  have hEval (a : Values) (v : past) : extend a v = a v := dif_pos v.property
  have hGood : good = ⋃ a ∈ qualifying, cell a := by
    ext x
    constructor
    · intro hx
      let a : Values := fun v => x v
      have ha : x ∈ cell a := fun w hw => (hEval a ⟨w, hw⟩).symm
      have hMember : extend a ∈ good := Eq.mp (locality ha) hx
      exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMember⟩, ha⟩⟩
    · intro hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hQ, hCell⟩ := Set.mem_iUnion.mp ha
      exact Eq.mp (locality hCell).symm (Finset.mem_filter.mp hQ).2
  have hPair : (qualifying : Set Values).PairwiseDisjoint cell := by
    intro a _ b _ hne
    refine Set.disjoint_left.mpr fun x hA hB => hne ?_
    funext v
    exact (hEval a v).symm.trans (((hA v v.property).symm.trans (hB v v.property)).trans (hEval b v))
  have hEvent : good ∩ E = ⋃ a ∈ qualifying, cell a ∩ E := by
    rw [hGood]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_and_right]
  have hPairEvent : (qualifying : Set Values).PairwiseDisjoint (fun a => cell a ∩ E) :=
    fun _ ha _ hb hne => (hPair ha hb hne).mono Set.inter_subset_left Set.inter_subset_left
  change μ.real (good ∩ E) ≤ μ.real good * q
  rw [hEvent, hGood,
    measureReal_biUnion_finset hPairEvent (fun _ _ => (Set.to_countable _).measurableSet),
    measureReal_biUnion_finset hPair (fun _ _ => (Set.to_countable _).measurableSet), Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  change μ.real (exposedColors past (extend a) ∩ E) ≤ μ.real (cell a) * q
  rw [measureReal_exposed_inter_fill]
  exact mul_le_mul_of_nonneg_left (outsideBound _ (Finset.mem_filter.mp ha).2) measureReal_nonneg

open SimpleGraph in
/-- Probability that a waiting group produces too few fresh candidates
after accounting for later repetitions. -/
theorem measureReal_too_few_screenable_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (label : V → V → Fin (d + 1)) (seed c : V → Option (Fin (d + 1)))
    (fixed group : Finset V) (known : V → Fin (d + 1)) (critical knownBudget m kFresh kRepeat : ℕ)
    (apart : Disjoint fixed group) (α ρ : ℝ) (hα : α ≤ 1) (hρ : 0 ≤ ρ)
    (positiveBudget : 0 < knownBudget) (lower reserve cap : ℕ)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (available : ∀ v ∈ group, reserve ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (saturated : ∀ v ∈ group, ((G.neighborFinset v).filter
      fun u => critical ≤ (newRejects G label seed c u).card).card ≤ cap)
    (slack : lower + 2 * fixed.card + cap + 2 * group.card ≤ reserve)
    (freshRate : α * (d + 1 : ℝ) ≤ lower) (repeatRate : 2 * (group.card : ℝ) ≤ ρ * (d + 1 : ℝ))
    (enough : m + 2 * kRepeat ≤ kFresh + 1) :
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known ∩
      {x | (group.filter fun v => x v ∈ freshChoices G label seed c fixed group x critical knownBudget v).card <
        m + 2 * (group.filter fun v => x v ∈ repeatedChoices G label group x v).card}) ≤
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known) *
        ((1 - α / 2) ^ group.card / (1 / 2 : ℝ) ^ kFresh + (1 + ρ) ^ group.card / (2 : ℝ) ^ kRepeat) := by
  let fresh (v : V) (x : V → Fin (d + 1)) := freshChoices G label seed c fixed group x critical knownBudget v
  let repeated (v : V) (x : V → Fin (d + 1)) := repeatedChoices G label group x v
  let μ := Occupancy.uniformRows V (Fin (d + 1))
  let A := exposedColors fixed known
  let F : Set (V → Fin (d + 1)) := {x | adaptiveHits group fresh x ≤ kFresh}
  let R : Set (V → Fin (d + 1)) := {x | kRepeat ≤ adaptiveHits group repeated x}
  have hF : μ.real (A ∩ F) ≤ μ.real A * ((1 - α / 2) ^ group.card / (1 / 2 : ℝ) ^ kFresh) := by
    refine measureReal_adaptive_few_le fixed group known fresh apart ?_ α hα kFresh ?_
    · exact fun v _ x y => freshChoices_congr G label seed c fixed group x y critical knownBudget v
    · intro v hv x _
      have hCard := freshChoices_card_ge_of_caps G label seed c fixed group x critical knownBudget
        v lower reserve cap positiveBudget uniqueLabel (available v hv) (saturated v hv) slack
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact freshRate.trans (by exact_mod_cast hCard)
  have hR : μ.real (A ∩ R) ≤ μ.real A * ((1 + ρ) ^ group.card / (2 : ℝ) ^ kRepeat) := by
    refine measureReal_adaptive_many_le fixed group known repeated apart ?_ ρ hρ kRepeat ?_
    · exact fun v _ x y h => repeatedChoices_congr G label group x y v
        (fun u hu => h u (Finset.mem_union_right _ hu))
    · intro v _ x _
      have hPrior : (earlierVertices group v).card ≤ group.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hCard := (repeatedChoices_card_le G label group x v).trans (Nat.mul_le_mul_left _ hPrior)
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact (by exact_mod_cast hCard : ((repeated v x).card : ℝ) ≤ 2 * group.card).trans repeatRate
  have hSub : (A ∩ {x | adaptiveHits group fresh x < m + 2 * adaptiveHits group repeated x}) ⊆
      (A ∩ F) ∪ (A ∩ R) := by
    rintro x ⟨hA, hx⟩
    by_cases hFew : x ∈ F
    · exact Or.inl ⟨hA, hFew⟩
    · by_cases hMany : x ∈ R
      · exact Or.inr ⟨hA, hMany⟩
      · exfalso
        change ¬ adaptiveHits group fresh x ≤ kFresh at hFew
        change ¬ kRepeat ≤ adaptiveHits group repeated x at hMany
        change adaptiveHits group fresh x < m + 2 * adaptiveHits group repeated x at hx
        omega
  exact (measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hF hR).trans_eq (by rw [mul_add])))

omit [Fintype V] [Fintype P] [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P] in
private theorem adaptiveHits_congr (fixed group : Finset V)
    (choices : V → (V → P) → Finset P)
    (locality : ∀ v ∈ group, ∀ x y, (∀ w ∈ fixed ∪ earlierVertices group v, x w = y w) →
      choices v x = choices v y)
    (x y : V → P) (agree : ∀ w ∈ fixed ∪ group, x w = y w) :
    adaptiveHits group choices x = adaptiveHits group choices y := by
  unfold adaptiveHits
  congr 1
  ext v
  by_cases hv : v ∈ group
  · have hEq := locality v hv x y (fun w hw =>
      agree w (Finset.union_subset_union (fun _ h => h) (Finset.filter_subset _ _) hw))
    simp [hv, hEq, agree v (Finset.mem_union_right _ hv)]
  · simp [hv]

open SimpleGraph in
/-- With the listed bounds on the current reserve and saturated neighbors,
the survival probability of a prescribed waiting group is controlled even
after fixing another set of trial colors in that round. -/
theorem measureReal_waiting_group_uncolored_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (label : V → V → Fin (d + 1)) (seed c : V → Option (Fin (d + 1)))
    (fixed group : Finset V) (known : V → Fin (d + 1)) (critical knownBudget batch m kFresh kRepeat : ℕ)
    (apart : Disjoint fixed group) (α ρ : ℝ) (hα : α ≤ 1) (hρ : 0 ≤ ρ)
    (positiveBudget : 0 < knownBudget) (budget : knownBudget + 10 ≤ batch + 1)
    (lower reserve cap : ℕ) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (uncolored : ∀ v ∈ group, c v = none)
    (available : ∀ v ∈ group, reserve ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (saturated : ∀ v ∈ group, ((G.neighborFinset v).filter
      fun u => critical ≤ (newRejects G label seed c u).card).card ≤ cap)
    (slack : lower + 2 * fixed.card + cap + 2 * group.card ≤ reserve)
    (freshRate : α * (d + 1 : ℝ) ≤ lower) (repeatRate : 2 * (group.card : ℝ) ≤ ρ * (d + 1 : ℝ))
    (enough : m + 2 * kRepeat ≤ kFresh + 1) :
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known ∩
      {x | ∀ v ∈ group, round G label seed c x critical batch v = none}) ≤
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known) *
      ((1 - α / 2) ^ group.card / (1 / 2 : ℝ) ^ kFresh +
        (1 + ρ) ^ group.card / (2 : ℝ) ^ kRepeat + 2 * (49 / 50 : ℝ) ^ m) := by
  let μ := Occupancy.uniformRows V (Fin (d + 1))
  let A := exposedColors fixed known
  let fresh (v : V) (x : V → Fin (d + 1)) := freshChoices G label seed c fixed group x critical knownBudget v
  let repeated (v : V) (x : V → Fin (d + 1)) := repeatedChoices G label group x v
  let good : Set (V → Fin (d + 1)) :=
    {x | x ∈ A ∧ m + 2 * adaptiveHits group repeated x ≤ adaptiveHits group fresh x}
  let bad : Set (V → Fin (d + 1)) :=
    {x | x ∈ A ∧ adaptiveHits group fresh x < m + 2 * adaptiveHits group repeated x}
  let E : Set (V → Fin (d + 1)) := {x | ∀ v ∈ group, round G label seed c x critical batch v = none}
  let q : ℝ := 2 * (49 / 50 : ℝ) ^ m
  have hBad := measureReal_too_few_screenable_le G d label seed c fixed group known critical knownBudget
    m kFresh kRepeat apart α ρ hα hρ positiveBudget lower reserve cap uniqueLabel available saturated
    slack freshRate repeatRate enough
  have hLocal : DependsOn (fun x => x ∈ good) ((fixed ∪ group : Finset V) : Set V) := by
    intro x y hAgree
    have hA : (x ∈ A) = (y ∈ A) := by
      apply propext
      exact ⟨fun hx w hw => (hAgree w (Finset.mem_union_left _ hw)).symm.trans (hx w hw),
        fun hy w hw => (hAgree w (Finset.mem_union_left _ hw)).trans (hy w hw)⟩
    have hFresh := adaptiveHits_congr fixed group fresh
      (fun v _ a b => freshChoices_congr G label seed c fixed group a b critical knownBudget v)
      x y hAgree
    have hRepeated := adaptiveHits_congr fixed group repeated
      (fun v _ a b h => repeatedChoices_congr G label group a b v
        (fun w hw => h w (Finset.mem_union_right _ hw))) x y hAgree
    change (x ∈ A ∧ m + 2 * adaptiveHits group repeated x ≤ adaptiveHits group fresh x) =
      (y ∈ A ∧ m + 2 * adaptiveHits group repeated y ≤ adaptiveHits group fresh y)
    rw [hA, hFresh, hRepeated]
  have hGood : μ.real (good ∩ E) ≤ μ.real good * q := by
    refine measureReal_inter_le_of_exposure (fixed ∪ group) good E q hLocal ?_
    intro x hx
    have hFresh : m + 2 * adaptiveHits group repeated x ≤ adaptiveHits group fresh x := hx.2
    have hLoss := repeatCounts_le_twice_repetitionTrials G label group x uniqueLabel
    have hEnough : m + repeatCount group (some ∘ x) +
        repeatCount group (fun v => trialTarget G label v (x v)) ≤
        (group.filter fun v => x v ∈ freshChoices G label seed c fixed group x critical knownBudget v).card := by
      change _ ≤ adaptiveHits group fresh x
      change _ ≤ 2 * adaptiveHits group repeated x at hLoss
      omega
    exact measureReal_all_group_remain_uncolored_le_of_fresh G d label seed c fixed group x
      critical knownBudget batch m uncolored budget maxDegree uniqueLabel hEnough
  have hSub : A ∩ E ⊆ bad ∪ (good ∩ E) := by
    rintro x ⟨hFixed, he⟩
    by_cases h : m + 2 * adaptiveHits group repeated x ≤ adaptiveHits group fresh x
    · exact Or.inr ⟨⟨hFixed, h⟩, he⟩
    · exact Or.inl ⟨hFixed, lt_of_not_ge h⟩
  have hGoodA : μ.real good ≤ μ.real A := measureReal_mono
    (fun _ (h : _ ∈ good) => h.1) (measure_ne_top _ _)
  calc
    μ.real (A ∩ E) ≤ μ.real (bad ∪ (good ∩ E)) := measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ μ.real bad + μ.real (good ∩ E) := measureReal_union_le _ _
    _ ≤ μ.real A * ((1 - α / 2) ^ group.card / (1 / 2 : ℝ) ^ kFresh +
          (1 + ρ) ^ group.card / (2 : ℝ) ^ kRepeat) + μ.real A * q :=
      add_le_add hBad (hGood.trans (mul_le_mul_of_nonneg_right hGoodA (by positivity)))
    _ = _ := by
      dsimp only [q, A, μ]
      ring

end MolloyReed.Sparsification
