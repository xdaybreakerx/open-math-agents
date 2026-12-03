import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Logic.Function.DependsOn
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The Lovász Local Lemma for a finite family of measurable
events, with independence stated against joint avoidance of nonneighbors. -/

namespace MolloyReed

open MeasureTheory ProbabilityTheory

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Outcomes outside every event indexed by `s`. -/
def avoidEvents (A : ι → Set Ω) (s : Finset ι) : Set Ω :=
  {ω | ∀ i ∈ s, ω ∉ A i}

omit [MeasurableSpace Ω] in
private theorem avoid_insert [DecidableEq ι] (A : ι → Set Ω) (s : Finset ι) (i : ι) :
    avoidEvents A (insert i s) = avoidEvents A s \ A i := by
  ext ω
  simp only [avoidEvents, Set.mem_ofPred_eq, Set.mem_sdiff, Finset.mem_insert]
  constructor
  · exact fun h => ⟨fun j hj => h j (Or.inr hj), h i (Or.inl rfl)⟩
  · rintro ⟨hs, hi⟩ j (rfl | hj)
    · exact hi
    · exact hs j hj

private theorem avoid_insert_lower [DecidableEq ι] (A : ι → Set Ω) (s : Finset ι) (i : ι)
    (hmeas : MeasurableSet (A i)) (x : ℝ)
    (h : μ.real (A i ∩ avoidEvents A s) ≤ x * μ.real (avoidEvents A s)) :
    (1 - x) * μ.real (avoidEvents A s) ≤ μ.real (avoidEvents A (insert i s)) := by
  rw [avoid_insert]
  have hSplit := measureReal_inter_add_sdiff (μ := μ) (s := avoidEvents A s) hmeas
  rw [Set.inter_comm] at hSplit
  rw [sub_mul, one_mul]
  linarith

private theorem avoid_union_lower [DecidableEq ι] (A : ι → Set Ω) (s t : Finset ι)
    (hDisjoint : Disjoint s t) (hmeas : ∀ i, MeasurableSet (A i)) (x : ι → ℝ) (hx : ∀ i, x i ≤ 1)
    (hBound : ∀ u ⊂ s ∪ t, ∀ i, i ∉ u →
      μ.real (A i ∩ avoidEvents A u) ≤ x i * μ.real (avoidEvents A u)) :
    (∏ i ∈ t, (1 - x i)) * μ.real (avoidEvents A s) ≤ μ.real (avoidEvents A (s ∪ t)) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    obtain ⟨his, hDisjoint'⟩ := Finset.disjoint_insert_right.mp hDisjoint
    have hiUnion : i ∉ s ∪ t := by simp [his, hi]
    rw [Finset.union_insert] at hBound ⊢
    have hStrict := Finset.ssubset_insert hiUnion
    have hSmaller := ih hDisjoint' (fun u hu => hBound u (hu.trans hStrict))
    have hStep := avoid_insert_lower A (s ∪ t) i (hmeas i) (x i)
      (hBound (s ∪ t) hStrict i hiUnion)
    rw [Finset.prod_insert hi, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hSmaller (sub_nonneg.mpr (hx i))).trans hStep

/-- The simultaneous avoidance event has positive probability under the asymmetric local lemma. -/
theorem measureReal_avoidEvents_pos_of_asymmetric_local_lemma [Fintype ι]
    (A : ι → Set Ω) (neighbors : ι → Finset ι)
    (hmeas : ∀ i, MeasurableSet (A i))
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hx₁ : ∀ i, x i < 1)
    (hSmall : ∀ i, μ.real (A i) ≤ x i * ∏ j ∈ neighbors i, (1 - x j))
    (hIndep : ∀ i s, i ∉ s → Disjoint s (neighbors i) → IndepSet (A i) (avoidEvents A s) μ) :
    0 < μ.real (avoidEvents A Finset.univ) := by
  classical
  have hBase (i : ι) : 0 < 1 - x i := sub_pos.mpr (hx₁ i)
  have hBound (s : Finset ι) (i : ι) (hi : i ∉ s) :
      μ.real (A i ∩ avoidEvents A s) ≤ x i * μ.real (avoidEvents A s) := by
    induction s using Finset.strongInductionOn generalizing i with
    | _ s ih =>
      let far := s \ neighbors i
      let near := s ∩ neighbors i
      have hUnion : far ∪ near = s := Finset.sdiff_union_inter _ _
      have hSep : Disjoint far near := Finset.disjoint_sdiff_inter _ _
      have hStep := avoid_union_lower A far near hSep hmeas x (fun j => (hx₁ j).le)
        (fun u hu j hj => ih u (hUnion ▸ hu) j hj)
      rw [hUnion] at hStep
      have hProd : (∏ j ∈ neighbors i, (1 - x j)) ≤ ∏ j ∈ near, (1 - x j) :=
        Finset.prod_le_prod_of_subset_of_le_one Finset.inter_subset_right
          (fun j _ => (hBase j).le) (fun j _ _ => sub_le_self _ (hx j))
      have hSub : far ⊆ s := Finset.sdiff_subset
      have hInter : μ.real (A i ∩ avoidEvents A far) = μ.real (A i) * μ.real (avoidEvents A far) := by
        simp only [Measure.real,
          (hIndep i far (fun h => hi (hSub h)) Finset.sdiff_disjoint).measure_inter_eq_mul,
          ENNReal.toReal_mul]
      calc
        μ.real (A i ∩ avoidEvents A s) ≤ μ.real (A i ∩ avoidEvents A far) :=
          measureReal_mono (Set.inter_subset_inter_right _ (fun _ h j hj => h j (hSub hj)))
        _ = μ.real (A i) * μ.real (avoidEvents A far) := hInter
        _ ≤ (x i * (∏ j ∈ near, (1 - x j))) * μ.real (avoidEvents A far) :=
          mul_le_mul_of_nonneg_right ((hSmall i).trans (mul_le_mul_of_nonneg_left hProd (hx i)))
            measureReal_nonneg
        _ ≤ x i * μ.real (avoidEvents A s) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hStep (hx i)
  have hAll := avoid_union_lower (μ := μ) A ∅ Finset.univ (by simp)
    hmeas x (fun j => (hx₁ j).le) (fun u _ => hBound u)
  rw [Finset.empty_union] at hAll
  exact (mul_pos (Finset.prod_pos fun i _ => hBase i) (by simp [avoidEvents, Measure.real])).trans_le hAll

/-- The symmetric local lemma gives positive simultaneous avoidance probability. -/
theorem measureReal_avoidEvents_pos_of_local_lemma [Fintype ι]
    (A : ι → Set Ω) (neighbors : ι → Finset ι)
    (hmeas : ∀ i, MeasurableSet (A i)) (D : ℕ) (hDegree : ∀ i, (neighbors i).card ≤ D)
    (x : ℝ) (hx : 0 < x) (hx₁ : x < 1)
    (hSmall : ∀ i, μ.real (A i) ≤ x * (1 - x) ^ D)
    (hIndep : ∀ i s, i ∉ s → Disjoint s (neighbors i) → IndepSet (A i) (avoidEvents A s) μ) :
    0 < μ.real (avoidEvents A Finset.univ) := by
  refine measureReal_avoidEvents_pos_of_asymmetric_local_lemma A neighbors hmeas
    (fun _ => x) (fun _ => hx.le) (fun _ => hx₁) (fun i => ?_) hIndep
  rw [Finset.prod_const]
  exact (hSmall i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by linarith) (sub_le_self _ hx.le) (hDegree i)) hx.le)

/-- The symmetric finite local lemma with the standard bound
`x * (1 - x)^D` on the probability of each event. -/
theorem exists_avoid_of_local_lemma [Fintype ι] (A : ι → Set Ω) (neighbors : ι → Finset ι)
    (hmeas : ∀ i, MeasurableSet (A i)) (D : ℕ) (hDegree : ∀ i, (neighbors i).card ≤ D)
    (x : ℝ) (hx : 0 < x) (hx₁ : x < 1)
    (hSmall : ∀ i, μ.real (A i) ≤ x * (1 - x) ^ D)
    (hIndep : ∀ i s, i ∉ s → Disjoint s (neighbors i) → IndepSet (A i) (avoidEvents A s) μ) :
    ∃ ω, ∀ i, ω ∉ A i := by
  classical
  have hPos := measureReal_avoidEvents_pos_of_local_lemma A neighbors hmeas D hDegree x hx hx₁
    hSmall hIndep
  obtain ⟨ω, hω⟩ := nonempty_of_measureReal_ne_zero hPos.ne'
  exact ⟨ω, fun i => hω i (Finset.mem_univ i)⟩

/-- A uniform event bound sufficient for the symmetric local lemma. -/
theorem localLemma_parameter (D : ℕ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ 1 / (4 * ((D : ℝ) + 1)) ≤ a * (1 - a) ^ D := by
  let a : ℝ := 1 / (2 * ((D : ℝ) + 1))
  have hDen : 0 < 2 * ((D : ℝ) + 1) := by positivity
  have ha : 0 < a := one_div_pos.mpr hDen
  have ha₁ : a < 1 := by
    apply (div_lt_iff₀ hDen).mpr
    linarith [Nat.cast_nonneg (α := ℝ) D]
  have hDa : (D : ℝ) * a ≤ 1 / 2 := by
    dsimp only [a]
    rw [mul_one_div]
    apply (div_le_iff₀ hDen).mpr
    linarith
  have hBern : 1 + (D : ℝ) * (-a) ≤ (1 + (-a)) ^ D := one_add_mul_le_pow (by linarith) D
  have hPow : 1 / 2 ≤ (1 - a) ^ D := by rw [sub_eq_add_neg]; linarith
  have hCoeff : 1 / (4 * ((D : ℝ) + 1)) = a * (1 / 2) := by
    dsimp [a]
    have hD : (D : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  exact ⟨a, ha, ha₁, hCoeff.le.trans (mul_le_mul_of_nonneg_left hPow ha.le)⟩

/-- Events depending on disjoint sets of coordinates of a finite product are independent. -/
theorem indepSet_pi_of_dependsOn {I : Type*} [Fintype I] {T : I → Type*} [∀ i, Finite (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
    (ν : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (ν i)] (s t : Finset I) (sep : Disjoint s t)
    (A B : Set (∀ i, T i)) (hA : DependsOn (fun x => x ∈ A) (s : Set I))
    (hB : DependsOn (fun x => x ∈ B) (t : Set I)) : IndepSet A B (Measure.pi ν) := by
  obtain ⟨a, ha⟩ := dependsOn_iff_exists_comp.mp hA
  obtain ⟨b, hb⟩ := dependsOn_iff_exists_comp.mp hB
  let read (i : I) (x : ∀ j, T j) := x i
  have hRead : iIndepFun read (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hMeas (u : Finset I) : Measurable (fun (x : ∀ i, T i) (j : u) => x j) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)
  have h := (indepFun_iff_indepSet_preimage (hMeas s) (hMeas t)).mp
    (hRead.indepFun_finset s t sep (fun i => measurable_pi_apply i)) {x | a x} {x | b x}
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  have hLeft : A = (fun (z : ∀ i, T i) (j : s) => z j) ⁻¹' {x | a x} := by
    ext z
    exact Iff.of_eq (congrFun ha z)
  have hRight : B = (fun (z : ∀ i, T i) (j : t) => z j) ⁻¹' {x | b x} := by
    ext z
    exact Iff.of_eq (congrFun hb z)
  rwa [← hLeft, ← hRight] at h

/-- Choose an outcome in an almost-sure set that simultaneously avoids local
events in a finite product. Only overlaps of the relevant coordinates count
toward the dependency bound. -/
theorem exists_avoid_pi_of_asymmetric_local_lemma {I : Type*} [Fintype I] {T : I → Type*} [∀ i, Finite (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] [Fintype ι]
    (ν : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (ν i)]
    (A : ι → Set (∀ i, T i)) (groups : ι → Finset I) (neighbors : ι → Finset ι)
    (hLocal : ∀ i, DependsOn (fun x => x ∈ A i) (groups i : Set I))
    (hSep : ∀ i j, i ≠ j → j ∉ neighbors i → Disjoint (groups i) (groups j))
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hx₁ : ∀ i, x i < 1)
    (hSmall : ∀ i, (Measure.pi ν).real (A i) ≤ x i * ∏ j ∈ neighbors i, (1 - x j))
    (valid : (∀ i, T i) → Prop) (hValid : ∀ᵐ ω ∂Measure.pi ν, valid ω) :
    ∃ ω, valid ω ∧ ∀ i, ω ∉ A i := by
  classical
  have hIndep (i : ι) (s : Finset ι) (hi : i ∉ s) (hs : Disjoint s (neighbors i)) :
      IndepSet (A i) (avoidEvents A s) (Measure.pi ν) := by
    let region := s.biUnion groups
    have hApart : Disjoint (groups i) region := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hRegion
      obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hRegion
      have hNe : i ≠ k := fun e => hi (e ▸ hk)
      exact Finset.disjoint_left.mp (hSep i k hNe (Finset.disjoint_left.mp hs hk)) hj hjk
    have hAvoid : DependsOn (fun z => z ∈ avoidEvents A s) (region : Set I) := by
      intro z z' agree
      have hEq k (hk : k ∈ s) : (z ∈ A k) = (z' ∈ A k) :=
        hLocal k (fun j hj => agree j (Finset.mem_biUnion.mpr ⟨k, hk, hj⟩))
      apply propext
      exact ⟨fun h k hk => Eq.mp (congrArg Not (hEq k hk)) (h k hk),
        fun h k hk => Eq.mp (congrArg Not (hEq k hk)).symm (h k hk)⟩
    exact indepSet_pi_of_dependsOn ν _ region hApart _ _ (hLocal i) hAvoid
  let good := avoidEvents A Finset.univ
  have hPos : 0 < (Measure.pi ν).real good :=
    measureReal_avoidEvents_pos_of_asymmetric_local_lemma A neighbors
      (fun i => (Set.to_countable _).measurableSet) x hx hx₁ hSmall hIndep
  by_contra! hNone
  have hNull : Measure.pi ν good = 0 := by
    apply measure_mono_null _ (ae_iff.mp hValid)
    intro ω hω hV
    obtain ⟨i, hi⟩ := hNone ω hV
    exact hω i (Finset.mem_univ i) hi
  simp [Measure.real, hNull] at hPos

/-- The product form of the symmetric local lemma with a uniform degree bound. -/
theorem exists_avoid_pi_of_local_lemma {I : Type*} [Fintype I] {T : I → Type*} [∀ i, Finite (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] [Fintype ι]
    (ν : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (ν i)]
    (A : ι → Set (∀ i, T i)) (groups : ι → Finset I) (neighbors : ι → Finset ι)
    (hLocal : ∀ i, DependsOn (fun x => x ∈ A i) (groups i : Set I))
    (hSep : ∀ i j, i ≠ j → j ∉ neighbors i → Disjoint (groups i) (groups j))
    (D : ℕ) (hDegree : ∀ i, (neighbors i).card ≤ D)
    (hSmall : ∀ i, (Measure.pi ν).real (A i) ≤ 1 / (4 * ((D : ℝ) + 1)))
    (valid : (∀ i, T i) → Prop) (hValid : ∀ᵐ ω ∂Measure.pi ν, valid ω) :
    ∃ ω, valid ω ∧ ∀ i, ω ∉ A i := by
  obtain ⟨a, ha, ha₁, hBound⟩ := localLemma_parameter D
  refine exists_avoid_pi_of_asymmetric_local_lemma ν A groups neighbors hLocal hSep
    (fun _ => a) (fun _ => ha.le) (fun _ => ha₁) (fun i => ?_) valid hValid
  rw [Finset.prod_const]
  exact ((hSmall i).trans hBound).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by linarith) (sub_le_self _ ha.le) (hDegree i)) ha.le)

/-- A sufficient asymmetric local-lemma criterion stated as a bound on the
total weight of the events reading any one coordinate. -/
theorem exists_avoid_pi_of_bounded_coordinate_load {I : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i, Finite (T i)] [∀ i, MeasurableSpace (T i)]
    [∀ i, MeasurableSingletonClass (T i)] [Fintype ι]
    (ν : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (ν i)]
    (A : ι → Set (∀ i, T i)) (groups : ι → Finset I)
    (hLocal : ∀ i, DependsOn (fun z => z ∈ A i) (groups i : Set I))
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hx₁ : ∀ i, x i ≤ 1 / 2)
    (load : ℝ) (hLoad : ∀ k : I, (∑ i : ι, if k ∈ groups i then x i else 0) ≤ load)
    (hSmall : ∀ i, (Measure.pi ν).real (A i) ≤ x i * Real.exp (-2 * ((groups i).card : ℝ) * load))
    (valid : (∀ i, T i) → Prop) (hValid : ∀ᵐ ω ∂Measure.pi ν, valid ω) :
    ∃ ω, valid ω ∧ ∀ i, ω ∉ A i := by
  classical
  let neighbors (i : ι) := Finset.univ.filter (fun j => i ≠ j ∧ ¬ Disjoint (groups i) (groups j))
  have hSep (i j : ι) (hNe : i ≠ j) (hFar : j ∉ neighbors i) :
      Disjoint (groups i) (groups j) := by
    by_contra h
    exact hFar (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNe, h⟩)
  have hSums (i : ι) : (∑ j ∈ neighbors i, x j) ≤ ((groups i).card : ℝ) * load := by
    calc
      _ ≤ ∑ j ∈ neighbors i, ∑ k ∈ groups i, if k ∈ groups j then x j else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨k, hk⟩ := Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hj).2.2
        obtain ⟨hki, hkj⟩ := Finset.mem_inter.mp hk
        have h := Finset.single_le_sum (f := fun k => if k ∈ groups j then x j else 0)
          (fun k _ => by split <;> simp [hx j]) hki
        rwa [if_pos hkj] at h
      _ = ∑ k ∈ groups i, ∑ j ∈ neighbors i, if k ∈ groups j then x j else 0 := Finset.sum_comm
      _ ≤ ∑ _ ∈ groups i, load := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => by split <;> simp [hx j])).trans (hLoad k)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hFactor (i : ι) : Real.exp (-2 * x i) ≤ 1 - x i := by
    have hPos : 0 < 1 - x i := by linarith [hx₁ i]
    rw [← Real.exp_log hPos]
    apply Real.exp_le_exp.mpr
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hPos)
    rw [Real.log_inv, inv_eq_one_div, div_sub_one (ne_of_gt hPos)] at h
    have hQuot : (1 - (1 - x i)) / (1 - x i) ≤ 2 * x i := by
      apply (div_le_iff₀ hPos).mpr
      nlinarith only [mul_nonneg (hx i) (show 0 ≤ 1 / 2 - x i by linarith [hx₁ i])]
    linarith only [h, hQuot]
  refine exists_avoid_pi_of_asymmetric_local_lemma ν A groups neighbors hLocal hSep x hx
    (fun i => (hx₁ i).trans_lt (by norm_num)) (fun i => ?_) valid hValid
  apply (hSmall i).trans
  apply mul_le_mul_of_nonneg_left _ (hx i)
  calc
    _ ≤ Real.exp (∑ j ∈ neighbors i, -2 * x j) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      nlinarith only [hSums i]
    _ = ∏ j ∈ neighbors i, Real.exp (-2 * x j) := Real.exp_sum _ _
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun j _ => hFactor j)

end MolloyReed
