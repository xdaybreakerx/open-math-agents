import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Ring.Pow

/-! The symmetric Lovász Local Lemma for a finite family of measurable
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
    (hDisjoint : Disjoint s t) (hmeas : ∀ i, MeasurableSet (A i)) (x : ℝ) (hx : x ≤ 1)
    (hBound : ∀ u ⊂ s ∪ t, ∀ i, i ∉ u →
      μ.real (A i ∩ avoidEvents A u) ≤ x * μ.real (avoidEvents A u)) :
    (1 - x) ^ t.card * μ.real (avoidEvents A s) ≤ μ.real (avoidEvents A (s ∪ t)) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    obtain ⟨his, hDisjoint'⟩ := Finset.disjoint_insert_right.mp hDisjoint
    have hiUnion : i ∉ s ∪ t := by simp [his, hi]
    rw [Finset.union_insert] at hBound ⊢
    have hStrict := Finset.ssubset_insert hiUnion
    have hSmaller := ih hDisjoint' (fun u hu => hBound u (hu.trans hStrict))
    have hStep := avoid_insert_lower A (s ∪ t) i (hmeas i) x
      (hBound (s ∪ t) hStrict i hiUnion)
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hSmaller (sub_nonneg.mpr hx)).trans hStep

/-- The symmetric finite local lemma with the standard bound
`x * (1 - x)^D` on the probability of each event. -/
theorem exists_avoid_of_local_lemma [Fintype ι] (A : ι → Set Ω) (neighbors : ι → Finset ι)
    (hmeas : ∀ i, MeasurableSet (A i)) (D : ℕ) (hDegree : ∀ i, (neighbors i).card ≤ D)
    (x : ℝ) (hx : 0 < x) (hx₁ : x < 1)
    (hSmall : ∀ i, μ.real (A i) ≤ x * (1 - x) ^ D)
    (hIndep : ∀ i s, i ∉ s → Disjoint s (neighbors i) → IndepSet (A i) (avoidEvents A s) μ) :
    ∃ ω, ∀ i, ω ∉ A i := by
  classical
  have hBase : 0 < 1 - x := sub_pos.mpr hx₁
  have hBound (s : Finset ι) (i : ι) (hi : i ∉ s) :
      μ.real (A i ∩ avoidEvents A s) ≤ x * μ.real (avoidEvents A s) := by
    induction s using Finset.strongInductionOn generalizing i with
    | _ s ih =>
      let far := s \ neighbors i
      let near := s ∩ neighbors i
      have hUnion : far ∪ near = s := Finset.sdiff_union_inter _ _
      have hSep : Disjoint far near := Finset.disjoint_sdiff_inter _ _
      have hStep := avoid_union_lower A far near hSep hmeas x hx₁.le
        (fun u hu j hj => ih u (hUnion ▸ hu) j hj)
      rw [hUnion] at hStep
      have hCard : near.card ≤ D :=
        (Finset.card_le_card Finset.inter_subset_right).trans (hDegree i)
      have hPow := pow_le_pow_of_le_one hBase.le (by linarith : 1 - x ≤ 1) hCard
      have hSub : far ⊆ s := Finset.sdiff_subset
      have hInter : μ.real (A i ∩ avoidEvents A far) = μ.real (A i) * μ.real (avoidEvents A far) := by
        simp only [Measure.real,
          (hIndep i far (fun h => hi (hSub h)) Finset.sdiff_disjoint).measure_inter_eq_mul,
          ENNReal.toReal_mul]
      calc
        μ.real (A i ∩ avoidEvents A s) ≤ μ.real (A i ∩ avoidEvents A far) :=
          measureReal_mono (Set.inter_subset_inter_right _ (fun _ h j hj => h j (hSub hj)))
        _ = μ.real (A i) * μ.real (avoidEvents A far) := hInter
        _ ≤ (x * (1 - x) ^ near.card) * μ.real (avoidEvents A far) :=
          mul_le_mul_of_nonneg_right ((hSmall i).trans (mul_le_mul_of_nonneg_left hPow hx.le))
            measureReal_nonneg
        _ ≤ x * μ.real (avoidEvents A s) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hStep hx.le
  have hAll := avoid_union_lower (μ := μ) A ∅ Finset.univ (by simp)
    hmeas x hx₁.le (fun u _ => hBound u)
  have hPos : 0 < μ.real (avoidEvents A Finset.univ) := by
    rw [Finset.empty_union] at hAll
    apply lt_of_lt_of_le _ hAll
    exact mul_pos (pow_pos hBase _) (by simp [avoidEvents, Measure.real])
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

end MolloyReed
