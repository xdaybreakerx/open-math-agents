import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Bounded differences for a finite product of Boolean measures. -/

namespace MolloyReed

open MeasureTheory ProbabilityTheory

private theorem hasSubgaussianMGF_centered_prod {S T : Type*}
    [Finite S] [Finite T] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    (μ : Measure S) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (score : S × T → ℝ) (headCost tailCost : NNReal)
    (headBound : HasSubgaussianMGF
      (fun x => (∫ y, score (x, y) ∂ν) - ∫ z, score z ∂(μ.prod ν)) headCost μ)
    (tailBound : ∀ x, HasSubgaussianMGF
      (fun y => score (x, y) - ∫ z, score (x, z) ∂ν) tailCost ν) :
    HasSubgaussianMGF (fun z => score z - ∫ w, score w ∂(μ.prod ν)) (headCost + tailCost) (μ.prod ν) := by
  let avg := ∫ z, score z ∂(μ.prod ν)
  let localAvg (x : S) := ∫ y, score (x, y) ∂ν
  refine ⟨fun _ => Integrable.of_finite, fun t => ?_⟩
  let h (x : S) := Real.exp (t * (localAvg x - avg))
  let tailBoundValue := Real.exp ((tailCost : ℝ) * t ^ 2 / 2)
  change (∫ z, Real.exp (t * (score z - avg)) ∂(μ.prod ν)) ≤ _
  rw [integral_prod _ Integrable.of_finite]
  have hSlice (x : S) :
      (∫ y, Real.exp (t * (score (x, y) - avg)) ∂ν) =
        h x * mgf (fun y => score (x, y) - localAvg x) ν t := by
    have hFactor (y : T) : Real.exp (t * (score (x, y) - avg)) =
        h x * Real.exp (t * (score (x, y) - localAvg x)) := by
      dsimp only [h]
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hFactor]
    exact integral_const_mul _ _
  calc
    _ ≤ ∫ x, h x * tailBoundValue ∂μ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro x
      change (∫ y, Real.exp (t * (score (x, y) - avg)) ∂ν) ≤ h x * tailBoundValue
      rw [hSlice]
      exact mul_le_mul_of_nonneg_left ((tailBound x).mgf_le t) (Real.exp_nonneg _)
    _ = (∫ x, h x ∂μ) * tailBoundValue := integral_mul_const _ _
    _ ≤ Real.exp ((headCost : ℝ) * t ^ 2 / 2) * tailBoundValue :=
      mul_le_mul_of_nonneg_right (headBound.mgf_le t) (Real.exp_nonneg _)
    _ = _ := by
      dsimp only [tailBoundValue]
      rw [← Real.exp_add, NNReal.coe_add]
      congr 1
      ring

private theorem hasSubgaussianMGF_centered_bool (μ : Measure Bool) [IsProbabilityMeasure μ]
    (score : Bool → ℝ) (cost : NNReal) (hDiff : |score false - score true| ≤ (cost : ℝ)) :
    HasSubgaussianMGF (fun b => score b - ∫ y, score y ∂μ) ((cost / 2) ^ 2) μ := by
  let lower := min (score false) (score true)
  have hInterval : ∀ᵐ b ∂μ, score b ∈ Set.Icc lower (lower + (cost : ℝ)) := by
    apply ae_of_all
    intro b
    have h := abs_sub_le_iff.mp hDiff
    have hCost : 0 ≤ (cost : ℝ) := cost.coe_nonneg
    by_cases hOrder : score false ≤ score true
    · dsimp only [lower]
      rw [min_eq_left hOrder]
      cases b <;> change _ ≤ _ ∧ _ ≤ _ <;> constructor <;> linarith
    · dsimp only [lower]
      rw [min_eq_right (le_of_not_ge hOrder)]
      cases b <;> change _ ≤ _ ∧ _ ≤ _ <;> constructor <;> linarith
  have hWidth : ‖lower + (cost : ℝ) - lower‖₊ = cost := by
    apply NNReal.eq
    rw [coe_nnnorm, Real.norm_eq_abs]
    rw [show lower + (cost : ℝ) - lower = (cost : ℝ) by ring, abs_of_nonneg cost.coe_nonneg]
  rw [← hWidth]
  exact hasSubgaussianMGF_of_mem_Icc Measurable.of_discrete.aemeasurable hInterval

private theorem hasSubgaussianMGF_centered_pi_fin_bool (n : ℕ)
    (μ : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (score : (Fin n → Bool) → ℝ) (cost : NNReal)
    (hDiff : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |score x - score y| ≤ (cost : ℝ)) :
    HasSubgaussianMGF (fun x => score x - ∫ y, score y ∂(Measure.pi μ))
      ((n : NNReal) * (cost / 2) ^ 2) (Measure.pi μ) := by
  induction n with
  | zero =>
    let x₀ : Fin 0 → Bool := Fin.elim0
    have hConst : score = fun _ => score x₀ :=
      funext fun x => congrArg score (Subsingleton.elim x x₀)
    rw [hConst]
    simp only [integral_const, probReal_univ, one_smul, sub_self, Nat.cast_zero, zero_mul]
    exact HasSubgaussianMGF.fun_zero
  | succ n ih =>
    let first : Fin (n + 1) := 0
    let rest (i : Fin n) := μ (first.succAbove i)
    let ν := Measure.pi rest
    let product := (μ first).prod ν
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Bool) first
    have hSplit : MeasurePreserving split (Measure.pi μ) product :=
      measurePreserving_piFinSuccAbove μ first
    have hJoin : MeasurePreserving split.symm product (Measure.pi μ) :=
      hSplit.symm split
    let sliced (p : Bool × (Fin n → Bool)) := score (split.symm p)
    let localAvg (x : Bool) := ∫ y, sliced (x, y) ∂ν
    have hAtHead (b : Bool) (x : Fin n → Bool) : split.symm (b, x) first = b := by
      simp [split]
    have hAtTail (b : Bool) (x : Fin n → Bool) (i : Fin n) :
        split.symm (b, x) (first.succAbove i) = x i := by
      simp [split]
    have hTail (x : Bool) : HasSubgaussianMGF
        (fun y => sliced (x, y) - localAvg x) ((n : NNReal) * (cost / 2) ^ 2) ν := by
      apply ih rest (fun y => sliced (x, y))
      intro i y z hAgree
      apply hDiff (first.succAbove i)
      intro j hj
      by_cases hFirst : j = first
      · subst j
        rw [hAtHead, hAtHead]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hFirst
        rw [hAtTail, hAtTail]
        exact hAgree k (fun hk => hj (hk ▸ rfl))
    have hHeadDiff : |localAvg false - localAvg true| ≤ (cost : ℝ) := by
      dsimp only [localAvg]
      rw [← integral_sub Integrable.of_finite Integrable.of_finite]
      apply abs_integral_le_integral_abs.trans
      calc
        _ ≤ ∫ _ : Fin n → Bool, (cost : ℝ) ∂ν := by
          apply integral_mono Integrable.of_finite (integrable_const _)
          intro x
          apply hDiff first
          intro j hj
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [hAtTail, hAtTail]
        _ = _ := by simp [ν]
    have hMean : (∫ z, sliced z ∂product) = ∫ x, localAvg x ∂(μ first) :=
      integral_prod sliced Integrable.of_finite
    have hHead : HasSubgaussianMGF (fun x => localAvg x - ∫ z, sliced z ∂product)
        ((cost / 2) ^ 2) (μ first) := by
      rw [hMean]
      exact hasSubgaussianMGF_centered_bool (μ first) localAvg cost hHeadDiff
    have hProduct := hasSubgaussianMGF_centered_prod (μ first) ν sliced
      ((cost / 2) ^ 2) ((n : NNReal) * (cost / 2) ^ 2) hHead hTail
    have hAtOriginal := HasSubgaussianMGF.of_map hSplit.measurable.aemeasurable
      (show HasSubgaussianMGF (fun z => sliced z - ∫ w, sliced w ∂product)
          ((cost / 2) ^ 2 + (n : NNReal) * (cost / 2) ^ 2) ((Measure.pi μ).map split) by
        rw [hSplit.map_eq]
        exact hProduct)
    have hOrigMean : (∫ z, sliced z ∂product) = ∫ y, score y ∂(Measure.pi μ) :=
      hJoin.integral_comp' score
    have hParam : (((n + 1 : ℕ) : NNReal) * (cost / 2) ^ 2) =
        (cost / 2) ^ 2 + (n : NNReal) * (cost / 2) ^ 2 := by push_cast; ring
    rw [hParam]
    apply hAtOriginal.congr
    apply ae_of_all
    intro x
    change sliced (split x) - (∫ z, sliced z ∂product) = _
    rw [hOrigMean]
    simp [sliced]

/-- Changing coordinate `i` by itself changes the score by at most
`cost`. The centered score is sub-Gaussian with parameter
`card ι * (cost / 2)^2`. -/
theorem hasSubgaussianMGF_centered_pi_bool {ι : Type*} [Fintype ι]
    (μ : ι → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (score : (ι → Bool) → ℝ) (cost : NNReal)
    (hDiff : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |score x - score y| ≤ (cost : ℝ)) :
    HasSubgaussianMGF (fun x => score x - ∫ y, score y ∂(Measure.pi μ))
      ((Fintype.card ι : NNReal) * (cost / 2) ^ 2) (Measure.pi μ) := by
  classical
  let index := (Fintype.equivFin ι).symm
  let relabel := MeasurableEquiv.piCongrLeft (fun _ : ι => Bool) index
  let μFin (i : Fin (Fintype.card ι)) := μ (index i)
  let newScore (x : Fin (Fintype.card ι) → Bool) := score (relabel x)
  have hRelabel : MeasurePreserving relabel (Measure.pi μFin) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ index
  have hUndo : MeasurePreserving relabel.symm (Measure.pi μ) (Measure.pi μFin) :=
    hRelabel.symm relabel
  have hAt (x : Fin (Fintype.card ι) → Bool) (i : ι) :
      relabel x i = x (index.symm i) := by
    simpa only [Equiv.apply_symm_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply index (β := fun _ : ι => Bool) x (index.symm i))
  have hNew : HasSubgaussianMGF (fun x => newScore x - ∫ y, newScore y ∂(Measure.pi μFin))
      ((Fintype.card ι : NNReal) * (cost / 2) ^ 2) (Measure.pi μFin) := by
    apply hasSubgaussianMGF_centered_pi_fin_bool
    intro i x y hAgree
    apply hDiff (index i)
    intro j hj
    rw [hAt, hAt]
    exact hAgree (index.symm j) (fun h => hj ((index.apply_symm_apply j).symm.trans (congrArg index h)))
  have hNewMean : (∫ y, newScore y ∂(Measure.pi μFin)) = ∫ y, score y ∂(Measure.pi μ) :=
    hRelabel.integral_comp' score
  have hOriginal := HasSubgaussianMGF.of_map hUndo.measurable.aemeasurable
    (show HasSubgaussianMGF (fun x => newScore x - ∫ y, newScore y ∂(Measure.pi μFin))
        ((Fintype.card ι : NNReal) * (cost / 2) ^ 2) ((Measure.pi μ).map relabel.symm) by
      rw [hUndo.map_eq]
      exact hNew)
  apply hOriginal.congr
  apply ae_of_all
  intro x
  change newScore (relabel.symm x) - (∫ y, newScore y ∂(Measure.pi μFin)) = _
  rw [hNewMean]
  simp [newScore]

end MolloyReed
