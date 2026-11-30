import PermutationExposure
import Mathlib.Probability.Moments.SubGaussian

/-! Azuma's bound for finite exposure histories, obtained by applying
Mathlib's Hoeffding lemma on each nonempty fiber. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory ProbabilityTheory

private theorem finiteAverage_exp_of_centered {D : Type*} [Fintype D] [Nonempty D]
    (step : D → ℝ) (bound : ℝ) (hBound : ∀ x, |step x| ≤ bound)
    (hCenter : finiteAverage step = 0) (t : ℝ) :
    finiteAverage (fun x => Real.exp (t * step x)) ≤ Real.exp (bound ^ 2 * t ^ 2 / 2) := by
  let _ : MeasurableSpace D := ⊤
  let _ : MeasurableSingletonClass D := ⟨fun _ => trivial⟩
  let μ := (PMF.uniformOfFintype D).toMeasure
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype D).toMeasure)
  have hNonneg : 0 ≤ bound := (abs_nonneg _).trans (hBound (Classical.choice ‹Nonempty D›))
  have hInterval : ∀ᵐ x ∂μ, step x ∈ Set.Icc (-bound) bound :=
    Filter.Eventually.of_forall (fun x => abs_le.mp (hBound x))
  have hIntegral : (∫ x, step x ∂μ) = 0 := (integral_uniformOfFintype_eq_average step).trans hCenter
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_countable step).aemeasurable hInterval hIntegral).mgf_le t
  have hNorm : (‖bound - -bound‖₊ : ℝ) = 2 * bound := by
    rw [Real.nnnorm_of_nonneg (by linarith : 0 ≤ bound - -bound), NNReal.coe_mk]
    ring
  rw [mgf, integral_uniformOfFintype_eq_average, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
    hNorm] at h
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

private theorem sum_exp_by_history {D : Type*} (fiber : Finset D) (level step : D → ℝ)
    (bound t : ℝ) (hSame : ∀ x ∈ fiber, ∀ y ∈ fiber, level x = level y)
    (hBound : ∀ x ∈ fiber, |step x| ≤ bound) (hCenter : ∑ x ∈ fiber, step x = 0) :
    (∑ x ∈ fiber, Real.exp (t * (level x + step x))) ≤
      Real.exp (bound ^ 2 * t ^ 2 / 2) * (∑ x ∈ fiber, Real.exp (t * level x)) := by
  classical
  by_cases hFiber : fiber.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hFiber
    let _ : Nonempty ↥fiber := ⟨⟨x₀, hx₀⟩⟩
    have hCenter' : finiteAverage (fun x : ↥fiber => step x.val) = 0 := by
      rw [finiteAverage, Finset.sum_coe_sort, hCenter, zero_div]
    have hAvg := finiteAverage_exp_of_centered (fun x : ↥fiber => step x.val) bound
      (fun x => hBound x.val x.property) hCenter' t
    rw [finiteAverage, Finset.sum_coe_sort fiber (fun x => Real.exp (t * step x)), Fintype.card_coe] at hAvg
    have hCard : (0 : ℝ) < fiber.card := by exact_mod_cast Finset.card_pos.mpr ⟨x₀, hx₀⟩
    have hSum := (div_le_iff₀ hCard).mp hAvg
    calc
      _ = Real.exp (t * level x₀) * (∑ x ∈ fiber, Real.exp (t * step x)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [hSame x hx x₀ hx₀, mul_add, Real.exp_add]
      _ ≤ Real.exp (t * level x₀) * (Real.exp (bound ^ 2 * t ^ 2 / 2) * fiber.card) :=
        mul_le_mul_of_nonneg_left hSum (Real.exp_pos _).le
      _ = _ := by
        have hLevel : (∑ x ∈ fiber, Real.exp (t * level x)) = (fiber.card : ℝ) * Real.exp (t * level x₀) := by
          calc
            _ = ∑ _ ∈ fiber, Real.exp (t * level x₀) :=
              Finset.sum_congr rfl fun x hx => by rw [hSame x hx x₀ hx₀]
            _ = _ := by simp
        rw [hLevel]
        ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp hFiber]

/-- A single exposure multiplies the exponential moment by the factor
given by its uniform increment bound. -/
theorem finiteAverage_exp_exposure_le {D H : Type*} [Fintype D] [Fintype H] [DecidableEq H]
    (history : D → H) (level step : D → ℝ) (bound t : ℝ)
    (hLevel : ∀ x y, history x = history y → level x = level y)
    (hBound : ∀ x, |step x| ≤ bound)
    (hCenter : ∀ a, ∑ x ∈ Finset.univ.filter (fun x => history x = a), step x = 0) :
    finiteAverage (fun x => Real.exp (t * (level x + step x))) ≤
      Real.exp (bound ^ 2 * t ^ 2 / 2) * finiteAverage (fun x => Real.exp (t * level x)) := by
  let fiber (a : H) := (Finset.univ : Finset D).filter (fun x => history x = a)
  let e := Real.exp (bound ^ 2 * t ^ 2 / 2)
  have hSum : (∑ x, Real.exp (t * (level x + step x))) ≤ e * (∑ x, Real.exp (t * level x)) := calc
    _ = ∑ a, ∑ x ∈ fiber a, Real.exp (t * (level x + step x)) :=
      (Finset.sum_fiberwise Finset.univ history _).symm
    _ ≤ ∑ a, e * (∑ x ∈ fiber a, Real.exp (t * level x)) := by
      apply Finset.sum_le_sum
      intro a _
      apply sum_exp_by_history (fiber a) level step bound t
      · intro x hx y hy
        exact hLevel x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      · exact fun x _ => hBound x
      · exact hCenter a
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_fiberwise Finset.univ history _
  unfold finiteAverage
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hSum (by positivity)

/-- The exponential moment of a finite martingale starting at zero is
bounded by the sum of its squared increment bounds. -/
theorem finiteAverage_exp_martingale_le {D H : Type*} [Fintype D] [Nonempty D] [Fintype H] [DecidableEq H]
    (history : ℕ → D → H) (level : ℕ → D → ℝ) (bound : ℕ → ℝ) (n : ℕ) (t : ℝ)
    (hZero : ∀ x, level 0 x = 0)
    (hLevel : ∀ i < n, ∀ x y, history i x = history i y → level i x = level i y)
    (hBound : ∀ i < n, ∀ x, |level (i + 1) x - level i x| ≤ bound i)
    (hCenter : ∀ i < n, ∀ a,
      ∑ x ∈ Finset.univ.filter (fun x => history i x = a), (level (i + 1) x - level i x) = 0) :
    finiteAverage (fun x => Real.exp (t * level n x)) ≤
      Real.exp ((∑ i ∈ Finset.range n, bound i ^ 2) * t ^ 2 / 2) := by
  induction n with
  | zero => simp only [hZero, mul_zero, Real.exp_zero, finiteAverage_const, Finset.range_zero, Finset.sum_empty,
      zero_mul, zero_div, le_refl]
  | succ n ih =>
      have hlt : n < n + 1 := Nat.lt_succ_self n
      have hPrev := ih (fun i hi => hLevel i (hi.trans hlt)) (fun i hi => hBound i (hi.trans hlt))
        (fun i hi => hCenter i (hi.trans hlt))
      have hStep := finiteAverage_exp_exposure_le (history n) (level n)
        (fun x => level (n + 1) x - level n x) (bound n) t (hLevel n hlt) (hBound n hlt) (hCenter n hlt)
      simp only [add_sub_cancel] at hStep
      calc
        _ ≤ Real.exp (bound n ^ 2 * t ^ 2 / 2) * finiteAverage (fun x => Real.exp (t * level n x)) := hStep
        _ ≤ Real.exp (bound n ^ 2 * t ^ 2 / 2) * Real.exp ((∑ i ∈ Finset.range n, bound i ^ 2) * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hPrev (Real.exp_pos _).le
        _ = _ := by
          rw [← Real.exp_add, Finset.sum_range_succ]
          congr 1
          ring

/-- The Chernoff bound under a sub-Gaussian exponential moment estimate
on a finite uniform space. -/
theorem finiteAverage_indicator_ge_le_of_exp_bound {D : Type*} [Fintype D] [Nonempty D]
    (score : D → ℝ) (variance threshold : ℝ) (hv : 0 ≤ variance) (hThreshold : 0 ≤ threshold)
    (hExp : ∀ t, finiteAverage (fun x => Real.exp (t * score x)) ≤ Real.exp (variance * t ^ 2 / 2)) :
    (open Classical in finiteAverage (fun x => if threshold ≤ score x then (1 : ℝ) else 0)) ≤
      Real.exp (-(threshold ^ 2) / (2 * variance)) := by
  classical
  by_cases hZero : variance = 0
  · rw [hZero, mul_zero, div_zero, Real.exp_zero]
    exact (finiteAverage_mono (g := fun _ => 1) (fun x => by split_ifs <;> norm_num)).trans_eq
      (finiteAverage_const 1)
  have hv' : 0 < variance := lt_of_le_of_ne hv (Ne.symm hZero)
  let t := threshold / variance
  have ht : 0 ≤ t := div_nonneg hThreshold hv
  have hPoint (x : D) : (if threshold ≤ score x then (1 : ℝ) else 0) ≤
      Real.exp (-(t * threshold)) * Real.exp (t * score x) := by
    rw [← Real.exp_add]
    by_cases hx : threshold ≤ score x
    · rw [if_pos hx, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left hx ht]
    · rw [if_neg hx]
      exact (Real.exp_pos _).le
  calc
    _ ≤ finiteAverage (fun x => Real.exp (-(t * threshold)) * Real.exp (t * score x)) := finiteAverage_mono hPoint
    _ = Real.exp (-(t * threshold)) * finiteAverage (fun x => Real.exp (t * score x)) := by
      simp only [finiteAverage, ← Finset.mul_sum, mul_div_assoc]
    _ ≤ Real.exp (-(t * threshold)) * Real.exp (variance * t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (hExp t) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [t]
      field_simp
      ring

/-- Azuma's inequality for a martingale with finitely many equally likely
outcomes. Its hypotheses are stated as finite sums over exposure histories. -/
theorem finiteAverage_martingale_ge_le {D H : Type*} [Fintype D] [Nonempty D] [Fintype H] [DecidableEq H]
    (history : ℕ → D → H) (level : ℕ → D → ℝ) (bound : ℕ → ℝ) (n : ℕ) (threshold : ℝ)
    (hThreshold : 0 ≤ threshold) (hZero : ∀ x, level 0 x = 0)
    (hLevel : ∀ i < n, ∀ x y, history i x = history i y → level i x = level i y)
    (hBound : ∀ i < n, ∀ x, |level (i + 1) x - level i x| ≤ bound i)
    (hCenter : ∀ i < n, ∀ a,
      ∑ x ∈ Finset.univ.filter (fun x => history i x = a), (level (i + 1) x - level i x) = 0) :
    (open Classical in finiteAverage (fun x => if threshold ≤ level n x then (1 : ℝ) else 0)) ≤
      Real.exp (-(threshold ^ 2) / (2 * (∑ i ∈ Finset.range n, bound i ^ 2))) :=
  finiteAverage_indicator_ge_le_of_exp_bound (level n) _ threshold
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hThreshold
    (fun t => finiteAverage_exp_martingale_le history level bound n t hZero hLevel hBound hCenter)

section HistoryAverages

variable {D H K : Type*} [Fintype D] [DecidableEq H] [DecidableEq K]

/-- The mean of a score over the completions of the observed history. -/
noncomputable def historyAverage (history : D → H) (score : D → ℝ) (x : D) : ℝ :=
  finiteAverage (fun z : ↥((Finset.univ : Finset D).filter (fun y => history y = history x)) => score z.val)

theorem historyAverage_eq_of_history_eq (history : D → H) (score : D → ℝ) {x y : D}
    (h : history x = history y) : historyAverage history score x = historyAverage history score y := by
  unfold historyAverage
  rw [h]

/-- A change of sample coordinates preserves a conditional mean when it
identifies the two completion sets. -/
theorem historyAverage_reindex {E : Type*} [Fintype E] (e : D ≃ E) (left : D → H) (right : E → K)
    (score : D → ℝ) (x : D) (same : ∀ y, left y = left x ↔ right (e y) = right (e x)) :
    historyAverage left score x = historyAverage right (fun y => score (e.symm y)) (e x) := by
  let L := (Finset.univ : Finset D).filter (fun y => left y = left x)
  let R := (Finset.univ : Finset E).filter (fun y => right y = right (e x))
  let f : ↥L ≃ ↥R := e.subtypeEquiv (fun y => by simpa [L, R] using same y)
  change finiteAverage (fun y : ↥L => score y.val) = finiteAverage (fun y : ↥R => score (e.symm y.val))
  have hScore (y : ↥L) : score (e.symm (f y).val) = score y.val := by
    change score (e.symm (e y.val)) = score y.val
    rw [e.symm_apply_apply]
  simpa only [hScore] using finiteAverage_comp_equiv (fun y : ↥R => score (e.symm y.val)) f

/-- Couple the completions of two histories by a permutation of the
sample space. A uniform bound on the coupled difference bounds the means. -/
theorem abs_historyAverage_sub_le_of_coupling (history : D → H) (score : D → ℝ) (x y : D)
    (e : Equiv.Perm D) (same : ∀ z, history z = history x ↔ history (e z) = history y)
    (bound : ℝ) (pointwise : ∀ z, history z = history x → |score z - score (e z)| ≤ bound) :
    |historyAverage history score x - historyAverage history score y| ≤ bound := by
  let L := (Finset.univ : Finset D).filter (fun z => history z = history x)
  let R := (Finset.univ : Finset D).filter (fun z => history z = history y)
  let f : ↥L ≃ ↥R := e.subtypeEquiv (fun z => by simpa [L, R] using same z)
  let _ : Nonempty ↥L := ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  unfold historyAverage
  refine (abs_finiteAverage_sub_le (fun z : ↥L => score z.val) (fun z : ↥R => score z.val) f).trans ?_
  have hPoint (z : ↥L) : |score z.val - score (f z).val| ≤ bound := by
    have hz : history z.val = history x := (Finset.mem_filter.mp z.property).2
    exact pointwise z.val hz
  exact (finiteAverage_mono (g := fun _ => bound) hPoint).trans_eq (finiteAverage_const (D := ↥L) bound)

theorem historyAverage_eq_of_score_constant (history : D → H) (score : D → ℝ) (x : D)
    (h : ∀ y, history y = history x → score y = score x) : historyAverage history score x = score x := by
  let fiber := (Finset.univ : Finset D).filter (fun y => history y = history x)
  let _ : Nonempty ↥fiber := ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩⟩
  have hConst : (fun z : ↥fiber => score z.val) = fun _ => score x := by
    funext z
    exact h z.val (Finset.mem_filter.mp z.property).2
  change finiteAverage (fun z : ↥fiber => score z.val) = score x
  rw [hConst, finiteAverage_const]

theorem historyAverage_eq_of_history_constant (history : D → H) (score : D → ℝ) (x : D)
    (h : ∀ y, history y = history x) : historyAverage history score x = finiteAverage score := by
  have hUniv : (Finset.univ : Finset D).filter (fun y => history y = history x) = Finset.univ :=
    Finset.filter_true_of_mem fun y _ => h y
  unfold historyAverage finiteAverage
  rw [Finset.sum_coe_sort, Fintype.card_coe, hUniv, Finset.card_univ]

/-- Conditioning separately on the two coordinates of a uniform product
leaves a uniform product of their completion sets. -/
theorem historyAverage_prod {E : Type*} [Fintype E] (left : D → H) (right : E → K)
    (score : D × E → ℝ) (x : D × E) :
    historyAverage (fun y => (left y.1, right y.2)) score x =
      historyAverage left (fun u => historyAverage right (fun v => score (u, v)) x.2) x.1 := by
  let L := (Finset.univ : Finset D).filter (fun u => left u = left x.1)
  let R := (Finset.univ : Finset E).filter (fun v => right v = right x.2)
  let F := (Finset.univ : Finset (D × E)).filter (fun y => (left y.1, right y.2) = (left x.1, right x.2))
  let e : ↥L × ↥R ≃ ↥F :=
    { toFun := fun y => ⟨(y.1.val, y.2.val), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Prod.ext (Finset.mem_filter.mp y.1.property).2 (Finset.mem_filter.mp y.2.property).2⟩⟩
      invFun := fun y => ⟨⟨y.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        congrArg Prod.fst (Finset.mem_filter.mp y.property).2⟩⟩,
        ⟨y.val.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd (Finset.mem_filter.mp y.property).2⟩⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = finiteAverage (fun y : ↥L × ↥R => score (y.1.val, y.2.val)) :=
      (finiteAverage_comp_equiv (fun y : ↥F => score y.val) e).symm
    _ = _ := finiteAverage_prod _

/-- A coordinate that has not been observed can be averaged out first. -/
theorem historyAverage_unobserved_product {E : Type*} [Fintype E] (history : D → H)
    (score : D × E → ℝ) (x : D × E) :
    historyAverage (fun p => history p.1) score x =
      historyAverage history (fun u => finiteAverage (fun v => score (u, v))) x.1 := by
  calc
    _ = historyAverage (fun p : D × E => (history p.1, ())) score x := by
      apply historyAverage_reindex (Equiv.refl _)
      intro y
      simp
    _ = _ := by
      rw [historyAverage_prod history (fun _ : E => ()) score x]
      congr 1
      funext u
      exact historyAverage_eq_of_history_constant (fun _ : E => ()) (fun v => score (u, v)) x.2 (fun _ => rfl)

/-- A uniform bound for the right-coordinate conditional means also
bounds the means averaged over common left-coordinate completions. -/
theorem abs_historyAverage_prod_sub_le {E : Type*} [Fintype E] (left : D → H) (right : E → K)
    (score : D × E → ℝ) (x y : D × E) (same : left x.1 = left y.1) (bound : ℝ)
    (pointwise : ∀ u, left u = left x.1 →
      |historyAverage right (fun v => score (u, v)) x.2 -
        historyAverage right (fun v => score (u, v)) y.2| ≤ bound) :
    |historyAverage (fun z => (left z.1, right z.2)) score x -
      historyAverage (fun z => (left z.1, right z.2)) score y| ≤ bound := by
  rw [historyAverage_prod, historyAverage_prod]
  let sx (u : D) := historyAverage right (fun v => score (u, v)) x.2
  let sy (u : D) := historyAverage right (fun v => score (u, v)) y.2
  change |historyAverage left sx x.1 - historyAverage left sy y.1| ≤ bound
  rw [← historyAverage_eq_of_history_eq left sy same]
  let L := (Finset.univ : Finset D).filter (fun u => left u = left x.1)
  let _ : Nonempty ↥L := ⟨⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  let fx (u : ↥L) := sx u.val
  let fy (u : ↥L) := sy u.val
  change |finiteAverage fx - finiteAverage fy| ≤ bound
  refine (abs_finiteAverage_sub_le fx fy (Equiv.refl _)).trans ?_
  have hPoint (u : ↥L) : |fx u - fy u| ≤ bound := by
    have hu : left u.val = left x.1 := (Finset.mem_filter.mp u.property).2
    exact pointwise u.val hu
  exact (finiteAverage_mono (g := fun _ => bound) hPoint).trans_eq (finiteAverage_const (D := ↥L) bound)

/-- Averaging over finer histories preserves the sum on each coarse fiber. -/
theorem sum_historyAverage_eq [Fintype K] (coarse : D → H) (fine : D → K) (score : D → ℝ)
    (refines : ∀ x y, fine x = fine y → coarse x = coarse y) (a : H) :
    (∑ x ∈ Finset.univ.filter (fun x => coarse x = a), historyAverage fine score x) =
      ∑ x ∈ Finset.univ.filter (fun x => coarse x = a), score x := by
  let s := (Finset.univ : Finset D).filter (fun x => coarse x = a)
  calc
    _ = ∑ b : K, ∑ x ∈ s.filter (fun x => fine x = b), historyAverage fine score x :=
      (Finset.sum_fiberwise s fine _).symm
    _ = ∑ b : K, ∑ x ∈ s.filter (fun x => fine x = b), score x := by
      apply Finset.sum_congr rfl
      intro b _
      let part := s.filter (fun x => fine x = b)
      change (∑ x ∈ part, historyAverage fine score x) = ∑ x ∈ part, score x
      by_cases h : part.Nonempty
      · obtain ⟨x₀, hx₀⟩ := h
        obtain ⟨hCoarse, hFine⟩ := Finset.mem_filter.mp hx₀
        have hf : part = Finset.univ.filter (fun x => fine x = fine x₀) := by
          ext x
          simp only [part, s, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun hx => hx.2.trans hFine.symm
          · intro hx
            exact ⟨(refines x x₀ hx).trans (Finset.mem_filter.mp hCoarse).2, hx.trans hFine⟩
        calc
          _ = ∑ _ ∈ part, historyAverage fine score x₀ := by
            apply Finset.sum_congr rfl
            intro x hx
            exact historyAverage_eq_of_history_eq fine score ((Finset.mem_filter.mp hx).2.trans hFine.symm)
          _ = _ := by
            simp only [Finset.sum_const, nsmul_eq_mul, historyAverage, ← hf, finiteAverage,
              Finset.sum_coe_sort, Fintype.card_coe]
            have hCard : (part.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨x₀, hx₀⟩).ne'
            field_simp
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]
    _ = _ := Finset.sum_fiberwise s fine _

/-- If every pair of refined means inside a single coarse history differs
by at most `bound`, the martingale increment has the same bound. -/
theorem abs_historyAverage_sub_le_of_pairwise [Fintype K] (coarse : D → H) (fine : D → K)
    (score : D → ℝ) (refines : ∀ x y, fine x = fine y → coarse x = coarse y) (bound : ℝ)
    (pairwise : ∀ x y, coarse x = coarse y →
      |historyAverage fine score x - historyAverage fine score y| ≤ bound) (x : D) :
    |historyAverage fine score x - historyAverage coarse score x| ≤ bound := by
  let fiber := (Finset.univ : Finset D).filter (fun y => coarse y = coarse x)
  let _ : Nonempty ↥fiber := ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩⟩
  let s₁ (_ : ↥fiber) := historyAverage fine score x
  let s₂ (z : ↥fiber) := historyAverage fine score z.val
  have hMean : finiteAverage s₂ = historyAverage coarse score x := by
    change finiteAverage (fun z : ↥fiber => historyAverage fine score z.val) =
      finiteAverage (fun z : ↥fiber => score z.val)
    unfold finiteAverage
    rw [Finset.sum_coe_sort fiber (historyAverage fine score), Finset.sum_coe_sort fiber score,
      sum_historyAverage_eq coarse fine score refines (coarse x)]
  calc
    _ = |finiteAverage s₁ - finiteAverage s₂| := by rw [finiteAverage_const, hMean]
    _ ≤ finiteAverage (fun z => |s₁ z - s₂ z|) := abs_finiteAverage_sub_le s₁ s₂ (Equiv.refl _)
    _ ≤ bound := by
      have hPoint (z : ↥fiber) : |s₁ z - s₂ z| ≤ bound := by
        have hz : coarse z.val = coarse x := (Finset.mem_filter.mp z.property).2
        exact pairwise x z.val hz.symm
      exact (finiteAverage_mono (g := fun _ => bound) hPoint).trans_eq (finiteAverage_const (D := ↥fiber) bound)

end HistoryAverages

/-- Recording the exposed slots of an injection and the current value
gives the same conditional mean as the corresponding exposure fiber. -/
theorem historyAverage_injection_eq_exposureAverage {A C : Type*} [DecidableEq C]
    [Fintype (A ↪ C)] (prior : Finset A) (known : A → C) (v : A) (f : A ↪ C)
    (priorValues : ∀ w ∈ prior, f w = known w) (stat : (A ↪ C) → ℝ) :
    historyAverage (fun g : A ↪ C => ((fun w : ↥prior => g w.val), g v)) stat f =
      exposureAverage prior known v (f v) stat := by
  let hist (g : A ↪ C) := ((fun w : ↥prior => g w.val), g v)
  let T := (Finset.univ : Finset (A ↪ C)).filter (fun g => hist g = hist f)
  let F := ↥(exposureFiber prior known v (f v))
  let _ : Fintype F := Fintype.ofFinite _
  let e : ↥T ≃ F :=
    { toFun := fun g => ⟨g.val, by
        have h := (Finset.mem_filter.mp g.property).2
        refine ⟨fun w hw => ?_, congrArg Prod.snd h⟩
        have hw' : g.val w = f w := congrFun (congrArg Prod.fst h) ⟨w, hw⟩
        exact hw'.trans (priorValues w hw)⟩
      invFun := fun g => ⟨g.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        apply Prod.ext
        · funext w
          exact (g.property.1 w.val w.property).trans (priorValues w.val w.property).symm
        · exact g.property.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change finiteAverage (fun g : ↥T => (fun x : F => stat x.val) (e g)) = finiteAverage (fun x : F => stat x.val)
  exact finiteAverage_comp_equiv (fun x : F => stat x.val) e

/-- Transfer a bound on injection completions to histories that also
observe other, independent coordinates. -/
theorem abs_historyAverage_prod_injection_sub_le {A C D H : Type*}
    [DecidableEq C] [Fintype (A ↪ C)] [Fintype D] [DecidableEq H]
    (left : D → H) (score : D × (A ↪ C) → ℝ) (prior : Finset A) (v : A) (hv : v ∉ prior)
    (x y : D × (A ↪ C)) (sameLeft : left x.1 = left y.1) (samePrior : ∀ w ∈ prior, x.2 w = y.2 w)
    (bound : ℝ)
    (pointwise : ∀ d, (∀ w ∈ prior, x.2 w ≠ x.2 v) → (∀ w ∈ prior, x.2 w ≠ y.2 v) →
      let stat (g : A ↪ C) := score (d, g)
      |exposureAverage prior x.2 v (x.2 v) stat - exposureAverage prior x.2 v (y.2 v) stat| ≤ bound) :
    let hist (p : D × (A ↪ C)) := (left p.1, (fun w : ↥prior => p.2 w.val), p.2 v)
    |historyAverage hist score x - historyAverage hist score y| ≤ bound := by
  let right (g : A ↪ C) := ((fun w : ↥prior => g w.val), g v)
  dsimp only
  apply abs_historyAverage_prod_sub_le left right score x y sameLeft
  intro d _
  let stat (g : A ↪ C) := score (d, g)
  change |historyAverage right stat x.2 - historyAverage right stat y.2| ≤ bound
  rw [historyAverage_injection_eq_exposureAverage prior x.2 v x.2 (fun _ _ => rfl) stat,
    historyAverage_injection_eq_exposureAverage prior x.2 v y.2 (fun w hw => (samePrior w hw).symm) stat]
  apply pointwise d
  · exact fun w hw he => hv (x.2.injective he ▸ hw)
  · exact fun w hw he => hv (y.2.injective ((samePrior w hw).symm.trans he) ▸ hw)

/-- The lower tail of a score is controlled by pairwise differences of
the conditional means for the next possible exposure. -/
theorem finiteAverage_score_low_le_of_refiningHistory {D H : Type*}
    [Fintype D] [Nonempty D] [Fintype H] [DecidableEq H]
    (history : ℕ → D → H) (score : D → ℝ) (bound : ℕ → ℝ) (n : ℕ) (threshold : ℝ)
    (hThreshold : 0 ≤ threshold) (initial : ∀ x y, history 0 x = history 0 y)
    (final : ∀ x y, history n x = history n y → score x = score y)
    (refines : ∀ i < n, ∀ x y, history (i + 1) x = history (i + 1) y → history i x = history i y)
    (pairwise : ∀ i < n, ∀ x y, history i x = history i y →
      |historyAverage (history (i + 1)) score x - historyAverage (history (i + 1)) score y| ≤ bound i) :
    (open Classical in finiteAverage (fun x => if threshold ≤ finiteAverage score - score x then (1 : ℝ) else 0)) ≤
      Real.exp (-(threshold ^ 2) / (2 * (∑ i ∈ Finset.range n, bound i ^ 2))) := by
  let level (i : ℕ) (x : D) := finiteAverage score - historyAverage (history i) score x
  have hInc (i : ℕ) (x : D) : level (i + 1) x - level i x =
      historyAverage (history i) score x - historyAverage (history (i + 1)) score x := by
    dsimp only [level]
    ring
  have hZero (x : D) : level 0 x = 0 := by
    dsimp only [level]
    rw [historyAverage_eq_of_history_constant _ _ x (fun y => initial y x), sub_self]
  have hLevel (i : ℕ) (x y : D) (h : history i x = history i y) : level i x = level i y := by
    dsimp only [level]
    rw [historyAverage_eq_of_history_eq _ score h]
  have hBound (i : ℕ) (hi : i < n) (x : D) : |level (i + 1) x - level i x| ≤ bound i := by
    rw [hInc, abs_sub_comm]
    exact abs_historyAverage_sub_le_of_pairwise _ _ score (refines i hi) _ (pairwise i hi) x
  have hCenter (i : ℕ) (hi : i < n) (a : H) :
      ∑ x ∈ Finset.univ.filter (fun x => history i x = a), (level (i + 1) x - level i x) = 0 := by
    simp_rw [hInc, Finset.sum_sub_distrib]
    rw [sum_historyAverage_eq _ _ score (fun _ _ h => h) a,
      sum_historyAverage_eq _ _ score (refines i hi) a, sub_self]
  have hFinal (x : D) : level n x = finiteAverage score - score x := by
    dsimp only [level]
    rw [historyAverage_eq_of_score_constant _ _ x (fun y => final y x)]
  simpa only [hFinal] using finiteAverage_martingale_ge_le history level bound n threshold
    hThreshold hZero (fun i _ => hLevel i) hBound hCenter

section ObservationOrder

variable {D I : Type*} {V : I → Type*} [DecidableEq I]

/-- The history after recording the colors at a specified set of indices. -/
def observedValues (read : (x : D) → (i : I) → V i) (seen : Finset I) (x : D) (i : I) : Option (V i) :=
  if i ∈ seen then some (read x i) else none

theorem observedValues_eq_iff (read : (x : D) → (i : I) → V i) (seen : Finset I) (x y : D) :
    observedValues read seen x = observedValues read seen y ↔ ∀ i ∈ seen, read x i = read y i := by
  constructor
  · intro h i hi
    have hAt := congrFun h i
    simpa only [observedValues, if_pos hi, Option.some.injEq] using hAt
  · intro h
    funext i
    by_cases hi : i ∈ seen
    · simp only [observedValues, if_pos hi, h i hi]
    · simp only [observedValues, if_neg hi]

theorem take_succ_toFinset_eq_insert {order : List I} {i : ℕ} (hi : i < order.length) :
    (order.take (i + 1)).toFinset = insert order[i] (order.take i).toFinset := by
  calc
    _ = (order.take i ++ [order[i]]).toFinset := congrArg List.toFinset (List.take_succ_eq_append_getElem hi)
    _ = _ := by simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.insert_empty, Finset.union_singleton]

theorem getElem_not_mem_take_toFinset {order : List I} {i : ℕ} (hi : i < order.length) (hn : order.Nodup) :
    order[i] ∉ (order.take i).toFinset := by
  intro h
  obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp h)
  have hk' : k < i := by
    simpa [List.length_take, Nat.min_eq_left hi.le] using hk
  have heq : order[k] = order[i] := by simpa only [List.getElem_take] using hAt
  exact (Nat.ne_of_lt hk') (hn.getElem_inj_iff.mp heq)

/-- Azuma's bound for a fixed list of observations, with each step
controlled by its pairwise conditional-mean bound. -/
theorem finiteAverage_score_low_le_of_observationOrder [Fintype D] [Nonempty D] [Fintype I]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (read : (x : D) → (i : I) → V i) (order : List I) (score : D → ℝ) (bound : ℕ → ℝ) (threshold : ℝ)
    (hThreshold : 0 ≤ threshold)
    (determinesScore : ∀ x y, (∀ i ∈ order.toFinset, read x i = read y i) → score x = score y)
    (pairwise : ∀ i < order.length, ∀ x y,
      (∀ k ∈ (order.take i).toFinset, read x k = read y k) →
      |historyAverage (observedValues read (order.take (i + 1)).toFinset) score x -
        historyAverage (observedValues read (order.take (i + 1)).toFinset) score y| ≤ bound i) :
    (open Classical in finiteAverage (fun x => if threshold ≤ finiteAverage score - score x then (1 : ℝ) else 0)) ≤
      Real.exp (-(threshold ^ 2) / (2 * (∑ i ∈ Finset.range order.length, bound i ^ 2))) := by
  let history (i : ℕ) := observedValues read (order.take i).toFinset
  apply finiteAverage_score_low_le_of_refiningHistory history score bound order.length threshold hThreshold
  · intro x y
    exact (observedValues_eq_iff read _ x y).mpr (by simp)
  · intro x y h
    apply determinesScore x y
    simpa only [history, List.take_length] using (observedValues_eq_iff read _ x y).mp h
  · intro i hi x y h
    apply (observedValues_eq_iff read _ x y).mpr
    intro k hk
    apply (observedValues_eq_iff read _ x y).mp h k
    rw [take_succ_toFinset_eq_insert hi]
    exact Finset.mem_insert_of_mem hk
  · intro i hi x y h
    exact pairwise i hi x y ((observedValues_eq_iff read _ x y).mp h)

end ObservationOrder

end MolloyReed.RandomClassColors
