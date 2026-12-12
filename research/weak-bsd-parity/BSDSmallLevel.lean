import BSDFirstTerm
import Mathlib.Analysis.Real.Pi.Bounds

/-! At levels at most 26 the first coefficient rules out order two or higher. -/
namespace BSDSmallLevel
open Real BSDMomentSeries BSDMomentTail BSDFrickeMellin WeierstrassCurve HasseWeil
open scoped Real

theorem decay {a : ℝ} (ha : 1.23 ≤ a) : 2⁻¹ < (1-exp (-a))^2 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.23) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : 3.42 < exp a := lt_of_lt_of_le (by linarith) (Real.exp_le_exp.mpr ha)
  have hu : exp (-a) < 0.2925 := by
    rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos a)]
    linarith
  nlinarith [sq_nonneg (exp (-a) - 0.2925)]

theorem rate {N : ℕ} (hN : 0 < N) (h : N ≤ 26) :
    1.23 ≤ 2*π*(Real.sqrt (N : ℝ))⁻¹ := by
  have hn : (N : ℝ) ≤ 26 := by exact_mod_cast h
  have ht : Real.sqrt (N : ℝ) ≤ 5.1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith [Real.pi_gt_d2]

theorem pass (E : Affine ℚ) (s : ℂ) {N : ℕ} (hN : 0 < N) (h : N ≤ 26) :
    Pass E s (Real.sqrt (N : ℝ))⁻¹ := by
  have hr := rate hN h
  have h₀ : 0 < 2*π*(Real.sqrt (N : ℝ))⁻¹ := by linarith
  have h₁ : ∀ w, Allow w → BSDMomentSeries.sum E w (Real.sqrt (N : ℝ))⁻¹ ≠ 0 :=
    fun _ hw => BSDFirstTerm.nonzero E hw h₀ (decay hr)
  by_cases hs : 1+s = 0
  · have ht : 1-s ≠ 0 := by rw [eq_neg_of_add_eq_zero_right hs]; norm_num
    exact Or.inr (mul_ne_zero ht (h₁ _ (Or.inr rfl)))
  · exact Or.inl (mul_ne_zero hs (h₁ _ (Or.inl rfl)))

theorem order {E : Affine ℚ} [E.IsElliptic] (M : FrickeModel E) (h : M.level ≤ 26)
    {L : ℂ → ℂ} (hL : HasMeromorphicContinuation E L) :
    meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1 := by
  have hm := M.isContinuation BSDEllipticAbsoluteConvergence.solution
  rw [meromorphicOrderAt_congr (hL.unique hm.hasMeromorphicContinuation 1)]
  exact low_of_series M M.level_pos (reflection_of_slashEigenvalue M.level_pos M.slash_eq)
    (pass E _ M.level_pos h)

end BSDSmallLevel
#print axioms BSDSmallLevel.order
