import BSDCoefficientBound

/-! Effective error bounds for both tests, uniform in the elliptic curve. -/
namespace BSDMomentTail
open MeasureTheory Set Real BSDMomentSeries WeierstrassCurve
open scoped Real

theorem weight_log {a : ℝ} (ha : 0 < a) :
    |weight Real.log a| ≤ 4 / a^2 * exp (-a) := by
  let B := fun t => (2/a * exp (-(a/2))) * exp (-(a/2)*t)
  have hB : IntegrableOn B (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos ha)) 1).const_mul _
  have hle (t : ℝ) (ht : 1 < t) : ‖Real.log t * exp (-a*t)‖ ≤ B t := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht.le),
      Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have hlog := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one ht)
    have h : Real.log t ≤ 2/a * exp (a/2*(t-1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith [Real.add_one_le_exp (a/2*(t-1)), mul_le_mul_of_nonneg_right hlog ha.le]
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
    unfold B
    rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]
    congr 2
    ring
  unfold weight
  change ‖∫ t in Ioi (1 : ℝ), Real.log t * exp (-a*t)‖ ≤ _
  refine (norm_integral_le_of_norm_le hB (ae_restrict_of_forall_mem measurableSet_Ioi hle)).trans_eq ?_
  unfold B
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (half_pos ha)), mul_one]
  rw [show exp (-a) = exp (-(a/2)) * exp (-(a/2)) by rw [← exp_add]; congr 1; ring]
  field_simp
  ring

def Allow (w : ℝ → ℝ) := w = (fun _ => 1) ∨ w = Real.log

noncomputable def term (E : Affine ℚ) (w : ℝ → ℝ) (a : ℝ) (n : ℕ) :=
  (E.LFunction n : ℂ) * (weight w (a*n) : ℂ)

theorem bound (E : Affine ℚ) {w : ℝ → ℝ} (hw : Allow w) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ‖term E w a n‖ ≤ 4 / a^2 * exp (-(a/2))^n := by
  by_cases hn : n = 0
  · simp [term, hn]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := mul_pos ha hn'
  unfold term
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right (BSDCoefficientBound.bound_complex E n) (abs_nonneg _)).trans ?_
  rcases hw with rfl | rfl
  · rw [weight_one h, abs_of_pos (by positivity)]
    have he : ↑n * a ≤ 4 * exp (a*n/2) := by nlinarith [Real.add_one_le_exp (a*n/2)]
    calc
      _ = (↑n*a) * exp (-(a*n)) / a^2 := by field_simp
      _ ≤ (4 * exp (a*n/2)) * exp (-(a*n)) / a^2 := by gcongr
      _ = _ := by rw [mul_assoc, ← exp_add, div_mul_eq_mul_div]; congr 3; ring
  · refine (mul_le_mul_of_nonneg_left (weight_log h) (sq_nonneg _)).trans ?_
    rw [← mul_assoc, show (n : ℝ)^2*(4/(a*n)^2) = 4/a^2 by field_simp]
    gcongr
    nlinarith

noncomputable def error (a : ℝ) (N : ℕ) : ℝ :=
  (4 / a^2 * exp (-(a/2))^N) * (1 - exp (-(a/2)))⁻¹

theorem truncation (E : Affine ℚ) {w : ℝ → ℝ} (hw : Allow w) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ‖sum E w c - ∑ n ∈ Finset.range N, term E w (2*π*c) n‖ ≤ error (2*π*c) N := by
  let a := 2*π*c
  let q := exp (-(a/2))
  have ha : 0 < a := by unfold a; positivity
  have hq : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have hq' : 0 ≤ q := (exp_pos _).le
  have hgeom := summable_geometric_of_lt_one hq' hq
  have hs : Summable (term E w a) :=
    (hgeom.mul_left (4/a^2)).of_norm_bounded (bound E hw ha)
  have htail : Summable (fun n => ‖term E w a (n+N)‖) :=
    (summable_nat_add_iff N).mpr hs.norm
  change ‖(∑' n, term E w a n) - ∑ n ∈ Finset.range N, term E w a n‖ ≤ _
  rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm htail).trans ?_
  have hh := hgeom.mul_left (4/a^2 * q^N)
  refine (htail.tsum_le_tsum ?_ hh).trans_eq ?_
  · intro n
    refine (bound E hw ha (n+N)).trans_eq ?_
    change 4 / a^2 * q^(n+N) = _
    rw [add_comm, pow_add, ← mul_assoc]
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hq' hq]
    rfl

theorem nonzero (E : Affine ℚ) {w : ℝ → ℝ} (hw : Allow w) {c : ℝ} (hc : 0 < c) (N : ℕ)
    (hN : error (2*π*c) N < ‖∑ n ∈ Finset.range N, term E w (2*π*c) n‖) :
    sum E w c ≠ 0 := by
  intro hz
  have h := truncation E hw hc N
  rw [hz, zero_sub, norm_neg] at h
  exact hN.not_ge h

end BSDMomentTail
#print axioms BSDMomentTail.nonzero
#print axioms BSDMomentTail.bound
