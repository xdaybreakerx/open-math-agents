import BSDMomentTail

/-! Comparing central weights by rescaling around the lower endpoint. -/
namespace BSDFirstTerm
open Real MeasureTheory Set BSDMomentTail BSDMomentSeries WeierstrassCurve
open scoped Real
variable {w : ℝ → ℝ} {a : ℝ}

theorem positive (hw : Allow w) {x : ℝ} (hx : 1 < x) : 0 < w x := by
  rcases hw with rfl|rfl
  · exact one_pos
  · exact Real.log_pos hx

theorem int_weight (hw : Allow w) (ha : 0 < a) :
    IntegrableOn (fun t => w t * exp (-a*t)) (Ioi 1) := by
  rcases hw with rfl|rfl
  · simpa using integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 1
  have hi : IntegrableOn (fun x : ℝ => x * exp (-a*x)) (Ioi 1) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1)
      (by norm_num) (by norm_num) ha
    simpa using h.mono_set (Ioi_subset_Ioi zero_le_one)
  apply hi.mono'
  · exact ((Real.continuousOn_log.mono (show Ioi (1 : ℝ) ⊆ {0}ᶜ from
      fun _ h => ne_of_gt (lt_trans zero_lt_one h))).mul
      (by fun_prop : ContinuousOn (fun x => exp (-a*x)) (Ioi 1))).aestronglyMeasurable measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 1 < x at hx
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.log_pos hx) (exp_pos _))]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hx)])
    (exp_pos _).le

theorem weight_pos (hw : Allow w) (ha : 0 < a) : 0 < weight w a := by
  have hp (x : ℝ) (hx : 1 < x) : 0 < w x * exp (-a*x) := mul_pos (positive hw hx) (exp_pos _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (hp x hx).le)) (int_weight hw ha)).mpr ?_
  have h := IsOpen.measure_pos volume (isOpen_Ioi (a := (1 : ℝ))) nonempty_Ioi
  exact h.trans_le (measure_mono fun x hx => ⟨(hp x hx).ne',hx⟩)

theorem weight_scale (hw : Allow w) (ha : 0 < a) {r : ℝ} (hr : 1 ≤ r) :
    weight w (a*r) ≤ r⁻¹ * exp (-a*(r-1)) * weight w a := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  let u := fun x : ℝ => 1 + r⁻¹ * (x-1)
  have hu (x : ℝ) (hx : 1 < x) : 1 < u x := lt_add_of_pos_right _ (by positivity)
  have him : u '' Ioi 1 = Ioi 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hu x hx
    · intro hy
      change 1 < y at hy
      refine ⟨1+r*(y-1),lt_add_of_pos_right (1 : ℝ) (mul_pos hr' (sub_pos.mpr hy)),?_⟩
      unfold u
      field_simp
      ring
  have hi : InjOn u (Ioi 1) := by
    intro x _ y _ he
    exact sub_left_inj.mp (mul_left_cancel₀ (inv_ne_zero hr'.ne') (add_left_cancel he))
  have hd (x : ℝ) (_ : x ∈ Ioi 1) : HasDerivWithinAt u r⁻¹ (Ioi 1) x := by
    simpa [u] using ((((hasDerivAt_id' x).sub_const 1).const_mul r⁻¹).const_add 1).hasDerivWithinAt
  have he := integral_image_eq_integral_abs_deriv_smul (f' := fun _ => r⁻¹) measurableSet_Ioi hd hi
    (fun t => w t * exp (-(a*r)*t))
  rw [him] at he
  unfold weight
  rw [he, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((int_weight hw ha).const_mul _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (abs_nonneg _) (mul_pos (positive hw (hu x hx)) (exp_pos _)).le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 1 < x at hx
  have hux : u x ≤ x := by
    unfold u
    nlinarith [mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr) (sub_nonneg.mpr hx.le)]
  have hwx : w (u x) ≤ w x := by
    rcases hw with rfl|rfl
    · exact le_rfl
    · exact Real.log_le_log (lt_trans zero_lt_one (hu x hx)) hux
  have heq : -(a*r)*u x = -a*(r-1) + -a*x := by unfold u; field_simp; ring
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hr'), heq, Real.exp_add]
  calc
    _ ≤ r⁻¹ * (w x * (exp (-a*(r-1))*exp (-a*x))) := by gcongr
    _ = _ := by ring

theorem term_bound (E : Affine ℚ) (hw : Allow w) (ha : 0 < a) (n : ℕ) :
    ‖term E w a (n+1)‖ ≤ (n+1 : ℝ) * exp (-a)^n * weight w a := by
  have h : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by simp
  have hpos := zero_lt_one.trans_le h
  have hne := weight_pos hw (mul_pos ha hpos)
  unfold term
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hne]
  refine (mul_le_mul (BSDCoefficientBound.bound_complex E _) (weight_scale hw ha h)
    hne.le (sq_nonneg _)).trans_eq ?_
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_comm (-a), Real.exp_nat_mul]
  field_simp

set_option maxHeartbeats 600000 in
theorem nonzero (E : Affine ℚ) (hw : Allow w) (ha : 0 < a) (hq : 2⁻¹ < (1 - exp (-a))^2) :
    (∑' n, term E w a n) ≠ 0 := by
  let q := exp (-a)
  let b := weight w a
  let f := fun n : ℕ => term E w a (n+1)
  have hb : 0 < b := weight_pos hw ha
  have hq' : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (by linarith)
  have hg : HasSum (fun n : ℕ => (n+1 : ℝ) * q^n * b) (1 / (1-q)^2 * b) := by
    simpa using (hasSum_choose_mul_geometric_of_norm_lt_one 1 hq').mul_right b
  have hn : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (term_bound E hw ha) hg.summable
  have htotal := (hn.tsum_le_tsum (term_bound E hw ha) hg.summable).trans_eq hg.tsum_eq
  have hf := hn.of_norm
  have ht : Summable (term E w a) := (summable_nat_add_iff 1).mp hf
  have hz : term E w a 0 = 0 := by simp [term]
  have hone : f 0 = (b : ℂ) := by simp [f, term, BSDFrickeMellin.registeredCoefficient_one, b]
  intro hzero
  have hsub := ht.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, hz, zero_add, hzero] at hsub
  change ∑' n, f n = 0 at hsub
  rw [← hf.sum_add_tsum_nat_add 1, Finset.sum_range_one, hone] at hsub
  have he := norm_tsum_le_tsum_norm (f := fun n : ℕ => f (n+1)) ((summable_nat_add_iff 1).mpr hn)
  rw [eq_neg_of_add_eq_zero_right hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hb] at he
  rw [← hn.sum_add_tsum_nat_add 1, Finset.sum_range_one, hone, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hb] at htotal
  have hlt : 1 / (1-q)^2 < 2 := (div_lt_iff₀ (by unfold q; linarith)).mpr (by unfold q; linarith)
  linarith only [htotal, he, mul_lt_mul_of_pos_right hlt hb]

end BSDFirstTerm
#print axioms BSDFirstTerm.nonzero
#print axioms BSDFirstTerm.weight_scale
