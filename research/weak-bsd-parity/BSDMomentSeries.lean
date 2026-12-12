import BSDMomentSplit

/-! Integrating an exponentially convergent Fourier expansion with a slowly growing weight. -/
namespace BSDMomentSeries
open MeasureTheory Set Real
open scoped Topology

noncomputable def weight (w : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), w t * exp (-a*t)

theorem weight_one {a : ℝ} (ha : 0 < a) :
    weight (fun _ => 1) a = exp (-a) / a := by
  simp only [weight, one_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha), mul_one, neg_div_neg_eq]

variable {a : ℝ} {b : ℕ → ℂ} {w : ℝ → ℝ} {g : ℝ → ℂ}

theorem series (ha : 0 < a) (hb : b 0 = 0)
    (hw : ContinuousOn w (Ioi 1)) (hw' : ∀ t : ℝ, 1 < t → |w t| ≤ t)
    (hg : ∀ t : ℝ, 0 < t → HasSum (fun n : ℕ => b n * (exp (-(a*n)*t) : ℂ)) (g t)) :
    HasSum (fun n : ℕ => b n * (weight w (a*n) : ℂ)) (∫ t in Ioi (1 : ℝ), w t • g t) := by
  let B := fun n : ℕ => ‖b n‖ * exp (-(a*n)*(1/2))
  let H := fun t : ℝ => t * exp (-(a/2)*t)
  let F := fun (n : ℕ) (t : ℝ) => b n * ((w t * exp (-(a*n)*t) : ℝ) : ℂ)
  have hs : Summable B := by
    simpa only [B, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)] using
      (hg (1/2) (by norm_num)).summable.norm
  have hi : IntegrableOn H (Ioi 1) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1)
      (by norm_num) (by norm_num) (half_pos ha)
    simpa only [H, Real.rpow_one] using h.mono_set (Ioi_subset_Ioi zero_le_one)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ioi 1)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    unfold F
    fun_prop
  have hbound (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)), ‖F n t‖ ≤ B n * H t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 1 < t at ht
    by_cases hn : n = 0
    · simp [hn, F, hb, B]
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hle : -(a*n)*t ≤ -(a*n)*(1/2) + -(a/2)*t := by
      have h₁ : 0 ≤ (n : ℝ)*t - n := by nlinarith
      have h₂ : 0 ≤ (n : ℝ)*t - t := by nlinarith
      nlinarith [mul_nonneg ha.le h₁, mul_nonneg ha.le h₂]
    simp only [F, B, H, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (exp_pos _)]
    have he := Real.exp_le_exp.mpr hle
    rw [Real.exp_add] at he
    calc
      _ ≤ ‖b n‖ * (t * (exp (-(a*n)*(1/2)) * exp (-(a/2)*t))) := by
        gcongr
        exact hw' t ht
      _ = _ := by ring
  have hlim : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)), HasSum (fun n => F n t) (w t • g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply ((hg t (lt_trans zero_lt_one ht)).const_smul (w t)).congr_fun
    intro n
    simp only [F, Complex.ofReal_mul, Complex.real_smul]
    ring
  have hu := hasSum_integral_of_dominated_convergence (fun n t => B n * H t) hm hbound
    (Filter.Eventually.of_forall fun t => hs.mul_right (H t))
    (by simp only [tsum_mul_right]; exact hi.const_mul _) hlim
  simpa only [F, weight, integral_const_mul, integral_complex_ofReal] using hu

open WeierstrassCurve BSDFrickeMellin UpperHalfPlane MatrixGroups
open scoped ModularForm Real Matrix

variable {E : Affine ℚ} (M : FrickeModel E)

theorem expansion {c : ℝ} (hc : 0 < c) (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (E.LFunction n : ℂ) * (Real.exp (-(2*π*c*n)*t) : ℂ))
      (vertical M.form (c*t)) := by
  let z := ofComplex (Complex.I * ((c*t : ℝ) : ℂ))
  have hz : (z : ℂ) = Complex.I * ((c*t : ℝ) : ℂ) :=
    by unfold z; rw [ofComplex_apply_of_im_pos (by simpa using mul_pos hc ht)]
  let : NeZero M.level := ⟨M.level_pos.ne'⟩
  have hp : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 M.level).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 M.level : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  refine (ModularForm.hasSum_qExpansion M.form one_pos hp z).congr_fun ?_
  intro n
  have he : (qExpansion 1 M.form).coeff n = (E.LFunction n : ℂ) := by
    cases n with
    | zero => rw [CuspFormClass.qExpansion_coeff_zero M.form one_pos hp]; simp
    | succ n => exact M.qExpansion_eq _ (by omega)
  simp only [he, Function.Periodic.qParam, hz, ← Complex.exp_nat_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring_nf
  simp [Complex.I_sq]

noncomputable def sum (E : Affine ℚ) (w : ℝ → ℝ) (c : ℝ) : ℂ :=
  ∑' n : ℕ, (E.LFunction n : ℂ) * (weight w (2*π*c*n) : ℂ)

theorem sum_eq {c : ℝ} (hc : 0 < c) (hw : ContinuousOn w (Ioi 1))
    (hw' : ∀ t : ℝ, 1 < t → |w t| ≤ t) :
    sum E w c = ∫ t in Ioi (1 : ℝ), w t • vertical M.form (c*t) :=
  (series (a := 2*π*c) (g := fun t => vertical M.form (c*t)) (b := fun n => (E.LFunction n : ℂ))
    (by positivity) (by simp) hw hw' (expansion M hc)).tsum_eq

open BSDMomentSplit BSDTwistMoments

def Pass (E : Affine ℚ) (s : ℂ) (c : ℝ) : Prop :=
  (1+s) * sum E (fun _ => 1) c ≠ 0 ∨ (1-s) * sum E Real.log c ≠ 0

theorem low_of_series {N : ℕ} (hN : 0 < N) {s : ℂ} (hr : FrickeReflection N M.form s)
    (hp : Pass E s (Real.sqrt (N : ℝ))⁻¹) :
    meromorphicOrderAt M.continuation 1 = 0 ∨ meromorphicOrderAt M.continuation 1 = 1 := by
  let c := (Real.sqrt (N : ℝ))⁻¹
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨hi,hv,hd⟩ := scaled hc (converges M)
  have he := rescaled_reflection hN M hr
  have hm := fold he hi.1
  have hl := fold_log he hi.2
  have h₁ : sum E (fun _ => 1) c = ∫ t in Ioi (1 : ℝ), vertical M.form (c*t) := by
    rw [sum_eq M hc continuousOn_const (by intro t ht; simpa using ht.le)]
    simp
  have h₂ : sum E Real.log c = ∫ t in Ioi (1 : ℝ), Real.log t • vertical M.form (c*t) := by
    refine sum_eq M hc (Real.continuousOn_log.mono (fun t ht =>
      ne_of_gt (lt_trans zero_lt_one ht))) ?_
    intro t ht
    rw [abs_of_nonneg (Real.log_nonneg ht.le)]
    linarith [Real.log_le_sub_one_of_pos (lt_trans zero_lt_one ht)]
  apply low_of_moments
  by_contra! hz
  rcases hp with hp | hp
  · apply hp
    rw [h₁, ← hm, hv, hz.1, smul_zero]
  · apply hp
    rw [h₂, ← hl, hd, hz.1, hz.2, smul_zero, smul_zero, sub_zero]

end BSDMomentSeries
#print axioms BSDMomentSeries.low_of_series
#print axioms BSDMomentSeries.sum_eq
#print axioms BSDMomentSeries.series
