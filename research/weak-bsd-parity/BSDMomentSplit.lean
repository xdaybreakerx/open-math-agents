import BSDMomentWitness

/-! Fold central Mellin integrals at the symmetry point. -/
namespace BSDMomentSplit
open MeasureTheory Set BSDTwistMoments

def Reflects (f : ℝ → ℂ) (s : ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → f t⁻¹ = s * (t : ℂ)^2 * f t

theorem fold {f : ℝ → ℂ} {s : ℂ} (hs : Reflects f s) (hi : IntegrableOn f (Ioi 0)) :
    moment f = (1+s) * ∫ t in Ioi (1 : ℝ), f t := by
  have he := mellin_comp_inv ((Iio (1 : ℝ)).indicator f) (-1)
  rw [neg_neg] at he
  have hr : mellin ((Iio (1 : ℝ)).indicator f) 1 = ∫ t in Ioo (0 : ℝ) 1, f t := by
    simp only [mellin, sub_self, Complex.cpow_zero, one_smul]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  have hl : mellin (fun t : ℝ => (Iio (1 : ℝ)).indicator f t⁻¹) (-1) =
      s * ∫ t in Ioi (1 : ℝ), f t := by
    rw [← integral_const_mul]
    have hset : Ioi (1 : ℝ) = Ioi 0 ∩ Ioi 1 := (inter_eq_self_of_subset_right
      (Ioi_subset_Ioi zero_le_one)).symm
    rw [hset, ← setIntegral_indicator measurableSet_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    simp only [indicator, mem_Iio, mem_Ioi, inv_lt_one₀ ht']
    split
    · rw [hs t ht', show (-1 : ℂ)-1 = -(2 : ℂ) by norm_num, Complex.cpow_neg,
        show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, smul_eq_mul]
      have hn := Complex.ofReal_ne_zero.mpr ht'.ne'
      field_simp
    · simp
  rw [hr,hl] at he
  have h₁ := hi.mono_set (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1)
  have h₂ := hi.mono_set (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))
  unfold moment
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union (by exact disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy)
      measurableSet_Ioi h₁ h₂, integral_Ioc_eq_integral_Ioo, ← he]
  ring

theorem fold_log {f : ℝ → ℂ} {s : ℂ} (hs : Reflects f s)
    (hi : IntegrableOn (fun t => Real.log t • f t) (Ioi 0)) :
    logMoment f = (1-s) * ∫ t in Ioi (1 : ℝ), Real.log t • f t := by
  rw [sub_eq_add_neg]
  refine fold (f := fun t => Real.log t • f t) ?_ hi
  intro t ht
  dsimp only
  rw [Real.log_inv, hs t ht, Complex.real_smul, Complex.real_smul, Complex.ofReal_neg]
  ring

def Converges (f : ℝ → ℂ) : Prop :=
  IntegrableOn f (Ioi 0) ∧ IntegrableOn (fun t => Real.log t • f t) (Ioi 0)

theorem scaled {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c) (hi : Converges f) :
    Converges (fun t => f (c*t)) ∧
    moment (fun t => f (c*t)) = c⁻¹ • moment f ∧
    logMoment (fun t => f (c*t)) = c⁻¹ • logMoment f - Real.log c • (c⁻¹ • moment f) := by
  let g := fun t => Real.log t • f t
  have hi₁ : IntegrableOn (fun t => f (c*t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ hc, mul_zero]
    exact hi.1
  have hi₂ : IntegrableOn (fun t => g (c*t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ hc, mul_zero]
    exact hi.2
  have hi₃ : IntegrableOn (fun t => Real.log c • f (c*t)) (Ioi 0) := hi₁.smul (Real.log c)
  have he : EqOn (fun t => Real.log t • f (c*t))
      (fun t => g (c*t) - Real.log c • f (c*t)) (Ioi 0) := by
    intro t ht
    dsimp only [g]
    rw [Real.log_mul hc.ne' (ne_of_gt ht), add_smul, add_sub_cancel_left]
  refine ⟨⟨hi₁,(integrableOn_congr_fun he measurableSet_Ioi).mpr (hi₂.sub hi₃)⟩,?_,?_⟩
  · unfold moment
    rw [integral_comp_mul_left_Ioi _ _ hc, mul_zero]
  · unfold logMoment moment
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_sub hi₂ hi₃,
      integral_smul, integral_comp_mul_left_Ioi g _ hc, integral_comp_mul_left_Ioi f _ hc, mul_zero]

open WeierstrassCurve BSDFrickeMellin
open scoped ModularForm

theorem converges {E : Affine ℚ} (M : FrickeModel E) : Converges (vertical M.form) := by
  let : NeZero M.level := ⟨M.level_pos.ne'⟩
  let P := ModularForm.weakFEPair (two_pos : (0 : ℤ) < 2) M.form
  have hs := CuspForm.isStrongFEPair (two_pos : (0 : ℤ) < 2) M.form
  have hm := (mellin_hasDerivAt_of_isBigO_rpow (s := 1) (a := 2) (b := 0) P.hf_int
    (hs.hf_top _) (by norm_num) (hs.hf_zero _) (by norm_num)).1
  have hu : MellinConvergent P.f 1 := (hs.hasMellin 1).1
  change Converges P.f
  constructor
  · simpa [MellinConvergent] using hu
  · simpa [MellinConvergent] using hm

theorem rescaled_reflection {N : ℕ} (hN : 0 < N) {s : ℂ} {E : Affine ℚ}
    (M : FrickeModel E) (hr : FrickeReflection N M.form s) :
    Reflects (fun t => vertical M.form ((Real.sqrt (N : ℝ))⁻¹*t)) s := by
  intro t ht
  let q := Real.sqrt (N : ℝ)
  have hq : 0 < q := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hsq : q^2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hl : ((N : ℝ) * (q⁻¹*t))⁻¹ = q⁻¹*t⁻¹ := by
    rw [← hsq]
    field_simp [hq.ne', ht.ne']
  have hh : (N : ℝ) * (q⁻¹*t)^2 = t^2 := by
    rw [← hsq]
    field_simp [hq.ne']
  change vertical M.form (q⁻¹*t⁻¹) = s * (t : ℂ)^2 * vertical M.form (q⁻¹*t)
  rw [← hl, hr _ (mul_pos (inv_pos.mpr hq) ht), hh, Complex.ofReal_pow]

end BSDMomentSplit
#print axioms BSDMomentSplit.scaled
#print axioms BSDMomentSplit.converges
#print axioms BSDMomentSplit.fold
