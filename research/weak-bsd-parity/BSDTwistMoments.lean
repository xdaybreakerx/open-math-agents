import BSDLocalSigns

/-! Central moments of translates of the original form, with no twist form in the test. -/
namespace BSDTwistMoments
open WeierstrassCurve BSDFrickeMellin BSDFrickeTranslate BSDFrickeFourier BSDQuadraticTwist
open BSDGoodComparison BSDLocalSigns Complex UpperHalfPlane MeasureTheory
open scoped ModularForm Real Topology

noncomputable def moment (f : ℝ → ℂ) : ℂ := ∫ t in Set.Ioi (0 : ℝ), f t
noncomputable def logMoment (f : ℝ → ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.log t • f t

variable {E T : Affine ℚ} (M : FrickeModel E) (MT : FrickeModel T)

theorem value :
    moment (vertical MT.form) = mellin (vertical MT.form) 1 := by
  simp [moment, mellin]

theorem derivative :
    logMoment (vertical MT.form) = deriv (mellin (vertical MT.form)) 1 := by
  let : NeZero MT.level := ⟨MT.level_pos.ne'⟩
  let P := ModularForm.weakFEPair (two_pos : (0 : ℤ) < 2) MT.form
  have hs := CuspForm.isStrongFEPair (two_pos : (0 : ℤ) < 2) MT.form
  have hm := (mellin_hasDerivAt_of_isBigO_rpow (s := 1) (a := 2) (b := 0) P.hf_int
    (hs.hf_top _) (by norm_num) (hs.hf_zero _) (by norm_num)).2
  change logMoment P.f = deriv (mellin P.f) 1
  rw [hm.deriv]
  simp [logMoment, mellin]

theorem order :
    meromorphicOrderAt MT.continuation 1 = meromorphicOrderAt (mellin (vertical MT.form)) 1 := by
  let : NeZero MT.level := ⟨MT.level_pos.ne'⟩
  let C : ℂ → ℂ := fun s => 2 / Gammaℂ s
  have hc : Differentiable ℂ C := by simp only [C, div_eq_mul_inv]; fun_prop
  have hne : C 1 ≠ 0 := by
    apply div_ne_zero two_ne_zero
    rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))))
      (Gamma_ne_zero_of_re_pos (by norm_num))
  have he : MT.continuation = C * mellin (vertical MT.form) := by
    funext s
    change ModularForm.Λ (two_pos : (0 : ℤ) < 2) MT.form s * C s = C s * _
    rw [CuspForm.Λ_eq_mellin, mul_comm]
  rw [he]
  exact meromorphicOrderAt_mul_of_ne_zero (hc.analyticAt 1) hne

theorem low_of_moments (hn : moment (vertical MT.form) ≠ 0 ∨ logMoment (vertical MT.form) ≠ 0) :
    meromorphicOrderAt MT.continuation 1 = 0 ∨ meromorphicOrderAt MT.continuation 1 = 1 := by
  let : NeZero MT.level := ⟨MT.level_pos.ne'⟩
  have ha : AnalyticAt ℂ (mellin (vertical MT.form)) 1 := by
    have h := (CuspForm.differentiable_Λ (two_pos : (0 : ℤ) < 2) MT.form).analyticAt 1
    rw [CuspForm.Λ_eq_mellin] at h
    exact h
  rw [order, ha.meromorphicOrderAt_eq]
  rw [value, derivative] at hn
  by_cases hz : mellin (vertical MT.form) 1 = 0
  · right
    rw [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz (hn.resolve_left (not_ne_iff.mpr hz))]
    rfl
  · left
    rw [ha.analyticOrderAt_eq_zero.mpr hz]
    rfl

noncomputable def kernel (d : ℕ) [NeZero d] (t : ℝ) : ℂ :=
  weighted M (BSDJacobiTwist.character d) (ofComplex (Complex.I * t))

def Nonvanishing (d : ℕ) [NeZero d] : Prop :=
  moment (kernel M d) ≠ 0 ∨ logMoment (kernel M d) ≠ 0

theorem low_twist {d : ℕ} [NeZero d] (hsf : Squarefree d) (h8 : d ≡ 1 [MOD 8])
    (hs : SplitOutsideGood E d) (hn : Nonvanishing M d)
    (N : FrickeModel (twist E (d : ℚ))) [E.IsElliptic] :
    meromorphicOrderAt N.continuation 1 = 0 ∨ meromorphicOrderAt N.continuation 1 = 1 := by
  let G := gaussSum (BSDJacobiTwist.character d) ZMod.stdAddChar
  have he : kernel M d = fun t => G * vertical N.form t := by
    funext t
    exact weighted_eq M N _ (BSDJacobiTwist.shift hsf (BSDJacobiTwist.odd h8))
      (fun n _ => BSDSquarefreeComparison.coefficients d hsf h8 hs n) _
  apply low_of_moments
  unfold Nonvanishing at hn
  rw [he] at hn
  rcases hn with h | h
  · left
    intro hz
    apply h
    unfold moment at *
    rw [integral_const_mul, hz, mul_zero]
  · right
    intro hz
    apply h
    unfold logMoment at *
    simp only [Complex.real_smul, mul_left_comm _ G]
    simp only [Complex.real_smul] at hz
    rw [integral_const_mul, hz, mul_zero]

end BSDTwistMoments
#print axioms BSDTwistMoments.low_twist
#print axioms BSDTwistMoments.low_of_moments
