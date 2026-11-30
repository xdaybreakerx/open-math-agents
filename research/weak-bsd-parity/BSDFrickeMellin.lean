import BSDParityFunctionalEquation
import BSDEllipticAbsoluteConvergence
import Mathlib.NumberTheory.LSeries.Injectivity
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

/-! A coefficient-matching cusp form with a Fricke eigenvalue supplies the
completed Hasse–Weil functional equation near the center. -/

namespace BSDFrickeMellin

open Asymptotics BSDParityFunctionalEquation Complex Filter HasseWeil MatrixGroups MeasureTheory
open IsDedekindDomain NumberField Set WeierstrassCurve
open UpperHalfPlane hiding I
open scoped Matrix ModularForm Real Topology

noncomputable abbrev vertical {Γ : Subgroup (GL (Fin 2) ℝ)} (f : CuspForm Γ 2) (t : ℝ) : ℂ :=
  f (ofComplex (Complex.I * (t : ℂ)))

/-- The weight-two Fricke relation on the positive imaginary axis. The sign
includes the minus from the weight-two slash action. -/
def FrickeReflection {Γ : Subgroup (GL (Fin 2) ℝ)} (N : ℕ) (f : CuspForm Γ 2) (ε : ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → vertical f (((N : ℝ) * t)⁻¹) = ε * (((N : ℝ) * t^2 : ℝ) : ℂ) * vertical f t

/-- The positive-determinant matrix defining the Fricke slash action. -/
noncomputable def frickeMatrix (N : ℕ) (hN : 0 < N) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; (N : ℝ), 0] (by
    have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simpa [Matrix.det_fin_two] using h)

private theorem det_frickeMatrix (N : ℕ) (hN : 0 < N) : (frickeMatrix N hN).det.val = (N : ℝ) := by
  change Matrix.det (!![0, -1; (N : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ) = (N : ℝ)
  simp [Matrix.det_fin_two]

/-- The eigenvalue of the weight-two Fricke slash action gives the negative
of that eigenvalue as the sign of the Mellin reflection. -/
theorem reflection_of_slashEigenvalue {Γ : Subgroup (GL (Fin 2) ℝ)} {N : ℕ}
    (hN : 0 < N) {f : CuspForm Γ 2} {w : ℂ}
    (hw : ((fun τ : ℍ => f τ) ∣[(2 : ℤ)] frickeMatrix N hN) = fun τ => w * f τ) :
    FrickeReflection N f (-w) := by
  intro t ht
  let g := frickeMatrix N hN
  let τ := ofComplex (Complex.I * (t : ℂ))
  have hNre : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd : 0 < g.det.val := (det_frickeMatrix N hN).symm ▸ hNre
  have hz : (↑τ : ℂ) = Complex.I * (t : ℂ) := by
    dsimp only [τ]
    rw [ofComplex_apply_of_im_pos (by simpa using ht)]
  have hdτ : denom g τ = (N : ℂ) * (Complex.I * (t : ℂ)) := by
    rw [hz]
    simp [g, frickeMatrix, denom]
  have hnτ : num g τ = -1 := by simp [g, frickeMatrix, num]
  have hNℂ : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have htℂ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hgs : g • τ = ofComplex (Complex.I * ((((N : ℝ) * t)⁻¹ : ℝ) : ℂ)) := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos hd, hnτ, hdτ, ofComplex_apply_of_im_pos (by
      simpa using (inv_pos.mpr (mul_pos hNre ht)))]
    change (-1 : ℂ) / ((N : ℂ) * (Complex.I * (t : ℂ))) =
      Complex.I * ((((N : ℝ) * t)⁻¹ : ℝ) : ℂ)
    push_cast
    field_simp [hNℂ, htℂ, I_ne_zero]
    rw [I_sq]
  have he := congrFun hw τ
  change (((fun τ : ℍ => f τ) ∣[(2 : ℤ)] g) τ) = w * vertical f t at he
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hd, ContinuousAlgEquiv.refl_apply,
    abs_of_pos hd, show g.det.val = (N : ℝ) from det_frickeMatrix N hN, hdτ, hgs] at he
  norm_num [zpow_neg] at he
  have hprod_ne : ((N : ℂ) * (Complex.I * (t : ℂ)))^2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hNℂ (mul_ne_zero I_ne_zero htℂ))
  have hh : vertical f (((N : ℝ) * t)⁻¹) * (N : ℂ) =
      w * vertical f t * ((N : ℂ) * (Complex.I * (t : ℂ)))^2 := by
    apply (div_eq_iff hprod_ne).mp
    simpa [div_eq_mul_inv, vertical] using he
  apply mul_right_cancel₀ hNℂ
  rw [hh, mul_pow, mul_pow, I_sq]
  push_cast
  ring

private noncomputable def normalizedKernel {Γ : Subgroup (GL (Fin 2) ℝ)}
    (N : ℕ) (f : CuspForm Γ 2) (t : ℝ) : ℂ :=
  vertical f ((Real.sqrt (N : ℝ))⁻¹ * t)

private theorem normalizedKernel_reflects {Γ : Subgroup (GL (Fin 2) ℝ)}
    {N : ℕ} (hN : 0 < N) {f : CuspForm Γ 2} {ε : ℂ} (hF : FrickeReflection N f ε)
    {t : ℝ} (ht : 0 < t) :
    normalizedKernel N f t⁻¹ = ε • ((t : ℂ)^(2 : ℂ) • normalizedKernel N f t) := by
  let q := Real.sqrt (N : ℝ)
  have hq : 0 < q := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hsq : q^2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hleft : (((N : ℝ) * (q⁻¹*t))⁻¹) = q⁻¹*t⁻¹ := by
    rw [← hsq]
    field_simp [hq.ne', ht.ne']
  have hright : (N : ℝ) * (q⁻¹*t)^2 = t^2 := by
    rw [← hsq]
    field_simp [hq.ne']
  change vertical f (q⁻¹*t⁻¹) = _
  rw [← hleft, hF _ (mul_pos (inv_pos.mpr hq) ht), hright]
  change ε * ((t^2 : ℝ) : ℂ) * vertical f (q⁻¹*t) =
    ε * ((t : ℂ)^(2 : ℂ) * vertical f (q⁻¹*t))
  rw [ofReal_pow, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast, mul_assoc]

/-- The normalized Mellin transform satisfies the functional equation on the
whole plane. The Mellin identities implement the substitution `t ↦ 1/t`. -/
theorem normalizedMellin_reflects {Γ : Subgroup (GL (Fin 2) ℝ)}
    {N : ℕ} (hN : 0 < N) {f : CuspForm Γ 2} {ε : ℂ} (hF : FrickeReflection N f ε) (s : ℂ) :
    mellin (normalizedKernel N f) (2-s) = ε * mellin (normalizedKernel N f) s := by
  let K := normalizedKernel N f
  have hInv := mellin_comp_inv K (s-2)
  rw [show -(s-2) = 2-s by ring] at hInv
  change mellin K (2-s) = ε * mellin K s
  calc
    mellin K (2-s) = mellin (fun t => K t⁻¹) (s-2) := hInv.symm
    _ = mellin (fun t : ℝ => ε • ((t : ℂ)^(2 : ℂ) • K t)) (s-2) := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact congrArg (fun z : ℂ => (t : ℂ)^(s-2-1) • z)
        (normalizedKernel_reflects hN hF (show 0 < t from ht))
    _ = ε * mellin K s := by
      rw [mellin_const_smul, mellin_cpow_smul, sub_add_cancel, smul_eq_mul]

private theorem mellinScale_eq_conductor {N : ℕ} (hN : 0 < N) (s : ℂ) :
    (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ)^(-s) = Complex.exp (Complex.log (N : ℂ) * (s/2)) := by
  have hR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hS : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hR
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_pos.mpr hS).ne'),
    ← ofReal_log (inv_nonneg.mpr hS.le), Real.log_inv, Real.log_sqrt hR.le,
    ofReal_neg, ofReal_div, ofReal_ofNat, ofReal_log hR.le, ofReal_natCast]
  congr 1
  ring

private theorem gammaFactor_ne_zero {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero
    (cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))))
    (Gamma_ne_zero_of_re_pos hs)

/-- At the artificial point value of the gamma factor at zero, global
pointwise reflection of the product would force `L 2 = 0`. -/
theorem completedProduct_no_global_reflection {N : ℕ} {L : ℂ → ℂ} {ε : ℂ} (hL : L 2 ≠ 0) :
    ¬ ∀ s : ℂ, (completionFactor N * L) (2-s) = ε * (completionFactor N * L) s := by
  intro h
  have h0 : completionFactor N 0 = 0 := by
    simp [completionFactor, Gammaℂ_def, Gamma_zero]
  have h2 : completionFactor N 2 ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (gammaFactor_ne_zero (by norm_num)) two_ne_zero)
  have hz := h 0
  change completionFactor N (2-0) * L (2-0) = ε * (completionFactor N 0 * L 0) at hz
  rw [sub_zero, h0, zero_mul, mul_zero] at hz
  exact (mul_ne_zero h2 hL) hz

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]

private theorem completionFactor_mul_hecke_eq_mellin {N : ℕ} (hN : 0 < N)
    (f : CuspForm Γ 2) {s : ℂ} (hs : 0 < s.re) :
    (completionFactor N * ModularForm.L (two_pos : (0 : ℤ) < 2) f) s =
      mellin (normalizedKernel N f) s := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpos := inv_pos.mpr (Real.sqrt_pos.mpr hN')
  have hm := mellin_comp_mul_left (vertical f) s hpos
  change mellin (normalizedKernel N f) s = _ at hm
  have hraw : mellin (vertical f) s = ModularForm.Λ (two_pos : (0 : ℤ) < 2) f s :=
    (congrFun (CuspForm.Λ_eq_mellin (two_pos : (0 : ℤ) < 2) f) s).symm
  rw [hm, mellinScale_eq_conductor hN, hraw]
  change Complex.exp (Complex.log (N : ℂ) * (s/2)) * (Gammaℂ s / 2) *
      (ModularForm.Λ (two_pos : (0 : ℤ) < 2) f s * (2 / Gammaℂ s)) = _
  rw [smul_eq_mul]
  field_simp [gammaFactor_ne_zero hs]

/-- The ordinary Hecke L-function, multiplied by the registered completion
factor, inherits the Fricke sign as a germ at `s = 1`. -/
theorem completedHecke_reflectsNearOne {N : ℕ} (hN : 0 < N) {f : CuspForm Γ 2}
    {ε : ℂ} (hF : FrickeReflection N f ε) :
    reflectsNearOne (completionFactor N * ModularForm.L (two_pos : (0 : ℤ) < 2) f) ε := by
  have hstrip : ∀ᶠ s in 𝓝[≠] (1 : ℂ), 0 < s.re ∧ s.re < 2 := by
    have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 2} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have h : ∀ᶠ s in 𝓝 (1 : ℂ), 0 < s.re ∧ s.re < 2 :=
      hopen.mem_nhds (by norm_num : (1 : ℂ) ∈ {s : ℂ | 0 < s.re ∧ s.re < 2})
    exact h.filter_mono nhdsWithin_le_nhds
  filter_upwards [hstrip] with s ⟨hs, hs'⟩
  have hr : 0 < (2-s).re := by rw [sub_re, show (2 : ℂ).re = 2 by norm_num]; linarith
  rw [completionFactor_mul_hecke_eq_mellin hN f hs, completionFactor_mul_hecke_eq_mellin hN f hr]
  exact normalizedMellin_reflects hN hF s

/-- Fourier coefficient agreement identifies the entire Hecke continuation
with the registered elliptic Dirichlet series on its full half-plane. -/
theorem matchedHecke_hasAnalyticContinuation
    (hconv : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H1)
    (E : Affine ℚ) [E.IsElliptic] {N : ℕ} (hN : 0 < N)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    letI : NeZero N := ⟨hN.ne'⟩
    HasAnalyticContinuation E (ModularForm.L (two_pos : (0 : ℤ) < 2) f) := by
  let : NeZero N := ⟨hN.ne'⟩
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L _ f
  refine ⟨hdiff.analyticAt, fun s hs => ?_⟩
  exact OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.eq_LSeries_of_summable (hconv E) hdiff
    (fun w hw => OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.hecke_eq_dirichlet_of_two_lt
      (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f _ hcoeff hw) hs

/-- The modular input for the analytic step consists of Fourier coefficient
agreement and the weight-two Fricke eigenform equation. -/
structure FrickeModel (E : Affine ℚ) where
  level : ℕ
  level_pos : 0 < level
  form : CuspForm ((CongruenceSubgroup.Gamma0 level).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2
  eigenvalue : ℂ
  qExpansion_eq : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 form).coeff n = (E.LFunction n : ℂ)
  slash_eq : ((fun τ : ℍ => form τ) ∣[(2 : ℤ)] frickeMatrix level level_pos) =
    fun τ => eigenvalue * form τ

/-- The Hecke continuation attached to a coefficient-matching Fricke model. -/
noncomputable def FrickeModel.continuation {E : Affine ℚ} (M : FrickeModel E) : ℂ → ℂ :=
  letI : NeZero M.level := ⟨M.level_pos.ne'⟩
  ModularForm.L (two_pos : (0 : ℤ) < 2) M.form

theorem FrickeModel.isContinuation
    (hconv : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H1)
    {E : Affine ℚ} [E.IsElliptic] (M : FrickeModel E) :
    HasAnalyticContinuation E M.continuation :=
  matchedHecke_hasAnalyticContinuation hconv E M.level_pos M.form M.qExpansion_eq

theorem FrickeModel.reflectsNearOne {E : Affine ℚ} (M : FrickeModel E) :
    BSDParityFunctionalEquation.reflectsNearOne
      (completionFactor M.level * M.continuation) (-M.eigenvalue) := by
  let : NeZero M.level := ⟨M.level_pos.ne'⟩
  exact completedHecke_reflectsNearOne M.level_pos (reflection_of_slashEigenvalue M.level_pos M.slash_eq)

/-- The first coefficient of the registered Euler product is one. -/
theorem registeredCoefficient_one (E : Affine ℚ) : E.LFunction 1 = 1 := by
  let q (p : HeightOneSpectrum (𝓞 ℚ)) := Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
  let f (p : HeightOneSpectrum (𝓞 ℚ)) :=
    (E.baseChange (p.adicCompletion ℚ)).localPowerSeries (p.adicCompletionIntegers ℚ)
  let : Northcott q := BSDResearch.local_card_northcott
  have hf (p : HeightOneSpectrum (𝓞 ℚ)) : (f p).constantCoeff = 1 := by
    simp [f, localPowerSeries]
  obtain ⟨s, hs⟩ := (ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q f hf 1).exists
  have hprod (s : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      (∏ p ∈ s, ArithmeticFunction.ofPowerSeries (q p) (f p)) 1 = 1 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      rw [Finset.prod_insert hp, ArithmeticFunction.mul_apply_one, ih, mul_one,
        ArithmeticFunction.ofPowerSeries_apply_one, hf]
  change _ = E.LFunction 1 at hs
  exact hs.symm.trans (hprod s)

/-- The registered L-series is nonzero along sufficiently large positive real
arguments, by the limit to its first Dirichlet coefficient. -/
theorem registeredL_eventually_ne_zero (E : Affine ℚ) [E.IsElliptic] :
    ∀ᶠ t : ℝ in atTop, E.LSeries (t : ℂ) ≠ 0 := by
  let c (n : ℕ) : ℂ := E.LFunction n
  have hsum : LSeriesSummable c (2 : ℂ) :=
    BSDEllipticAbsoluteConvergence.solution E 2 (by norm_num)
  have habs : LSeries.abscissaOfAbsConv c < ⊤ :=
    hsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hlimit := LSeries.tendsto_atTop habs
  rw [show c 1 = 1 by simp [c, registeredCoefficient_one E]] at hlimit
  exact hlimit.eventually_ne one_ne_zero

/-- An analytic continuation of the registered series has a finite
nonnegative central order. -/
theorem finite_central_order_of_continuation (E : Affine ℚ) [E.IsElliptic]
    {L : ℂ → ℂ} (hL : HasAnalyticContinuation E L) :
    ∃ a : ℕ, meromorphicOrderAt L 1 = a := by
  have hne : L ≠ 0 := by
    intro hz
    obtain ⟨t, ht, hnt⟩ := ((eventually_gt_atTop (3 / 2 : ℝ)).and
      (registeredL_eventually_ne_zero E)).exists
    have he := hL.2 (t : ℂ) (by simpa using ht)
    rw [hz] at he
    exact hnt he.symm
  have hfinite : analyticOrderAt L 1 ≠ ⊤ := fun h =>
    hne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (1 : ℂ) hL.1).mp h)
  cases h : analyticOrderAt L 1 with
  | top => exact (hfinite h).elim
  | coe a =>
    exact ⟨a, by simpa [h] using (hL.1 1).meromorphicOrderAt_eq⟩

/-- The Fricke sign is the parity of the order of any meromorphic
continuation of the registered Hasse–Weil series. -/
theorem FrickeModel.sign_eq_order_parity {E : Affine ℚ} [E.IsElliptic] (M : FrickeModel E)
    {L : ℂ → ℂ} (hL : HasMeromorphicContinuation E L)
    {a : ℕ} (ha : meromorphicOrderAt L 1 = a) : -M.eigenvalue = (-1 : ℂ)^a := by
  let hM := M.isContinuation BSDEllipticAbsoluteConvergence.solution
  have horder : meromorphicOrderAt M.continuation 1 = a :=
    (meromorphicOrderAt_congr (hM.hasMeromorphicContinuation.unique hL 1)).trans ha
  have hC := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_analyticAt_one M.level
  have hCne := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_one_ne_zero M.level
  exact sign_eq_neg_one_pow_order (hC.mul (hM.1 1))
    ((meromorphicOrderAt_mul_of_ne_zero hC hCne).trans horder) M.reflectsNearOne

end BSDFrickeMellin

#print axioms BSDFrickeMellin.completedHecke_reflectsNearOne
#print axioms BSDFrickeMellin.reflection_of_slashEigenvalue
#print axioms BSDFrickeMellin.matchedHecke_hasAnalyticContinuation
#print axioms BSDFrickeMellin.FrickeModel.reflectsNearOne
#print axioms BSDFrickeMellin.finite_central_order_of_continuation
#print axioms BSDFrickeMellin.FrickeModel.sign_eq_order_parity
