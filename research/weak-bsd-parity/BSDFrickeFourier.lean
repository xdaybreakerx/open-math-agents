import BSDFrickeTranslate

/-! Fourier expansion and central sign of a quadratic character twist. -/
namespace BSDFrickeFourier
open WeierstrassCurve BSDFrickeMellin BSDFrickeTranslate MatrixGroups UpperHalfPlane
open scoped Matrix ModularForm Real Topology

variable {E T : Affine ℚ} (M : FrickeModel E) (MT : FrickeModel T)
variable {p : ℕ} [NeZero p]

private theorem period (N : ℕ) : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map
    (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  simp

private theorem qShift (j : ZMod p) (z : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 (shift z j.val p) ^ n =
    (ZMod.stdAddChar.mulShift (n : ZMod p)) j * Function.Periodic.qParam 1 z ^ n := by
  rw [AddChar.mulShift_apply, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
    ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← mul_pow]
  simp only [Function.Periodic.qParam, coe_shift, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 2
  ring

theorem weighted_eq (χ : MulChar (ZMod p) ℂ)
    (hshift : ∀ x : ZMod p, gaussSum χ (ZMod.stdAddChar.mulShift x) = χ x * gaussSum χ ZMod.stdAddChar)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → (T.LFunction n : ℂ) = χ n * (E.LFunction n : ℂ))
    (z : ℍ) : weighted M χ z = gaussSum χ ZMod.stdAddChar * MT.form z := by
  let : NeZero M.level := ⟨M.level_pos.ne'⟩
  let : NeZero MT.level := ⟨MT.level_pos.ne'⟩
  have ht (j : ZMod p) := (ModularForm.hasSum_qExpansion M.form one_pos (period M.level)
    (shift z j.val p)).mul_left (χ j)
  have ha := hasSum_sum (s := Finset.univ) fun j _ => ht j
  have hb := (ModularForm.hasSum_qExpansion MT.form one_pos (period MT.level) z).mul_left
    (gaussSum χ ZMod.stdAddChar)
  refine ha.unique (hb.congr_fun ?_)
  intro n
  have hc : (qExpansion 1 MT.form).coeff n = χ n * (qExpansion 1 M.form).coeff n := by
    cases n with
    | zero =>
      rw [CuspFormClass.qExpansion_coeff_zero MT.form one_pos (period MT.level),
        CuspFormClass.qExpansion_coeff_zero M.form one_pos (period M.level), mul_zero]
    | succ n =>
      rw [MT.qExpansion_eq _ (by omega), M.qExpansion_eq _ (by omega), hcoeff _ (by omega)]
  simp only [hc, qShift]
  rw [show gaussSum χ ZMod.stdAddChar * (χ n * (qExpansion 1 M.form).coeff n *
      Function.Periodic.qParam 1 z ^ n) =
      (χ n * gaussSum χ ZMod.stdAddChar) * ((qExpansion 1 M.form).coeff n *
      Function.Periodic.qParam 1 z ^ n) by ring, ← hshift]
  unfold gaussSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end BSDFrickeFourier
#print axioms BSDFrickeFourier.weighted_eq

namespace BSDFrickeFourier
open WeierstrassCurve BSDFrickeMellin BSDFrickeTranslate MatrixGroups UpperHalfPlane
open BSDParityFunctionalEquation
open scoped Matrix ModularForm Real Topology

variable {E T : Affine ℚ} (M : FrickeModel E) (MT : FrickeModel T)
variable {p : ℕ} [NeZero p]

theorem twisted_reflection (χ : MulChar (ZMod p) ℂ) (hχ : χ.IsQuadratic) (hshift : ∀ x : ZMod p, gaussSum χ (ZMod.stdAddChar.mulShift x) = χ x * gaussSum χ ZMod.stdAddChar)
    (hG : gaussSum χ ZMod.stdAddChar ≠ 0)
    (hN : χ (-(M.level : ZMod p)) = 1)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → (T.LFunction n : ℂ) = χ n * (E.LFunction n : ℂ)) :
    FrickeReflection (M.level*p^2) MT.form (-M.eigenvalue) := by
  intro t ht
  let N := M.level*p^2
  have hpos : 0 < N := mul_pos M.level_pos (pow_pos (NeZero.pos p) 2)
  let z := ofComplex (Complex.I * (t : ℂ))
  have hz : (z : ℂ) = Complex.I * (t : ℂ) := by
    dsimp only [z]
    rw [ofComplex_apply_of_im_pos (by simpa using ht)]
  have h := weighted_transform M χ hχ hN z
  rw [weighted_eq M MT χ hshift hcoeff, weighted_eq M MT χ hshift hcoeff] at h
  have hNre : 0 < (N : ℝ) := by exact_mod_cast hpos
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hw : frickeMatrix N hpos • z = ofComplex (Complex.I * ((((N : ℝ) * t)⁻¹ : ℝ) : ℂ)) := by
    apply UpperHalfPlane.ext
    rw [fricke_arg, hz, ofComplex_apply_of_im_pos (by simpa using (inv_pos.mpr (mul_pos hNre ht)))]
    push_cast
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
  apply mul_left_cancel₀ hG
  change _ * MT.form (ofComplex (Complex.I * ((((N : ℝ) * t)⁻¹ : ℝ) : ℂ))) =
    _ * (-M.eigenvalue * (((N : ℝ) * t^2 : ℝ) : ℂ) * MT.form z)
  rw [← hw, h, hz, mul_pow, Complex.I_sq]
  push_cast
  unfold N
  push_cast
  ring

/-- The level of the supplied twist form need not be known to be N*p². -/
theorem sign_preserved_general [T.IsElliptic] (χ : MulChar (ZMod p) ℂ) (hχ : χ.IsQuadratic)
    (hshift : ∀ x : ZMod p, gaussSum χ (ZMod.stdAddChar.mulShift x) = χ x * gaussSum χ ZMod.stdAddChar)
    (hG : gaussSum χ ZMod.stdAddChar ≠ 0) (hN : χ (-(M.level : ZMod p)) = 1)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → (T.LFunction n : ℂ) = χ n * (E.LFunction n : ℂ)) :
    -M.eigenvalue = -MT.eigenvalue := by
  let : NeZero MT.level := ⟨MT.level_pos.ne'⟩
  let N := M.level*p^2
  have hpos : 0 < N := mul_pos M.level_pos (pow_pos (NeZero.pos p) 2)
  have hMT := MT.isContinuation BSDEllipticAbsoluteConvergence.solution
  obtain ⟨a, ha⟩ := finite_central_order_of_continuation T hMT
  have hC := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_analyticAt_one N
  have hCne := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_one_ne_zero N
  rw [MT.sign_eq_order_parity hMT.hasMeromorphicContinuation ha]
  exact sign_eq_neg_one_pow_order (hC.mul (hMT.1 1))
    ((meromorphicOrderAt_mul_of_ne_zero hC hCne).trans ha)
    (completedHecke_reflectsNearOne hpos (twisted_reflection M MT χ hχ hshift hG hN hcoeff))

private theorem gauss_shift [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (hχ : χ.IsQuadratic) (hne : χ ≠ 1) (a : ZMod p) :
    gaussSum χ (ZMod.stdAddChar.mulShift a) = χ a * gaussSum χ ZMod.stdAddChar := by
  by_cases ha : a = 0
  · rw [ha, AddChar.mulShift_zero, gaussSum_one_right hne, χ.map_zero, zero_mul]
  · simpa only [hχ.inv, Units.val_mk0] using gaussSum_mulShift_eq χ ZMod.stdAddChar (Units.mk0 a ha)

theorem sign_preserved [Fact p.Prime] [T.IsElliptic] (χ : MulChar (ZMod p) ℂ) (hχ : χ.IsQuadratic)
    (hne : χ ≠ 1) (hN : χ (-(M.level : ZMod p)) = 1)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → (T.LFunction n : ℂ) = χ n * (E.LFunction n : ℂ)) :
    -M.eigenvalue = -MT.eigenvalue := by
  have hG := gaussSum_ne_zero_of_nontrivial
    (by rw [ZMod.card]; exact_mod_cast (Fact.out : p.Prime).ne_zero :
      (Fintype.card (ZMod p) : ℂ) ≠ 0) hne (ZMod.isPrimitive_stdAddChar p)
  exact sign_preserved_general M MT χ hχ (gauss_shift χ hχ hne) hG hN hcoeff

end BSDFrickeFourier
#print axioms BSDFrickeFourier.sign_preserved
