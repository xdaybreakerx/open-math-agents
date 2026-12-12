import BSDAllResidueNorm

/-! Character formula for the good-reduction trace of a quadratic twist. -/
namespace BSDTwistTrace
open WeierstrassCurve Affine BSDResidueFieldNorm
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def rhs (W : Affine F) (x : F) :=
  x^3 + W.b₂/4*x^2 + W.b₄/2*x + W.b₆/4

omit [Fintype F] [DecidableEq F] in
theorem equation (W : Affine F) (x y : F) (h₂ : (2 : F) ≠ 0) :
    W.Equation x y ↔ (y + (W.a₁*x+W.a₃)/2)^2 = rhs W x := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2^2 by norm_num]; exact pow_ne_zero _ h₂
  rw [equation_iff']
  have he : (y + (W.a₁*x+W.a₃)/2)^2 - rhs W x =
      y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) := by
    simp only [rhs, b₂, b₄, b₆]
    field_simp
    ring
  rw [← he, sub_eq_zero]

omit [Fintype F] [DecidableEq F] in
private def fibers (W : Affine F) (h₂ : (2 : F) ≠ 0) :
    {xy : F × F // W.Equation xy.1 xy.2} ≃ Σ x : F, {y : F // y^2 = rhs W x} where
  toFun xy := ⟨xy.val.1, ⟨xy.val.2 + (W.a₁*xy.val.1+W.a₃)/2, (equation W _ _ h₂).mp xy.property⟩⟩
  invFun xy := ⟨(xy.1, xy.2.val - (W.a₁*xy.1+W.a₃)/2), (equation W _ _ h₂).mpr
    (by simp only [sub_add_cancel, xy.2.property])⟩
  left_inv := by rintro ⟨⟨x,y⟩,h⟩; simp
  right_inv := by rintro ⟨x,⟨y,h⟩⟩; simp

theorem trace_eq (W : Affine F) [W.IsElliptic] (h₂ : (2 : F) ≠ 0) :
    W.frobeniusTrace = -∑ x : F, quadraticChar F (rhs W x) := by
  have hc : ringChar F ≠ 2 := by
    intro h
    have he : (ringChar F : F) = 0 := ringChar.Nat.cast_ringChar
    rw [h, Nat.cast_ofNat] at he
    exact h₂ he
  have hs (a : F) : (Nat.card {y : F // y^2 = a} : ℤ) = quadraticChar F a + 1 := by
    simpa only [Set.toFinset_card, ← Nat.card_eq_fintype_card] using! quadraticChar_card_sqrts hc a
  rw [frobeniusTrace_eq, natCard_point_eq_natCard_affineSolutions_add_one,
    Nat.card_congr (fibers W h₂), Nat.card_sigma, Nat.cast_add, Nat.cast_sum]
  simp only [hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_one, ← Nat.card_eq_fintype_card]
  ring

omit [Fintype F] [DecidableEq F] in
theorem twist_rhs (W : Affine F) (d x : F) (h₂ : (2 : F) ≠ 0) :
    rhs (residueTwist W d) (d*x) = d^3 * rhs W x := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2^2 by norm_num]; exact pow_ne_zero _ h₂
  simp only [rhs, residueTwist, b₂, b₄, b₆]
  field_simp
  ring

theorem trace_twist (W : Affine F) [W.IsElliptic] (d : F) (hd : d ≠ 0) (h₂ : (2 : F) ≠ 0) :
    (residueTwist W d).frobeniusTrace = quadraticChar F d * W.frobeniusTrace := by
  let := residueTwist_elliptic W hd h₂
  rw [trace_eq _ h₂, trace_eq _ h₂, mul_neg, Finset.mul_sum]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ d hd)
  intro x
  change _ = quadraticChar F (rhs (residueTwist W d) (d*x))
  rw [twist_rhs W d x h₂, map_mul, map_pow, pow_succ, quadraticChar_sq_one hd, one_mul]

end BSDTwistTrace
#print axioms BSDTwistTrace.trace_twist
