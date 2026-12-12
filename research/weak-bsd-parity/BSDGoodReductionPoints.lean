import BSDPadicHilbertNorm
import BSDValuedReductionPoints

/-! Lifting points on a nonsingular Weierstrass reduction over a residue field. -/

namespace BSDGoodReductionPoints

open WeierstrassCurve Affine Polynomial
open scoped Padic Polynomial Projective

variable {p : ℕ} [Fact p.Prime]

local notation "I" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "res" => (PadicInt.toZMod : I →+* ZMod p)

/-- A nonsingular special fibre forces the generic fibre to be elliptic. -/
theorem genericFibre_isElliptic (W : Affine I) [(W.map res).IsElliptic] :
    (W.map (algebraMap I K)).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr fun h => (W.map res).isUnit_Δ.ne_zero ?_⟩
  rw [map_Δ] at h ⊢
  rw [(FaithfulSMul.algebraMap_injective I K) (h.trans (map_zero _).symm), map_zero]

private theorem norm_of_residue_zero (a : I) (ha : res a = 0) : ‖algebraMap I K a‖ < 1 := by
  change ‖a‖ < 1
  rwa [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]

private theorem norm_of_residue_ne_zero (a : I) (ha : res a ≠ 0) : ‖algebraMap I K a‖ = 1 := by
  change ‖a‖ = 1
  rw [← PadicInt.isUnit_iff, ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  exact ha

/-- Every nonsingular affine point on the reduced equation lifts to integral
coordinates on the original equation. Lift along a partial derivative which
is nonzero in the residue field. -/
theorem exists_integral_lift (W : Affine I) {x y : ZMod p}
    (h : (W.map res).Nonsingular x y) :
    ∃ a b : I, res a = x ∧ res b = y ∧ W.Equation a b := by
  obtain ⟨he, hd⟩ := (nonsingular_iff' x y).mp h
  have heq := (equation_iff' x y).mp he
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq hd
  rcases hd with hx | hy
  · obtain ⟨b, hb⟩ := ZMod.ringHom_surjective res y
    let F : I[X] := C (b^2) + C W.a₁ * X * C b + C (W.a₃*b) -
      (X^3 + C W.a₂*X^2 + C W.a₄*X + C W.a₆)
    have h₀ : (F.map res).eval x = 0 := by simpa [F, hb] using heq
    have h₁ : (F.map res).derivative.eval x ≠ 0 := by
      convert hx using 1
      simp [F, hb, derivative_sub, derivative_add, derivative_mul, derivative_pow]
      ring
    obtain ⟨a, ha, hab⟩ := BSDPadicHilbertNorm.exists_root_of_simple_residue_root F x h₀ h₁
    exact ⟨a, b, ha, hb, (equation_iff' a b).mpr (by simpa [F] using hab)⟩
  · obtain ⟨a, ha⟩ := ZMod.ringHom_surjective res x
    let F : I[X] := X^2 + C W.a₁*C a*X + C W.a₃*X -
      C (a^3 + W.a₂*a^2 + W.a₄*a + W.a₆)
    have h₀ : (F.map res).eval y = 0 := by simpa [F, ha] using heq
    have h₁ : (F.map res).derivative.eval y ≠ 0 := by
      convert hy using 1
      simp [F, ha, derivative_sub, derivative_add, derivative_mul, derivative_pow]
    obtain ⟨b, hb, hab⟩ := BSDPadicHilbertNorm.exists_root_of_simple_residue_root F y h₀ h₁
    exact ⟨a, b, ha, hb, (equation_iff' a b).mpr (by simpa [F] using hab)⟩

/-- The point at infinity has a local projective chart with `Y = 1`.
For each parameter `X` reducing to zero, there is a unique `Z`
reducing to zero on the equation in this chart. -/
theorem existsUnique_infinity_coordinates (W : Affine I) (x : I) (hx : res x = 0) :
    ∃! z : I, res z = 0 ∧ W.toProjective.Equation ![x, 1, z] := by
  let F : I[X] := X + C (W.a₁*x)*X + C W.a₃*X^2 -
    (C (x^3) + C (W.a₂*x^2)*X + C (W.a₄*x)*X^2 + C W.a₆*X^3)
  have hF : F.map res = X + C (res W.a₃)*X^2 - C (res W.a₆)*X^3 := by
    simp [F, hx]
  have h₀ : (F.map res).eval 0 = 0 := by simp [hF]
  have h₁ : (F.map res).derivative.eval 0 ≠ 0 := by
    simp [hF, derivative_sub, derivative_add, derivative_mul, derivative_pow]
  have hEquation (z : I) : W.toProjective.Equation ![x, 1, z] ↔ F.eval z = 0 := by
    rw [Projective.equation_iff]
    change (1 : I)^2*z + W.a₁*x*1*z + W.a₃*1*z^2 -
      (x^3 + W.a₂*x^2*z + W.a₄*x*z^2 + W.a₆*z^3) = 0 ↔ F.eval z = 0
    simp [F]
  simpa only [hEquation] using BSDPadicHilbertNorm.existsUnique_root_of_simple_residue_root F 0 h₀ h₁

/-- The reduction of a point on a good Weierstrass model. Nonintegral
affine coordinates reduce to the point at infinity. -/
noncomputable def reducePoint (W : Affine I) [(W.map res).IsElliptic] :
    (W.map (algebraMap I K)).Point → (W.map res).Point
  | .zero => .zero
  | .some x y h => by
    classical
    by_cases hi : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1
    · let a : I := ⟨x, hi.1⟩
      let b : I := ⟨y, hi.2⟩
      have he := (W.map_equation ((FaithfulSMul.algebraMap_injective I K)) a b).mp h.1
      exact Point.mk (he.map res)
    · exact .zero

/-- The `Y = 1` chart with `Z` in the maximal ideal maps to the point at
infinity on the reduced curve. -/
theorem reducePoint_of_infinity_coordinates (W : Affine I) [(W.map res).IsElliptic]
    (x z : I) (hz : res z = 0) :
    let f := algebraMap I K
    reducePoint W (Projective.Point.toAffine (W.map f).toProjective ![f x, 1, f z]) = 0 := by
  intro f
  let P : Fin 3 → K := ![f x, 1, f z]
  change reducePoint W (Projective.Point.toAffine (W.map f).toProjective P) = 0
  by_cases hP : (W.map f).toProjective.Nonsingular P
  · by_cases hz₀ : f z = 0
    · rw [Projective.Point.toAffine_of_Z_eq_zero (show P 2 = 0 from hz₀)]
      rfl
    · rw [Projective.Point.toAffine_of_Z_ne_zero hP (show P 2 ≠ 0 from hz₀)]
      have hsmall : ‖f z‖ < 1 := norm_of_residue_zero z hz
      have hlarge : 1 < ‖(1 : K) / f z‖ := by
        rw [norm_div, norm_one, one_div, one_lt_inv₀ (norm_pos_iff.mpr hz₀)]
        exact hsmall
      change reducePoint W (Point.some (f x / f z) (1 / f z) _) = 0
      simp only [reducePoint, dif_neg (fun h : ‖f x / f z‖ ≤ 1 ∧ ‖(1 : K) / f z‖ ≤ 1 =>
        (not_le_of_gt hlarge) h.2)]
      rfl
  · rw [Projective.Point.toAffine_of_singular hP]
    rfl

/-- Reduction sends integral affine coordinates to their images in the residue field. -/
theorem reducePoint_of_integral_coordinates (W : Affine I) [(W.map res).IsElliptic]
    {x y : K} {x' y' : ZMod p} (h : (W.map (algebraMap I K)).Nonsingular x y)
    (h' : (W.map res).Nonsingular x' y') (a b : I)
    (ha : x = algebraMap I K a) (hb : y = algebraMap I K b)
    (ha' : x' = res a) (hb' : y' = res b) :
    reducePoint W (.some x y h) = .some x' y' h' := by
  subst x y x' y'
  have hi : ‖algebraMap I K a‖ ≤ 1 ∧ ‖algebraMap I K b‖ ≤ 1 := ⟨a.property, b.property⟩
  simp only [reducePoint, dif_pos hi, Point.mk, Point.some.injEq]
  exact ⟨rfl, rfl⟩

/-- Reduction from the `p`-adic point set onto the special-fibre point set
is surjective, via the Hensel lift of a nonzero partial derivative. -/
theorem reducePoint_surjective (W : Affine I) [(W.map res).IsElliptic] :
    Function.Surjective (reducePoint W) := by
  intro P
  cases P with
  | zero => exact ⟨.zero, rfl⟩
  | some x y h =>
      obtain ⟨a, b, ha, hb, hW⟩ := exists_integral_lift W h
      have hΔ : W.Δ ≠ 0 := by
        intro hz
        apply (W.map res).isUnit_Δ.ne_zero
        rw [WeierstrassCurve.map_Δ, hz, map_zero]
      have hn := (W.map_nonsingular (FaithfulSMul.algebraMap_injective I K) a b).mpr
        ((W.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hW)
      exact ⟨.some _ _ hn, reducePoint_of_integral_coordinates W hn h a b rfl rfl ha.symm hb.symm⟩


open scoped Classical in
/-- Reduction preserves addition on every point of a good integral model. -/
theorem reducePoint_add (W : Affine I) [(W.map res).IsElliptic]
    (P Q : (W.map (algebraMap I K)).Point) :
    reducePoint W (P + Q) = reducePoint W P + reducePoint W Q := by
  let g : BSDValuedReductionPoints.Integers K →+* ZMod p := res
  let V : Affine (BSDValuedReductionPoints.Integers K) := W
  let : (V.map g).IsElliptic := ‹(W.map res).IsElliptic›
  have he (T : (W.map (algebraMap I K)).Point) :
      BSDValuedReductionPoints.reducePoint g V T = reducePoint W T := by
    cases T <;> rfl
  have h := BSDValuedReductionPoints.reducePoint_add g (ZMod.ringHom_surjective g) V P Q
  exact (he (P + Q)).symm.trans (h.trans (congrArg₂ (· + ·) (he P) (he Q)))

export BSDValuedReductionPoints (exists_integral_sum_coordinates)

open scoped Classical in
set_option linter.unusedVariables false in
/-- The addition law commutes with reduction when the reduced abscissae are distinct. -/
theorem reducePoint_add_of_distinct_abscissae (W : Affine I) [(W.map res).IsElliptic]
    (a b c d : I) (hne : res a ≠ res c)
    (h₁ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K a) (algebraMap I K b))
    (h₂ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K c) (algebraMap I K d)) :
    reducePoint W (Point.some _ _ h₁ + Point.some _ _ h₂) =
      reducePoint W (Point.some _ _ h₁) + reducePoint W (Point.some _ _ h₂) := by
  exact reducePoint_add W _ _

open scoped Classical in
set_option linter.unusedVariables false in
/-- The addition law commutes with tangent reduction. -/
theorem reducePoint_add_of_tangent_reduction (W : Affine I) [(W.map res).IsElliptic]
    (a b c d : I) (hx : res a = res c) (hy : res b ≠ (W.map res).negY (res c) (res d))
    (h₁ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K a) (algebraMap I K b))
    (h₂ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K c) (algebraMap I K d)) :
    reducePoint W (Point.some _ _ h₁ + Point.some _ _ h₂) =
      reducePoint W (Point.some _ _ h₁) + reducePoint W (Point.some _ _ h₂) := by
  exact reducePoint_add W _ _

open scoped Classical in
set_option linter.unusedVariables false in
/-- The addition law commutes with reduction for opposite reduced points. -/
theorem reducePoint_add_of_opposite_reduction (W : Affine I) [(W.map res).IsElliptic]
    (a b c d : I) (hx : res a = res c) (hy : res b = (W.map res).negY (res c) (res d))
    (h₁ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K a) (algebraMap I K b))
    (h₂ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K c) (algebraMap I K d)) :
    reducePoint W (Point.some _ _ h₁ + Point.some _ _ h₂) =
      reducePoint W (Point.some _ _ h₁) + reducePoint W (Point.some _ _ h₂) := by
  exact reducePoint_add W _ _

open scoped Classical in
/-- The addition law commutes with reduction for integral affine points. -/
theorem reducePoint_add_of_integral_coordinates (W : Affine I) [(W.map res).IsElliptic]
    (a b c d : I)
    (h₁ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K a) (algebraMap I K b))
    (h₂ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K c) (algebraMap I K d)) :
    reducePoint W (Point.some _ _ h₁ + Point.some _ _ h₂) =
      reducePoint W (Point.some _ _ h₁) + reducePoint W (Point.some _ _ h₂) := by
  exact reducePoint_add W _ _

private theorem norm_abscissa_lt_ordinate (W : Affine I) {x y : K}
    (h : (W.map (algebraMap I K)).Equation x y) (hintegral : ¬(‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1)) :
    ‖x‖ < ‖y‖ :=
  BSDValuedReductionPoints.norm_abscissa_lt_ordinate W h hintegral

private theorem one_lt_norm_abscissa_of_nonintegral (W : Affine I) {x y : K}
    (h : (W.map (algebraMap I K)).Equation x y) (hi : ¬(‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1)) : 1 < ‖x‖ := by
  let f := algebraMap I K
  by_contra! hx
  have hy : 1 < ‖y‖ := lt_of_not_ge fun hy => hi ⟨hx, hy⟩
  let a : I := ⟨x, hx⟩
  let b := a^3 + W.a₂*a^2 + W.a₄*a + W.a₆
  let c := W.a₁*a + W.a₃
  have hfa : f a = x := rfl
  have he : y^2 = f b - f c*y := by
    have he := (equation_iff' x y).mp h
    simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at he
    simp only [b, c, map_add, map_mul, map_pow, hfa]
    linear_combination he
  have hc : ‖f c*y‖ ≤ ‖y‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg y) c.property
  have hb : ‖f b‖ ≤ ‖y‖ := b.property.trans hy.le
  have hnorm := Padic.nonarchimedean (f b) (-(f c*y))
  rw [← sub_eq_add_neg, ← he, norm_pow, norm_neg] at hnorm
  have hle := hnorm.trans (max_le hb hc)
  nlinarith [mul_pos (norm_nonneg y |>.lt_of_ne (by linarith)) (sub_pos.mpr hy)]

open scoped Classical in
/-- The additive reduction map for an integral model with elliptic special fibre. -/
noncomputable def reductionHom (W : Affine I) [(W.map res).IsElliptic] :
    (W.map (algebraMap I K)).Point →+ (W.map res).Point where
  toFun := reducePoint W
  map_zero' := rfl
  map_add' := reducePoint_add W

open scoped Classical in
theorem reductionHom_surjective (W : Affine I) [(W.map res).IsElliptic] :
    Function.Surjective (reductionHom W) := reducePoint_surjective W

open scoped Classical in
private theorem eq_zero_of_two_nsmul_eq_zero_of_reduction_eq_zero
    (W : Affine I) [(W.map res).IsElliptic] (hp : p ≠ 2)
    (P : (W.map (algebraMap I K)).Point) (hP : reducePoint W P = 0)
    (h₂ : (2 : ℕ) • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    let f := algebraMap I K
    have hi : ¬(‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1) := by
      intro hi
      simp [reducePoint, hi, Point.mk, Point.some_ne_zero] at hP
    have hxy := norm_abscissa_lt_ordinate W h.1 hi
    have hy : 1 < ‖y‖ := lt_of_not_ge fun hc => hi ⟨hxy.le.trans hc, hc⟩
    have hnegy : y = (W.map f).negY x y := by
      have he : Point.some x y h = -Point.some x y h :=
        eq_neg_of_add_eq_zero_left (by simpa only [two_nsmul] using h₂)
      rw [Point.neg_some, Point.some.injEq] at he
      exact he.2
    have hline : (2 : K)*y = -(f W.a₁*x + f W.a₃) := by
      simp only [negY, map_a₁, map_a₃] at hnegy
      linear_combination hnegy
    have htwo : ‖(2 : K)‖ = 1 := by
      apply le_antisymm (show ‖f (2 : I)‖ ≤ 1 from (2 : I).property)
      apply le_of_not_gt
      intro hl
      have hdiv : p ∣ 2 := (Padic.norm_natCast_lt_one_iff (p := p) (n := 2)).mp hl
      exact hp (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left (Fact.out : p.Prime).ne_one)
    have ha : ‖f W.a₁*x‖ ≤ ‖x‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg x) W.a₁.property
    have hbound : ‖f W.a₁*x + f W.a₃‖ < ‖y‖ :=
      (Padic.nonarchimedean _ _).trans_lt (max_lt (ha.trans_lt hxy) (W.a₃.property.trans_lt hy))
    have hn := congrArg norm hline
    rw [norm_mul, htwo, one_mul, norm_neg] at hn
    exact hbound.ne hn.symm

open scoped Classical in
/-- When `p` is odd, points reducing to infinity have no nonzero
two-torsion. In particular, a half in the kernel is unique. -/
theorem two_nsmul_injective_on_reduction_kernel (W : Affine I) [(W.map res).IsElliptic] (hp : p ≠ 2) :
    Function.Injective (fun P : (reductionHom W).ker => (2 : ℕ) • P) := by
  intro P Q he
  have heval : (2 : ℕ) • P.val = (2 : ℕ) • Q.val := congrArg Subtype.val he
  have h₂ : (2 : ℕ) • (P.val - Q.val) = 0 := by rw [nsmul_sub, heval, sub_self]
  have hP : reductionHom W P.val = 0 := P.property
  have hQ : reductionHom W Q.val = 0 := Q.property
  have hred : reducePoint W (P.val - Q.val) = 0 := by
    change reductionHom W (P.val - Q.val) = 0
    rw [map_sub, hP, hQ, sub_self]
  exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_two_nsmul_eq_zero_of_reduction_eq_zero W hp _ hred h₂))

private theorem tangent_abscissa_mul_ordinate_square {L : Type*} [Field L] [DecidableEq L]
    (W : Affine L) {x y : L} (h : W.Equation x y) (hy : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) * (y - W.negY x y)^2 =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ := by
  rw [slope_of_Y_ne rfl hy, addX]
  have hne := sub_ne_zero.mpr hy
  have hmul (z : L) : (z / (y - W.negY x y)) * (y - W.negY x y) = z := div_mul_cancel₀ z hne
  let D := y - W.negY x y
  let N := 3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y
  change ((N/D)^2 + W.a₁*(N/D) - W.a₂ - x - x)*D^2 = _
  have hexp : ((N/D)^2 + W.a₁*(N/D) - W.a₂ - x - x)*D^2 =
      ((N/D)*D)^2 + W.a₁*((N/D)*D)*D - (W.a₂ + x + x)*D^2 := by ring
  rw [hexp, hmul]
  rw [equation_iff'] at h
  simp only [D, N, negY, b₄, b₆, b₈]
  linear_combination -(W.a₁^2 + 4*W.a₂ + 8*x)*h

private theorem ordinate_square_sub_discriminant {R : Type*} [CommRing R] (W : Affine R) (x y : R) :
    (y - W.negY x y)^2 - (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      4*(y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) := by
  simp only [negY, b₂, b₄, b₆]
  ring

private theorem exists_scaled_halving_roots (W : Affine I) (t : I) (ht : res t = 0)
    (h₂ : (2 : ZMod p) ≠ 0) :
    ∃ u s : I, res u = 4 ∧ res s = 8 ∧
      u^4 - W.b₄*t^2*u^2 - 2*W.b₆*t^3*u - W.b₈*t^4 =
        4*u^3 + W.b₂*t*u^2 + 2*W.b₄*t^2*u + W.b₆*t^3 ∧
      s^2 * (4 + W.b₂*t + 2*W.b₄*t^2 + W.b₆*t^3) =
        4*u^3 + W.b₂*t*u^2 + 2*W.b₄*t^2*u + W.b₆*t^3 := by
  let D : I[X] := C 4*X^3 + C (W.b₂*t)*X^2 + C (2*W.b₄*t^2)*X + C (W.b₆*t^3)
  let F : I[X] := X^4 - C (W.b₄*t^2)*X^2 - C (2*W.b₆*t^3)*X - C (W.b₈*t^4) - D
  have hD : D.map res = C 4 * X^3 := by simp [D, ht, map_ofNat]
  have hF : F.map res = X^4 - C 4 * X^3 := by simp [F, ht, hD]
  have h₄ : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2^2 by norm_num]
    exact pow_ne_zero _ h₂
  have h₀ : (F.map res).eval 4 = 0 := by rw [hF]; simp; ring
  have hDer : (F.map res).derivative.eval 4 ≠ 0 := by
    convert pow_ne_zero 3 h₄ using 1
    rw [hF]
    simp [derivative_sub, derivative_mul, derivative_pow]
    ring
  obtain ⟨u, hu, hFu⟩ := BSDPadicHilbertNorm.exists_root_of_simple_residue_root F 4 h₀ hDer
  have hDu : res (D.eval u) = 4*4^3 := by rw [← eval_map_apply, hD, hu]; simp
  have hD₁ : res (D.eval 1) = 4 := by rw [← eval_map_apply, hD, map_one]; simp
  let G : I[X] := X^2 * C (D.eval 1) - C (D.eval u)
  have hG : G.map res = X^2 * C 4 - C (4*4^3) := by simp [G, hDu, hD₁]
  have hG₀ : (G.map res).eval 8 = 0 := by rw [hG]; simp; ring
  have hG₁ : (G.map res).derivative.eval 8 ≠ 0 := by
    convert pow_ne_zero 6 h₂ using 1
    rw [hG]
    simp [derivative_sub, derivative_mul, derivative_pow]
    ring
  obtain ⟨s, hs, hGs⟩ := BSDPadicHilbertNorm.exists_root_of_simple_residue_root G 8 hG₀ hG₁
  refine ⟨u, s, hu, hs, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · simpa [F, D] using hFu
  · simpa [G, D] using hGs

open scoped Classical in
/-- Halving using scaled coefficients even when the equation has bad reduction. -/
theorem half_scaled (W : Affine I) (V : Affine K) (hΔ : V.Δ ≠ 0) (hp : p ≠ 2)
    {x y : K} (hxy : V.Nonsingular x y) (hx₀ : x ≠ 0) (hdP₀ : y - V.negY x y ≠ 0)
    (t : I) (ht : res t = 0) (z : K) (htK : algebraMap I K t = z*x⁻¹)
    (h2 : V.b₂ = algebraMap I K W.b₂ * z)
    (h4 : V.b₄ = algebraMap I K W.b₄ * z^2)
    (h6 : V.b₆ = algebraMap I K W.b₆ * z^3)
    (h8 : V.b₈ = algebraMap I K W.b₈ * z^4) :
    ∃ a b : K, ∃ hQ : V.Nonsingular a b, ‖a‖ = ‖x‖ ∧
      ((2 : ℕ) • Point.some a b hQ = Point.some x y hxy ∨
       (2 : ℕ) • Point.some a b hQ = -Point.some x y hxy) := by
    let f := algebraMap I K
    have h₂ : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
      exact hp (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left (Fact.out : p.Prime).ne_one)
    obtain ⟨u, s, hu, hs, hU, hS⟩ := exists_scaled_halving_roots W t ht h₂
    have hu₀ : res u ≠ 0 := by
      rw [hu, show (4 : ZMod p) = 2^2 by norm_num]
      exact pow_ne_zero _ h₂
    have hs₀ : res s ≠ 0 := by
      rw [hs, show (8 : ZMod p) = 2^3 by norm_num]
      exact pow_ne_zero _ h₂
    have hsK₀ : f s ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_of_residue_ne_zero s hs₀]; exact one_ne_zero)
    let a := f u*x
    let D (z : K) := 4*z^3 + V.b₂*z^2 + 2*V.b₄*z + V.b₆
    let F (z : K) := z^4 - V.b₄*z^2 - 2*V.b₆*z - V.b₈
    have escale : (f s)^2 * (4 + V.b₂*x⁻¹ + 2*V.b₄*(x⁻¹)^2 + V.b₆*(x⁻¹)^3) =
        4*(f u)^3 + V.b₂*x⁻¹*(f u)^2 + 2*V.b₄*(x⁻¹)^2*f u + V.b₆*(x⁻¹)^3 := by
      convert congrArg f hS using 1 <;>
        simp only [f, map_mul, map_add, map_pow, map_ofNat, htK, h2, h4, h6] <;> ring
    have equartic : (f u)^4 - V.b₄*(x⁻¹)^2*(f u)^2 - 2*V.b₆*(x⁻¹)^3*f u - V.b₈*(x⁻¹)^4 =
        4*(f u)^3 + V.b₂*x⁻¹*(f u)^2 + 2*V.b₄*(x⁻¹)^2*f u + V.b₆*(x⁻¹)^3 := by
      convert congrArg f hU using 1 <;>
        simp only [f, map_mul, map_add, map_sub, map_pow, map_ofNat, htK, h2, h4, h6, h8] <;> ring
    have hD : (f s)^2*D x = D a := by
      calc
        _ = ((f s)^2 * (4 + V.b₂*x⁻¹ + 2*V.b₄*(x⁻¹)^2 + V.b₆*(x⁻¹)^3))*x^3 := by
          dsimp only [D]
          field_simp [hx₀]
        _ = _ := by
          rw [escale]
          dsimp only [D, a]
          field_simp [hx₀]
    have hF : F a = x*D a := by
      calc
        _ = ((f u)^4 - V.b₄*(x⁻¹)^2*(f u)^2 - 2*V.b₆*(x⁻¹)^3*f u - V.b₈*(x⁻¹)^4)*x^4 := by
          dsimp only [F, a]
          field_simp [hx₀]
        _ = _ := by
          rw [equartic]
          dsimp only [D, a]
          field_simp [hx₀]
    have hdP : (y - V.negY x y)^2 = D x := by
      have h := ordinate_square_sub_discriminant V x y
      rw [(equation_iff' _ _).mp hxy.1, mul_zero] at h
      exact sub_eq_zero.mp h
    let b := (f s * (y - V.negY x y) - V.a₁*a - V.a₃) / 2
    have hb : b - V.negY a b = f s * (y - V.negY x y) := by
      simp only [b, negY]
      ring
    have hb₀ : b - V.negY a b ≠ 0 := hb ▸ mul_ne_zero hsK₀ hdP₀
    have hdQ : (b - V.negY a b)^2 = D a := by rw [hb, mul_pow, hdP, hD]
    have hEq : V.Equation a b := by
      rw [equation_iff']
      have h := ordinate_square_sub_discriminant V a b
      rw [hdQ, show 4*a^3 + V.b₂*a^2 + 2*V.b₄*a + V.b₆ = D a from rfl, sub_self] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
    have hQ := (V.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEq
    let Q : V.Point := .some a b hQ
    refine ⟨a, b, hQ, by simp only [a, f, norm_mul, norm_of_residue_ne_zero u hu₀, one_mul], ?_⟩
    have hAddX : V.addX a a (V.slope a a b b) = x := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hb₀)
      rw [tangent_abscissa_mul_ordinate_square V hEq (sub_ne_zero.mp hb₀), hdQ, ← hF]
    let z := V.addY a a b (V.slope a a b b)
    have hnot : ¬(a = a ∧ b = V.negY a b) := fun h => hb₀ (sub_eq_zero.mpr h.2)
    have hZ : V.Nonsingular x z := hAddX ▸ nonsingular_add hQ hQ hnot
    have hdouble : (2 : ℕ) • Q = Point.some x z hZ := by
      rw [two_nsmul]
      change Point.some a b hQ + Point.some a b hQ = _
      rw [Point.add_some hnot, Point.some.injEq]
      exact ⟨hAddX, rfl⟩
    rcases Y_eq_of_X_eq hZ.1 hxy.1 rfl with hz | hz
    · left
      exact hdouble.trans (by rw [Point.some.injEq]; exact ⟨rfl, hz⟩)
    · right
      exact hdouble.trans (by rw [Point.neg_some, Point.some.injEq]; exact ⟨rfl, hz⟩)

open scoped Classical in
private theorem exists_half_of_reduction_eq_zero (W : Affine I) [(W.map res).IsElliptic]
    (hp : p ≠ 2) (P : (W.map (algebraMap I K)).Point) (hP : reducePoint W P = 0) :
    ∃ Q : (W.map (algebraMap I K)).Point, reducePoint W Q = 0 ∧ (2 : ℕ) • Q = P := by
  classical
  cases P with
  | zero => exact ⟨0, rfl, nsmul_zero _⟩
  | some x y hxy =>
    let f := algebraMap I K
    let V := W.map f
    have hi : ¬(‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1) := by
      intro hi
      simp [reducePoint, hi, Point.mk, Point.some_ne_zero] at hP
    have hx := one_lt_norm_abscissa_of_nonintegral W hxy.1 hi
    have hx₀ : x ≠ 0 := by
      intro h
      exact (not_lt_of_ge (by simp [h])) hx
    have htSmall : ‖x⁻¹‖ < 1 := by
      rw [norm_inv, inv_lt_one₀ (norm_pos_iff.mpr hx₀)]
      exact hx
    let t : I := ⟨x⁻¹, htSmall.le⟩
    have htK : f t = x⁻¹ := rfl
    have ht : res t = 0 := by
      by_contra h
      exact htSmall.ne (norm_of_residue_ne_zero t h)
    have hdP₀ : y - V.negY x y ≠ 0 := by
      intro hzero
      have hz : (2 : ℕ) • (Point.some x y hxy) = 0 := by
        rw [two_nsmul, Point.add_of_Y_eq rfl (sub_eq_zero.mp hzero)]
      exact Point.some_ne_zero hxy (eq_zero_of_two_nsmul_eq_zero_of_reduction_eq_zero W hp _ hP hz)
    have hΔ : V.Δ ≠ 0 := by
      intro hz
      change (W.map f).Δ = 0 at hz
      rw [map_Δ, ← map_zero f] at hz
      have hW : W.Δ = 0 := FaithfulSMul.algebraMap_injective I K hz
      apply (W.map res).isUnit_Δ.ne_zero
      rw [map_Δ, hW, map_zero]
    obtain ⟨a,b,hQ,ha,hdouble⟩ := half_scaled W V hΔ hp hxy hx₀ hdP₀ t ht 1
      (by rwa [one_mul]) (by simp [V, f, map_b₂]) (by simp [V, f, map_b₄])
      (by simp [V, f, map_b₆]) (by simp [V, f, map_b₈])
    let Q : V.Point := .some a b hQ
    have hlarge : 1 < ‖a‖ := ha.symm ▸ hx
    have hred : reducePoint W Q = 0 := by
      change reducePoint W (Point.some a b hQ) = 0
      simp only [reducePoint, dif_neg (fun h : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 => hlarge.not_ge h.1)]
      rfl
    rcases hdouble with he | he
    · exact ⟨Q,hred,he⟩
    · refine ⟨-Q, ?_, ?_⟩
      · change reductionHom W (-Q) = 0
        rw [map_neg, show reductionHom W Q = 0 from hred, neg_zero]
      · change (2 : ℕ) • Q = -Point.some x y hxy at he
        have hn : (2 : ℕ) • (-Q) = -((2 : ℕ) • Q) := by simp only [two_nsmul]; abel
        rw [hn, he, neg_neg]

open scoped Classical in
/-- Doubling is bijective on the kernel of reduction at an odd prime. -/
theorem two_nsmul_bijective_on_reduction_kernel (W : Affine I) [(W.map res).IsElliptic] (hp : p ≠ 2) :
    Function.Bijective (fun P : (reductionHom W).ker => (2 : ℕ) • P) := by
  refine ⟨two_nsmul_injective_on_reduction_kernel W hp, ?_⟩
  intro P
  obtain ⟨Q, hQ, h⟩ := exists_half_of_reduction_eq_zero W hp P.val P.property
  exact ⟨⟨Q, hQ⟩, Subtype.ext h⟩

end BSDGoodReductionPoints

#print axioms BSDGoodReductionPoints.exists_integral_lift
#print axioms BSDGoodReductionPoints.existsUnique_infinity_coordinates
#print axioms BSDGoodReductionPoints.reducePoint_of_infinity_coordinates
#print axioms BSDGoodReductionPoints.reducePoint_surjective
#print axioms BSDGoodReductionPoints.reducePoint_add_of_distinct_abscissae
#print axioms BSDGoodReductionPoints.reducePoint_add_of_tangent_reduction
#print axioms BSDGoodReductionPoints.reducePoint_add_of_opposite_reduction
#print axioms BSDGoodReductionPoints.reducePoint_add_of_integral_coordinates
#print axioms BSDGoodReductionPoints.exists_integral_sum_coordinates
#print axioms BSDGoodReductionPoints.reductionHom
#print axioms BSDGoodReductionPoints.reductionHom_surjective
#print axioms BSDGoodReductionPoints.two_nsmul_injective_on_reduction_kernel
#print axioms BSDGoodReductionPoints.two_nsmul_bijective_on_reduction_kernel
