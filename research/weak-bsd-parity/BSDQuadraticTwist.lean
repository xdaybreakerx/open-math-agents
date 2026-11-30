import BSDUnconditionalSelmerCriterionVerification

/-! Quadratic twists and the isomorphism on two-torsion used in comparing
the Selmer groups of a curve and its twists. -/

namespace BSDQuadraticTwist

open WeierstrassCurve Affine BSDSplitCubic BSDContinuousCohomology
open scoped Classical

variable {F L : Type*} [Field F] [Field L]

private def scaled (W : Affine F) (r : F) : Affine F :=
  ⟨r * W.a₁, r^2 * W.a₂, r^3 * W.a₃, r^4 * W.a₄, r^6 * W.a₆⟩

private theorem scaled_discriminant (W : Affine F) (r : F) :
    (scaled W r).Δ = r^12 * W.Δ := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, scaled]
  ring

private theorem scaled_isElliptic (W : Affine F) [W.IsElliptic] {r : F} (hr : r ≠ 0) :
    (scaled W r).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (scaled_discriminant W r ▸
    mul_ne_zero (pow_ne_zero 12 hr) W.isUnit_Δ.ne_zero)⟩

private theorem nonsingular_scaled (W : Affine F) [W.IsElliptic] {r : F} (hr : r ≠ 0) (x y : F) :
    (scaled W r).Nonsingular (r^2*x) (r^3*y) ↔ W.Nonsingular x y := by
  let := scaled_isElliptic W hr
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular, equation_iff', equation_iff']
  rw [show (r^3*y)^2 + (scaled W r).a₁ * (r^2*x) * (r^3*y) +
      (scaled W r).a₃ * (r^3*y) -
      ((r^2*x)^3 + (scaled W r).a₂ * (r^2*x)^2 + (scaled W r).a₄ * (r^2*x) +
        (scaled W r).a₆) =
      r^6 * (y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) by
    simp only [scaled]
    ring]
  exact mul_eq_zero_iff_left (pow_ne_zero 6 hr)

private theorem negY_scaled (W : Affine F) (r x y : F) :
    (scaled W r).negY (r^2*x) (r^3*y) = r^3 * W.negY x y := by
  simp only [negY, scaled]
  ring

private theorem slope_scaled (W : Affine F) [DecidableEq F] {r : F} (hr : r ≠ 0)
    {x₁ x₂ y₁ y₂ : F} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (h : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    (scaled W r).slope (r^2*x₁) (r^2*x₂) (r^3*y₁) (r^3*y₂) = r * W.slope x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · subst x₂
    have hy : y₁ ≠ W.negY x₁ y₂ := fun he => h ⟨rfl, he⟩
    obtain rfl := (Y_eq_of_X_eq h₁ h₂ rfl).resolve_right hy
    have hy' : r^3*y₁ ≠ (scaled W r).negY (r^2*x₁) (r^3*y₁) := by
      rw [negY_scaled]
      exact fun he => hy (mul_left_cancel₀ (pow_ne_zero 3 hr) he)
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy, negY_scaled]
    rw [show r^3*y₁ - r^3*W.negY x₁ y₁ = r^3*(y₁-W.negY x₁ y₁) by ring]
    simp only [scaled]
    field_simp [hr, sub_ne_zero.mpr hy]
  · have hx' : r^2*x₁ ≠ r^2*x₂ := fun he => hx (mul_left_cancel₀ (pow_ne_zero 2 hr) he)
    rw [slope_of_X_ne hx', slope_of_X_ne hx]
    field_simp [hr, sub_ne_zero.mpr hx, sub_ne_zero.mpr hx']

private theorem addX_scaled (W : Affine F) (r x₁ x₂ m : F) :
    (scaled W r).addX (r^2*x₁) (r^2*x₂) (r*m) = r^2 * W.addX x₁ x₂ m := by
  simp only [addX, scaled]
  ring

private theorem addY_scaled (W : Affine F) (r x₁ x₂ y₁ m : F) :
    (scaled W r).addY (r^2*x₁) (r^2*x₂) (r^3*y₁) (r*m) = r^3 * W.addY x₁ x₂ y₁ m := by
  simp only [addY, negAddY, addX_scaled, negY]
  simp only [scaled]
  ring

private def scalePoint (W : Affine F) [W.IsElliptic] {r : F} (hr : r ≠ 0) :
    W.Point → (scaled W r).Point
  | .zero => .zero
  | .some x y h => .some (r^2*x) (r^3*y) ((nonsingular_scaled W hr x y).mpr h)

private noncomputable def scalePointEquiv (W : Affine F) [W.IsElliptic] {r : F} (hr : r ≠ 0) :
    W.Point ≃+ (scaled W r).Point := by
  classical
  refine AddEquiv.ofBijective
    ({ toFun := scalePoint W hr
       map_zero' := rfl
       map_add' := ?_ } : W.Point →+ (scaled W r).Point) ?_
  · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    have hs : (r^2*x₁ = r^2*x₂ ∧ r^3*y₁ = (scaled W r).negY (r^2*x₂) (r^3*y₂)) ↔
        (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := by
      rw [negY_scaled]
      exact and_congr (mul_right_injective₀ (pow_ne_zero 2 hr)).eq_iff
        (mul_right_injective₀ (pow_ne_zero 3 hr)).eq_iff
    by_cases he : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · rw [Point.add_of_Y_eq he.1 he.2]
      change 0 = Point.some (r^2*x₁) (r^3*y₁) _ + Point.some (r^2*x₂) (r^3*y₂) _
      rw [Point.add_of_Y_eq (hs.mpr he).1 (hs.mpr he).2]
    · rw [Point.add_some he]
      simp only [scalePoint, Point.add_some (mt hs.mp he), Point.some.injEq]
      rw [slope_scaled W hr h₁.1 h₂.1 he, addX_scaled, addY_scaled]
      exact ⟨rfl, rfl⟩
  · constructor
    · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) he
      · rfl
      · cases he
      · cases he
      · obtain ⟨hx, hy⟩ := Point.some.inj he
        obtain rfl := mul_left_cancel₀ (pow_ne_zero 2 hr) hx
        obtain rfl := mul_left_cancel₀ (pow_ne_zero 3 hr) hy
        rfl
    · rintro (_ | ⟨x, y, hh⟩)
      · exact ⟨.zero, rfl⟩
      have hx : r^2*(x/r^2) = x := by field_simp
      have hy : r^3*(y/r^3) = y := by field_simp
      have hp := (nonsingular_scaled W hr (x/r^2) (y/r^3)).mp (by rwa [hx, hy])
      exact ⟨.some (x/r^2) (y/r^3) hp, Point.some.injEq .. |>.mpr ⟨hx, hy⟩⟩

variable [CharZero F]

/-- The twist by a square class, using the equation after completing the square. -/
def twist (W : Affine F) (d : F) : Affine F :=
  let V := completeSquareChange W • W
  ⟨0, d*V.a₂, 0, d^2*V.a₄, d^3*V.a₆⟩

private theorem square_a₁ (W : Affine F) : (completeSquareChange W • W).a₁ = 0 := by
  simp only [completeSquareChange, WeierstrassCurve.variableChange_a₁]
  norm_num
  ring

private theorem square_a₃ (W : Affine F) : (completeSquareChange W • W).a₃ = 0 := by
  simp only [completeSquareChange, WeierstrassCurve.variableChange_a₃]
  norm_num
  ring

theorem twist_discriminant (W : Affine F) (d : F) : (twist W d).Δ = d^6 * W.Δ := by
  rw [← discriminant_completeSquare W]
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, square_a₁, square_a₃, twist]
  ring

theorem twist_isElliptic (W : Affine F) [W.IsElliptic] {d : F} (hd : d ≠ 0) :
    (twist W d).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (twist_discriminant W d ▸
    mul_ne_zero (pow_ne_zero 6 hd) W.isUnit_Δ.ne_zero)⟩

omit [CharZero F] in
private theorem scaling_variableChange (W : Affine F) {t : F} (ht : t ≠ 0) :
    (⟨(Units.mk0 t ht)⁻¹, 0, 0, 0⟩ : VariableChange F) • W = scaled W t := by
  ext <;> simp [scaled, variableChange_def]

/-- A nonzero square twist is related to the original equation by an
admissible change of variables defined over the ground field. -/
theorem exists_variableChange_of_square (W : Affine F) {d t : F} (ht : t ≠ 0) (hs : t^2 = d) :
    ∃ C : VariableChange F, C • W = twist W d := by
  let C : VariableChange F := ⟨(Units.mk0 t ht)⁻¹, 0, 0, 0⟩
  refine ⟨C * completeSquareChange W, ?_⟩
  rw [mul_smul, show C • (completeSquareChange W • W) = scaled (completeSquareChange W • W) t
    from scaling_variableChange _ ht]
  ext
  · change t * (completeSquareChange W • W).a₁ = 0
    rw [square_a₁, mul_zero]
  · simp [scaled, twist, hs]
  · change t^3 * (completeSquareChange W • W).a₃ = 0
    rw [square_a₃, mul_zero]
  · simp only [scaled, twist, ← hs]; ring
  · simp only [scaled, twist, ← hs]; ring

omit [CharZero F] in
/-- Multiplying a twist parameter by a nonzero square changes only the
coordinates of its Weierstrass equation. -/
theorem exists_variableChange_twist_mul_square (W : Affine F) (d : F) {t : F} (ht : t ≠ 0) :
    ∃ C : VariableChange F, C • twist W d = twist W (d*t^2) := by
  refine ⟨⟨(Units.mk0 t ht)⁻¹, 0, 0, 0⟩, (scaling_variableChange _ ht).trans ?_⟩
  ext <;> simp [scaled, twist, mul_pow] <;> ring

/-- Every nonzero rational square class has a signed squarefree integer representative. -/
theorem exists_squarefree_int_squareClass {d : ℚ} (hd : d ≠ 0) :
    ∃ (m : ℤ) (t : ℚ), Squarefree m.natAbs ∧ t ≠ 0 ∧ d = (m : ℚ)*t^2 := by
  let N : ℤ := d.num * (d.den : ℤ)
  have hN₀ : N ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr d.den_ne_zero)
  obtain ⟨a, b, _, hb, hab, hSq⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hN₀)
  let m : ℤ := if 0 ≤ N then (a : ℤ) else -(a : ℤ)
  have hm : m.natAbs = a := by by_cases h : 0 ≤ N <;> simp [m, h]
  have hAbs : N.natAbs = ((b : ℤ)^2 * (a : ℤ)).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using hab.symm
  have hN : N = (b : ℤ)^2 * m := by
    by_cases h : 0 ≤ N
    · rw [show m = (a : ℤ) from if_pos h]
      exact (Int.natAbs_inj_of_nonneg_of_nonneg h (by positivity)).mp hAbs
    · rw [show m = -(a : ℤ) from if_neg h, mul_neg]
      exact neg_eq_iff_eq_neg.mp ((Int.natAbs_inj_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).mp hAbs)
  let t : ℚ := (b : ℚ)/(d.den : ℚ)
  have hden : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_ne_zero
  refine ⟨m, t, hm.symm ▸ hSq, div_ne_zero (Nat.cast_ne_zero.mpr hb.ne') hden, ?_⟩
  have hq : (d.num : ℚ)*(d.den : ℚ) = (b : ℚ)^2*(m : ℚ) := by exact_mod_cast hN
  calc
    d = (d.num : ℚ)/(d.den : ℚ) := d.num_div_den.symm
    _ = (m : ℚ)*t^2 := by
      dsimp only [t]
      field_simp
      linear_combination hq

/-- A rational twist can be expressed in the squarefree integer convention
used by quadratic-twist nonvanishing theorems. -/
theorem exists_squarefree_twist_model (W : Affine ℚ) {d : ℚ} (hd : d ≠ 0) :
    ∃ m : ℤ, Squarefree m.natAbs ∧ ∃ C : VariableChange ℚ, C • twist W d = twist W (m : ℚ) := by
  obtain ⟨m, t, hm, ht, hd'⟩ := exists_squarefree_int_squareClass hd
  obtain ⟨C, hC⟩ := exists_variableChange_twist_mul_square W d (inv_ne_zero ht)
  have he : d*(t⁻¹)^2 = (m : ℚ) := by rw [hd']; field_simp
  exact ⟨m, hm, C, he ▸ hC⟩

variable [Algebra F L] [CharZero L]

omit [CharZero F] [CharZero L] in
/-- A quadratic twist commutes with extension of the ground field. -/
theorem twist_baseChange (W : Affine F) (d : F) :
    (twist W d)⁄L = twist (W⁄L) (algebraMap F L d) := by
  unfold twist
  rw [← completeSquare_baseChange W]
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]

omit [CharZero L] in
private theorem scaled_model_eq_twist (W : Affine F) {r : L} {d : F}
    (hs : r^2 = algebraMap F L d) :
    scaled ((completeSquareChange W • W)⁄L) r = (twist W d)⁄L := by
  let V := completeSquareChange W • W
  ext
  · change r * algebraMap F L V.a₁ = algebraMap F L 0
    rw [square_a₁ W, map_zero, mul_zero]
  · change r^2 * algebraMap F L V.a₂ = algebraMap F L (d*V.a₂)
    rw [map_mul, hs]
  · change r^3 * algebraMap F L V.a₃ = algebraMap F L 0
    rw [square_a₃ W, map_zero, mul_zero]
  · change r^4 * algebraMap F L V.a₄ = algebraMap F L (d^2*V.a₄)
    rw [map_mul, map_pow, ← hs]
    ring
  · change r^6 * algebraMap F L V.a₆ = algebraMap F L (d^3*V.a₆)
    rw [map_mul, map_pow, ← hs]
    ring

/-- Over a field containing the square root, scaling by its second and third
powers identifies the elliptic curve with its twist. -/
noncomputable def pointEquivTwist (W : Affine F) [W.IsElliptic] {r : L} {d : F}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F L d) : (W⁄L).Point ≃+ ((twist W d)⁄L).Point := by
  let V := completeSquareChange W • W
  letI : (V⁄L).IsElliptic := inferInstanceAs (V.map (algebraMap F L)).IsElliptic
  exact (completeSquareBaseChangePointEquiv W).trans
    ((scalePointEquiv (V⁄L) hr).trans (pointModelCongr (scaled_model_eq_twist W hs)))

private theorem pointEquivTwist_some (W : Affine F) [W.IsElliptic] {r : L} {d : F}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F L d) {x y : L} (h : (W⁄L).Nonsingular x y) :
    ∃ h', pointEquivTwist W hr hs (.some x y h) =
      .some (r^2*x) (r^3 * completeSquareY (W⁄L) x y) h' := by
  let V := completeSquareChange W • W
  let : (V⁄L).IsElliptic := inferInstanceAs (V.map (algebraMap F L)).IsElliptic
  obtain ⟨h0, he⟩ := completeSquareBaseChangePointEquiv_some W h
  simp only [pointEquivTwist, AddEquiv.trans_apply, he]
  change ∃ h', pointModelCongr (scaled_model_eq_twist W hs)
    (scalePoint _ hr (.some x (completeSquareY (W⁄L) x y) h0)) = .some _ _ h'
  rw [show scalePoint _ hr (.some x (completeSquareY (W⁄L) x y) h0) = .some _ _ _
    from rfl, pointModelCongr_some]
  exact ⟨_, rfl⟩

section Naturality

variable {E M : Type*} [Field E] [Field M] [CharZero E] [CharZero M]
variable [Algebra F E] [Algebra F M] [Algebra E M] [IsScalarTower F E M]

/-- The point isomorphism for a quadratic twist commutes with extending both
the ground field and the field containing the chosen square root. -/
theorem pointEquivTwist_baseChange (W : Affine F) [W.IsElliptic] (f : L →ₐ[F] M)
    {r : L} {d : F} (hr : r ≠ 0) (hs : r^2 = algebraMap F L d)
    (hr' : f r ≠ 0) (hs' : (f r)^2 = algebraMap E M (algebraMap F E d)) (P : (W⁄L).Point) :
    letI : (W⁄E).IsElliptic := inferInstanceAs (W.map (algebraMap F E)).IsElliptic
    pointModelCongr (congrArg (fun V : Affine E => V⁄M)
      (twist_baseChange (L := E) W d).symm)
      (pointEquivTwist (W⁄E) hr' hs'
        (pointModelCongr (model_baseChange_tower (E := E) (L := M) W).symm
          (Point.map (W' := W) f P))) =
    pointModelCongr (model_baseChange_tower (E := E) (L := M) (twist W d)).symm
      (Point.map (W' := twist W d) f (pointEquivTwist W hr hs P)) := by
  let : (W⁄E).IsElliptic := inferInstanceAs (W.map (algebraMap F E)).IsElliptic
  cases P with
  | zero =>
    simp only [show (Point.zero : (W⁄L).Point) = 0 from rfl, map_zero]
  | some x y h =>
    obtain ⟨_, hP⟩ := pointEquivTwist_some W hr hs h
    rw [hP, Point.map_some, Point.map_some, pointModelCongr_some, pointModelCongr_some]
    rw [(pointEquivTwist_some (W⁄E) hr' hs' _).choose_spec,
      pointModelCongr_some, Point.some.injEq]
    constructor
    · rw [map_mul, map_pow]
    · rw [map_mul, map_pow]
      have hY : completeSquareY ((W⁄E)⁄M) (f x) (f y) = f (completeSquareY (W⁄L) x y) := by
        rw [model_baseChange_tower]
        simp only [completeSquareY, map_add, map_mul, map_div₀, map_ofNat]
        change f y + (algebraMap F M W.a₁ * f x + algebraMap F M W.a₃)/2 =
          f y + (f (algebraMap F L W.a₁) * f x + f (algebraMap F L W.a₃))/2
        rw [f.commutes, f.commutes]
      rw [hY]

end Naturality

/-- An automorphism changes the identification of a curve with its twist
by inversion exactly when it changes the sign of the chosen square root. -/
theorem pointEquivTwist_action (W : Affine F) [W.IsElliptic] {r : L} {d : F}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F L d) (σ : L ≃ₐ[F] L) (P : (W⁄L).Point) :
    Point.map (W' := twist W d) σ.toAlgHom (pointEquivTwist W hr hs P) =
      if σ r = r then pointEquivTwist W hr hs (Point.map (W' := W) σ.toAlgHom P)
      else -pointEquivTwist W hr hs (Point.map (W' := W) σ.toAlgHom P) := by
  have hσ : σ r = r ∨ σ r = -r := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [← map_pow, hs, σ.commutes])
  cases P with
  | zero =>
    rw [show (Point.zero : (W⁄L).Point) = 0 from rfl]
    simp only [map_zero, neg_zero, ite_self]
  | some x y h =>
    obtain ⟨_, hP⟩ := pointEquivTwist_some W hr hs h
    rw [hP, Point.map_some, Point.map_some]
    rw [(pointEquivTwist_some W hr hs _).choose_spec]
    have hY : σ (completeSquareY (W⁄L) x y) = completeSquareY (W⁄L) (σ x) (σ y) := by
      simp only [completeSquareY, map_add, map_mul, map_div₀, map_ofNat]
      change σ y + (σ (algebraMap F L W.a₁) * σ x + σ (algebraMap F L W.a₃))/2 = _
      rw [σ.commutes, σ.commutes]
      rfl
    rcases hσ with hp | hn
    · rw [if_pos hp, Point.some.injEq]
      simp only [map_mul, map_pow, AlgEquiv.toAlgHom_apply, hp, hY, and_self]
    · have hnEq : σ r ≠ r := by
        intro he
        have he' : r = -r := he.symm.trans hn
        have hz : (2 : L)*r = 0 := by linear_combination he'
        exact hr ((mul_eq_zero.mp hz).resolve_left two_ne_zero)
      rw [if_neg hnEq, Point.neg_some, Point.some.injEq]
      simp only [map_mul, map_pow, AlgEquiv.toAlgHom_apply, hn, hY, negY]
      have h₁ : ((twist W d)⁄L).a₁ = 0 := map_zero (algebraMap F L)
      have h₃ : ((twist W d)⁄L).a₃ = 0 := map_zero (algebraMap F L)
      rw [h₁, h₃]
      constructor <;> ring

/-- The identification on two-torsion is equivariant even when the
automorphism negates the square root. -/
theorem pointEquivTwist_two_torsion_action (W : Affine F) [W.IsElliptic] {r : L} {d : F}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F L d) (σ : L ≃ₐ[F] L) (P : (W⁄L).Point)
    (hP : (2 : ℕ) • P = 0) :
    Point.map (W' := twist W d) σ.toAlgHom (pointEquivTwist W hr hs P) =
      pointEquivTwist W hr hs (Point.map (W' := W) σ.toAlgHom P) := by
  rw [pointEquivTwist_action W hr hs σ P]
  let Q := pointEquivTwist W hr hs (Point.map (W' := W) σ.toAlgHom P)
  have hQ : (2 : ℕ) • Q = 0 := by
    dsimp [Q]
    rw [← map_nsmul, ← map_nsmul, hP, map_zero, map_zero]
  have he : Q = -Q := eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using hQ)
  split
  · rfl
  · exact he.symm

private theorem pointEquivTwist_neg_root (W : Affine F) [W.IsElliptic] {r : L} {d : F}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F L d) (hs' : (-r)^2 = algebraMap F L d)
    (P : (W⁄L).Point) :
    pointEquivTwist W (neg_ne_zero.mpr hr) hs' P = -pointEquivTwist W hr hs P := by
  cases P with
  | zero => simp only [show (Point.zero : (W⁄L).Point) = 0 from rfl, map_zero, neg_zero]
  | some x y h =>
    obtain ⟨_, hP⟩ := pointEquivTwist_some W hr hs h
    obtain ⟨_, hP'⟩ := pointEquivTwist_some W (neg_ne_zero.mpr hr) hs' h
    rw [hP, hP', Point.neg_some, Point.some.injEq]
    have h₁ : ((twist W d)⁄L).a₁ = 0 := map_zero (algebraMap F L)
    have h₃ : ((twist W d)⁄L).a₃ = 0 := map_zero (algebraMap F L)
    simp only [negY, h₁, h₃, zero_mul]
    constructor <;> ring

/-- The induced isomorphism on geometric two-torsion is independent of the
sign of the chosen square root. -/
theorem pointEquivTwist_eq_on_two_torsion (W : Affine F) [W.IsElliptic] {r s : L} {d : F}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F L d) (hr' : s ≠ 0) (hs' : s^2 = algebraMap F L d)
    (P : (W⁄L).Point) (hP : (2 : ℕ) • P = 0) :
    pointEquivTwist W hr hs P = pointEquivTwist W hr' hs' P := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs'.trans hs.symm) with h | h
  · subst s
    rfl
  · subst s
    rw [pointEquivTwist_neg_root W hr hs hs']
    apply eq_neg_of_add_eq_zero_left
    rw [← two_nsmul, ← map_nsmul, hP, map_zero]

/-- The comparison is an additive equivalence of the two-torsion subgroups. -/
noncomputable def pointTwoTorsionEquiv (W : Affine F) [W.IsElliptic] {r : L} {d : F}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F L d) :
    (nsmulAddMonoidHom (2 : ℕ) : (W⁄L).Point →+ (W⁄L).Point).ker ≃+
      (nsmulAddMonoidHom (2 : ℕ) : ((twist W d)⁄L).Point →+ ((twist W d)⁄L).Point).ker :=
  torsionKernelCongr (pointEquivTwist W hr hs)

section RationalTorsion

variable [NumberField F]

omit [NumberField F] in
private theorem pointEquivTwist_fixedTwo_iff (W : Affine F) [W.IsElliptic]
    {r : AlgebraicClosure F} {d : F} (hr : r ≠ 0) (hs : r^2 = algebraMap F (AlgebraicClosure F) d)
    (P : (W⁄(AlgebraicClosure F)).Point) (hP : (2 : ℕ) • P = 0) :
    pointEquivTwist W hr hs P ∈ GlobalFixedPoints (twist W d) ↔ P ∈ GlobalFixedPoints W := by
  let e := pointEquivTwist W hr hs
  have h (σ : Field.absoluteGaloisGroup F) :
      Point.map (W' := twist W d) σ.toAlgHom (e P) =
        e (Point.map (W' := W) σ.toAlgHom P) :=
    pointEquivTwist_two_torsion_action W hr hs σ P hP
  constructor
  · intro hQ σ
    apply e.injective
    change e (Point.map (W' := W) σ.toAlgHom P) = e P
    rw [← h σ]
    exact hQ σ
  · intro hQ σ
    change Point.map (W' := twist W d) σ.toAlgHom (e P) = e P
    rw [h σ]
    exact congrArg e (hQ σ)

private noncomputable def fixedTwoTorsionEquiv (W : Affine F) [W.IsElliptic]
    {r : AlgebraicClosure F} {d : F} (hr : r ≠ 0) (hs : r^2 = algebraMap F (AlgebraicClosure F) d) :
    (nsmulAddMonoidHom (2 : ℕ) :
      GlobalFixedPoints W →+ GlobalFixedPoints W).ker ≃+
    (nsmulAddMonoidHom (2 : ℕ) :
      GlobalFixedPoints (twist W d) →+ GlobalFixedPoints (twist W d)).ker := by
  let e : W.galoisRepresentation ≃+ (twist W d).galoisRepresentation := pointEquivTwist W hr hs
  let X := (nsmulAddMonoidHom (2 : ℕ) : GlobalFixedPoints W →+ GlobalFixedPoints W).ker
  let Y := (nsmulAddMonoidHom (2 : ℕ) :
    GlobalFixedPoints (twist W d) →+ GlobalFixedPoints (twist W d)).ker
  let convert (P : X) : Y := by
    have hp : (2 : ℕ) • P.val.val = 0 := congrArg Subtype.val P.property
    refine ⟨⟨e P.val.val, (pointEquivTwist_fixedTwo_iff W hr hs _ hp).mpr P.val.property⟩, ?_⟩
    apply Subtype.ext
    change (2 : ℕ) • e P.val.val = 0
    rw [← map_nsmul, hp, map_zero]
  let f : X →+ Y :=
    { toFun := convert
      map_zero' := Subtype.ext (Subtype.ext (e.map_zero))
      map_add' := fun P Q => Subtype.ext (Subtype.ext (e.map_add P.val.val Q.val.val)) }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro P Q h
    apply Subtype.ext
    apply Subtype.ext
    apply e.injective
    exact congrArg (fun x : Y => x.val.val) h
  · intro Q
    let P := e.symm Q.val.val
    have hQ : (2 : ℕ) • Q.val.val = 0 := congrArg Subtype.val Q.property
    have hP : (2 : ℕ) • P = 0 := by
      change (2 : ℕ) • e.symm Q.val.val = 0
      rw [← map_nsmul, hQ, map_zero]
    have he : e P = Q.val.val := e.apply_symm_apply _
    have hz : e P ∈ GlobalFixedPoints (twist W d) := by rw [he]; exact Q.val.property
    have hp : P ∈ GlobalFixedPoints W := (pointEquivTwist_fixedTwo_iff W hr hs P hP).mp hz
    refine ⟨⟨⟨P, hp⟩, Subtype.ext hP⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact he

/-- A quadratic twist preserves rational two-torsion over the base number field. -/
noncomputable def rationalTwoTorsionEquiv (W : Affine F) [W.IsElliptic] {d : F} (hd : d ≠ 0) :
    (nsmulAddMonoidHom (2 : ℕ) : W.Point →+ W.Point).ker ≃+
      (nsmulAddMonoidHom (2 : ℕ) : (twist W d).Point →+ (twist W d).Point).ker := by
  let h := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) d) (n := 2) (by decide)
  let r := Classical.choose h
  have hs : r^2 = algebraMap F (AlgebraicClosure F) d := Classical.choose_spec h
  have hr : r ≠ 0 := by
    intro hzero
    have he : algebraMap F (AlgebraicClosure F) d = 0 := by simp [← hs, hzero]
    exact hd ((algebraMap F (AlgebraicClosure F)).injective (by simpa using he))
  exact (torsionKernelCongr (rationalPointsEquivFixed W)).trans
    ((fixedTwoTorsionEquiv W hr hs).trans
      (torsionKernelCongr (rationalPointsEquivFixed (twist W d))).symm)

end RationalTorsion

end BSDQuadraticTwist

#print axioms BSDQuadraticTwist.pointEquivTwist
#print axioms BSDQuadraticTwist.exists_variableChange_of_square
#print axioms BSDQuadraticTwist.exists_squarefree_twist_model
#print axioms BSDQuadraticTwist.pointEquivTwist_two_torsion_action
#print axioms BSDQuadraticTwist.pointEquivTwist_eq_on_two_torsion
#print axioms BSDQuadraticTwist.pointEquivTwist_baseChange
#print axioms BSDQuadraticTwist.rationalTwoTorsionEquiv
#print axioms BSDQuadraticTwist.twist_baseChange
