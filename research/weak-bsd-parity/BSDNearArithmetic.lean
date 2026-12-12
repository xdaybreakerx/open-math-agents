import BSDLocalDoublingIndex

/-! Bounds for adding a point near infinity on a split cubic over an ultrametric field. -/
namespace BSDNearArithmetic
open BSDSplitCubic WeierstrassCurve Affine IsUltrametricDist
open scoped Classical
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

structure Bound (a b c : K) (R : ℝ) : Prop where
  one : 1 ≤ R
  first : ‖a‖ ≤ R
  second : ‖b‖ ≤ R
  third : ‖c‖ ≤ R

omit [IsUltrametricDist K] in
theorem exists_bound (a b c : K) : ∃ R, Bound a b c R :=
  ⟨max 1 (max ‖a‖ (max ‖b‖ ‖c‖)), by constructor <;> simp⟩

variable {a b c x y z w : K} {R : ℝ}

theorem add_le {A B : K} {r : ℝ} (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) : ‖A+B‖ ≤ r :=
  (norm_add_le_max A B).trans (max_le ha hb)

theorem sub_le {A B : K} {r : ℝ} (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) : ‖A-B‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact add_le ha (by rwa [norm_neg])

omit [IsUltrametricDist K] in
theorem mul_le {A B : K} {r s : ℝ} (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ s) : ‖A*B‖ ≤ r*s := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem twice {A : K} {r : ℝ} (ha : ‖A‖ ≤ r) : ‖2*A‖ ≤ r := by
  rw [two_mul]
  exact add_le ha ha

theorem sub_eq_left {A B : K} (h : ‖B‖ < ‖A‖) : ‖A-B‖ = ‖A‖ := by
  have ha := sub_le (A := A) (B := B) le_rfl h.le
  apply le_antisymm ha
  have hh := norm_add_le_max (A-B) B
  rw [sub_add_cancel] at hh
  exact (le_max_iff.mp hh).resolve_right h.not_ge

theorem sub_eq_right {A B : K} (h : ‖A‖ < ‖B‖) : ‖A-B‖ = ‖B‖ := by
  rw [norm_sub_rev,sub_eq_left h]

theorem ordinate (h : Bound a b c R) (hx : ‖x‖ ≤ R) (he : (model a b c).Equation x y) :
    ‖y‖^2 ≤ R^3 := by
  rw [← norm_pow,(model_equation_iff _ _ _ _ _).mp he,show R^3 = R*R*R by ring]
  exact mul_le (mul_le (sub_le hx h.first) (sub_le hx h.second)) (sub_le hx h.third)

theorem ordinate_exact (h : Bound a b c R) (hx : R < ‖x‖) (he : (model a b c).Equation x y) :
    ‖y‖^2 = ‖x‖^3 := by
  rw [← norm_pow,(model_equation_iff _ _ _ _ _).mp he,norm_mul,norm_mul,
    sub_eq_left (h.first.trans_lt hx),sub_eq_left (h.second.trans_lt hx),sub_eq_left (h.third.trans_lt hx)]
  ring

omit [IsUltrametricDist K] in
theorem identity [DecidableEq K] (hx : (model a b c).Equation x y)
    (hz : (model a b c).Equation z w) (hne : x ≠ z) :
    (model a b c).addX x z ((model a b c).slope x z y w) * (x-z)^2 =
      x*z*(x+z - 2*(a+b+c)) + (a*b+a*c+b*c)*(x+z) - 2*(a*b*c + y*w) := by
  rw [slope_of_X_ne hne]
  simp only [addX,model,zero_mul,add_zero]
  rw [model_equation_iff] at hx hz
  have := sub_ne_zero.mpr hne
  field_simp
  linear_combination hx + hz

theorem add_bound [DecidableEq K] (h : Bound a b c R) (hx : ‖x‖ ≤ R) (hz : R < ‖z‖)
    (he : (model a b c).Equation x y) (hf : (model a b c).Equation z w) :
    ‖(model a b c).addX x z ((model a b c).slope x z y w)‖ ≤ R := by
  have hr : 0 < R := zero_lt_one.trans_le h.one
  have hne : x ≠ z := fun he => (hx.trans_lt hz).ne (congrArg norm he)
  have hy := ordinate h hx he
  have hw := ordinate_exact h hz hf
  have hyw : ‖y*w‖ ≤ R*‖z‖^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_mul,mul_pow,hw]
    calc
      _ ≤ R^3 * ‖z‖^3 := by gcongr
      _ = R^2 * ‖z‖^3 * R := by ring
      _ ≤ R^2 * ‖z‖^3 * ‖z‖ := by gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (pow_pos (hr.trans hz) 2)
  rw [← sub_eq_right (hx.trans_lt hz), ← norm_pow,← norm_mul,identity he hf hne,
    norm_pow,sub_eq_right (hx.trans_lt hz)]
  have ha := h.first
  have hb := h.second
  have hc := h.third
  have hs : ‖x+z‖ ≤ ‖z‖ := add_le (hx.trans hz.le) le_rfl
  have ht : ‖a+b+c‖ ≤ ‖z‖ := (add_le (add_le ha hb) hc).trans hz.le
  rw [show R*‖z‖^2 = R*‖z‖*‖z‖ by ring]
  apply sub_le
  · apply add_le
    · exact mul_le (mul_le hx le_rfl) (sub_le hs (twice ht))
    · exact mul_le (add_le (add_le (mul_le ha (hb.trans hz.le)) (mul_le ha (hc.trans hz.le)))
        (mul_le hb (hc.trans hz.le))) hs
  · apply twice
    apply add_le
    · exact mul_le (mul_le ha (hb.trans hz.le)) (hc.trans hz.le)
    · rwa [mul_assoc,← pow_two]


theorem double [DecidableEq K] [CharZero K] (h : Bound a b c R) (hx : R < ‖x‖)
    (he : (model a b c).Equation x y) :
    ‖(model a b c).addX x x ((model a b c).slope x x y y) - a‖ * ‖(2 : K)‖^2 = ‖x‖ := by
  have hr : 0 < R := zero_lt_one.trans_le h.one
  have hp := hr.trans hx
  have hy := ordinate_exact h hx he
  have hn : y ≠ 0 := fun hz => by
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ (0 : ℕ))] at hy
    exact (pow_pos hp 3).ne hy
  have ha : ‖(x-a)^2‖ = ‖x‖^2 := by rw [norm_pow,sub_eq_left (h.first.trans_lt hx)]
  have hb : ‖rootProduct a b c‖ < ‖(x-a)^2‖ := by
    rw [ha]
    have hh := mul_le (sub_le h.first h.second) (sub_le h.first h.third)
    exact hh.trans_lt (by rw [← pow_two]; gcongr)
  rw [← halfCoordinate_sq_eq_duplication _ _ _ _ _ hn ((model_equation_iff _ _ _ _ _).mp he),
    norm_pow,halfCoordinate,norm_div,sub_eq_left hb,ha,norm_mul,div_pow,mul_pow,hy]
  have ht : ‖(2 : K)‖ ≠ 0 := norm_ne_zero_iff.mpr two_ne_zero
  field_simp

end BSDNearArithmetic
#print axioms BSDNearArithmetic.add_bound
