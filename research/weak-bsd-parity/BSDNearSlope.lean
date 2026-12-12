import BSDNearSubgroup

/-! Two slope identities separate distinct cosets of the subgroup near infinity. -/
namespace BSDNearSlope
open BSDSplitCubic BSDNearArithmetic BSDNearSubgroup WeierstrassCurve Affine
open scoped Classical
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {a b c x y z w : K} [(model a b c).IsElliptic] {R : ℝ}
local notation "W" => (model a b c)

def D (a b c x z : K) : K := x^2 + x*z + z^2 - (a+b+c)*(x+z) + (a*b+a*c+b*c)

omit [IsUltrametricDist K] [(model a b c).IsElliptic] in
theorem identities [DecidableEq K] (he : (W).Equation x y) (hf : (W).Equation z w)
    (hv : ¬ (x = z ∧ y = (W).negY z ((W).negY z w))) :
    let m := (W).slope x z y ((W).negY z w)
    m*(x-z) = y+w ∧ m*(y-w) = D a b c x z := by
  dsimp only
  have hne : ¬ (x = z ∧ y = w) := by simpa only [negY_negY] using hv
  rw [model_equation_iff] at he hf
  by_cases h : x = z
  · subst z
    have hy := (sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans hf.symm)).resolve_left (fun h => hne ⟨rfl,h⟩)
    have hn : y-w ≠ 0 := sub_ne_zero.mpr (fun h => hne ⟨rfl,h⟩)
    rw [slope_of_Y_ne rfl (fun h => hv ⟨rfl,h⟩)]
    simp only [model,negY,zero_mul,sub_zero]
    rw [show -y = w by rw [hy,neg_neg],div_mul_cancel₀ _ hn]
    constructor
    · rw [sub_self,mul_zero,hy,neg_add_cancel]
    unfold D
    ring
  rw [slope_of_X_ne h]
  simp only [model,negY,zero_mul,sub_zero,sub_neg_eq_add]
  have ht := sub_ne_zero.mpr h
  refine ⟨div_mul_cancel₀ _ ht,?_⟩
  unfold D
  field_simp
  linear_combination he - hf

omit [IsUltrametricDist K] in
theorem no_diagonal (he : (W).Equation x y) (hy : y+y = 0) (hd : D a b c x x = 0) : False := by
  have h := ((nonsingular_iff' _ _).mp (equation_iff_nonsingular.mp he)).2
  simp only [model,zero_mul,add_zero] at h
  unfold D at hd
  rcases h with h|h
  · apply h
    linear_combination -hd
  exact h ((two_mul y).trans hy)

omit [(model a b c).IsElliptic] in
theorem bounded (h : Bound a b c R) {he : (W).Nonsingular x y} {hf : (W).Nonsingular z w}
    (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hn : Point.some x y he - Point.some z w hf ∉ group h) :
    ∃ m : K, ‖m‖ ≤ R ∧ m*(x-z) = y+w ∧ m*(y-w) = D a b c x z := by
  rw [sub_eq_add_neg,Point.neg_some] at hn
  have hv : ¬ (x = z ∧ y = (W).negY z ((W).negY z w)) := by
    rintro ⟨r,s⟩
    rw [Point.add_of_Y_eq r s] at hn
    exact hn (group h).zero_mem
  rw [Point.add_some hv] at hn
  let m := (W).slope x z y ((W).negY z w)
  refine ⟨m,?_,identities he.1 hf.1 hv⟩
  have hi : ‖(W).addX x z m‖ ≤ R := le_of_not_gt hn
  have ht : m^2 = (W).addX x z m + (x+z-(a+b+c)) := by simp [addX,model]; ring
  have hm : ‖m‖^2 ≤ R := by
    rw [← norm_pow,ht]
    exact add_le hi (sub_le (add_le hx hz) (add_le (add_le h.first h.second) h.third))
  nlinarith [h.one]

end BSDNearSlope
#print axioms BSDNearSlope.bounded
