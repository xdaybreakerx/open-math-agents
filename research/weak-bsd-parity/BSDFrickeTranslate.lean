import BSDFrickeMellin
import Mathlib.NumberTheory.DirichletCharacter.GaussSum

/-! Fricke transformation of rational translates of the weight-two form. -/
namespace BSDFrickeTranslate
open WeierstrassCurve BSDFrickeMellin MatrixGroups UpperHalfPlane
open scoped Matrix ModularForm Real Topology

variable {E : Affine ℚ} (M : FrickeModel E)

theorem fricke_value (z : ℍ) :
    M.form (frickeMatrix M.level M.level_pos • z) =
      M.eigenvalue * (M.level : ℂ) * (z : ℂ)^2 * M.form z := by
  let g := frickeMatrix M.level M.level_pos
  have hN : (M.level : ℂ) ≠ 0 := by exact_mod_cast M.level_pos.ne'
  have hd : g.det.val = (M.level : ℝ) := by
    change Matrix.det (!![0, -1; (M.level : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ) = _
    simp [Matrix.det_fin_two]
  have hp : 0 < g.det.val := by rw [hd]; exact_mod_cast M.level_pos
  have hden : denom g z = (M.level : ℂ) * z := by simp [denom, g, frickeMatrix]
  have he := congrFun M.slash_eq z
  change (((fun τ : ℍ => M.form τ) ∣[(2 : ℤ)] g) z) = _ at he
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hp, ContinuousAlgEquiv.refl_apply,
    abs_of_pos hp, hd, hden] at he
  norm_num [zpow_neg] at he
  have hh : M.form (g • z) * (M.level : ℂ) =
      M.eigenvalue * M.form z * ((M.level : ℂ) * z)^2 := by
    apply (div_eq_iff (pow_ne_zero 2 (mul_ne_zero hN z.ne_zero))).mp
    simpa [div_eq_mul_inv] using he
  apply mul_right_cancel₀ hN
  rw [show frickeMatrix M.level M.level_pos = g from rfl, hh]
  ring

theorem fricke_arg {N : ℕ} (hn : 0 < N) (z : ℍ) :
    ((frickeMatrix N hn • z : ℍ) : ℂ) = -1 / ((N : ℂ) * z) := by
  have hd : 0 < (frickeMatrix N hn).det.val := by
    change 0 < Matrix.det (!![0, -1; (N : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ)
    simpa [Matrix.det_fin_two] using hn
  rw [coe_smul_of_det_pos hd]
  simp [frickeMatrix, num, denom]

noncomputable def shift (z : ℍ) (b p : ℕ) : ℍ :=
  ⟨(z : ℂ) + (b : ℂ) / p, by simpa [Complex.div_im] using z.im_pos⟩

@[simp] theorem coe_shift (z : ℍ) (b p : ℕ) :
    (shift z b p : ℂ) = z + (b : ℂ) / p := rfl

private theorem transform (a j b p : ℕ) (h : a*p = 1+j*M.level*b) (w : ℍ) :
    ∃ z : ℍ, (z : ℂ) = ((a : ℂ)*w+j)/((M.level : ℂ)*b*w+p) ∧
      M.form z = ((M.level : ℂ)*b*w+p)^2 * M.form w := by
  let γ : SL(2, ℤ) := ⟨!![(a : ℤ), j; (M.level : ℤ)*b, p], by
    have hh : (a : ℤ)*p = 1+(j : ℤ)*M.level*b := by exact_mod_cast h
    rw [Matrix.det_fin_two]
    change (a : ℤ)*p - j*((M.level : ℤ)*b) = 1
    linear_combination hh⟩
  have hg : γ ∈ CongruenceSubgroup.Gamma0 M.level := by
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [γ]
  refine ⟨γ • w, ?_, ?_⟩
  · rw [coe_specialLinearGroup_apply]; simp [γ]
  · have he := SlashInvariantForm.slash_action_eqn_SL'' M.form hg w
    have he' : denom γ w = (M.level : ℂ)*b*w+p := by
      change (((((M.level : ℤ)*b : ℤ) : ℝ) : ℂ) * w + (((p : ℤ) : ℝ) : ℂ)) = _
      push_cast
      rfl
    rw [he'] at he
    simpa using he


set_option maxHeartbeats 800000 in
theorem reflect_translate {p a j b : ℕ} (hp : 0 < p)
    (h : a*p = 1+j*M.level*b) (z : ℍ) :
    M.form (shift (frickeMatrix (M.level*p^2) (by have := M.level_pos; positivity) • z) j p) =
      M.eigenvalue * ((M.level*p^2 : ℕ) : ℂ) * (z : ℂ)^2 * M.form (shift z b p) := by
  let y := shift z b p
  let w := frickeMatrix M.level M.level_pos • y
  obtain ⟨x, hx, hf⟩ := transform M a j b p h w
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hn : (M.level : ℂ) ≠ 0 := by exact_mod_cast M.level_pos.ne'
  have hy : (y : ℂ) ≠ 0 := y.ne_zero
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hw : (w : ℂ) = -1 / ((M.level : ℂ)*y) := fricke_arg _ _
  have hy' : (y : ℂ) = z + (b : ℂ)/p := rfl
  have hden : (M.level : ℂ)*b*w+p = (p : ℂ)*z/y := by
    rw [hw]
    field_simp
    rw [hy']
    field_simp
    ring
  have ha : (a : ℂ)*p = 1+(j : ℂ)*M.level*b := by exact_mod_cast h
  have he : x = shift (frickeMatrix (M.level*p^2) (by have := M.level_pos; positivity) • z) j p := by
    apply UpperHalfPlane.ext
    rw [hx, hden, hw, coe_shift _ j p, fricke_arg]
    push_cast
    field_simp
    rw [hy']
    field_simp
    linear_combination -ha
  rw [← he, hf, hden, show M.form w = _ from fricke_value M y]
  change _ = _ * M.form y
  push_cast
  field_simp

end BSDFrickeTranslate
#print axioms BSDFrickeTranslate.reflect_translate

namespace BSDFrickeTranslate
open WeierstrassCurve BSDFrickeMellin MatrixGroups UpperHalfPlane
open scoped Matrix ModularForm Real Topology

variable {E : Affine ℚ} (M : FrickeModel E)
variable {p : ℕ} [NeZero p]

noncomputable def weighted (χ : MulChar (ZMod p) ℂ) (z : ℍ) : ℂ :=
  ∑ j : ZMod p, χ j * M.form (shift z j.val p)

private theorem matrix_entry (j b : ZMod p) (hb : -(M.level : ZMod p)*j*b = 1) :
    ∃ a : ℕ, a*p = 1+j.val*M.level*b.val := by
  suffices p ∣ 1+j.val*M.level*b.val by
    obtain ⟨a,ha⟩ := this
    exact ⟨a, (mul_comm a p).trans ha.symm⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  linear_combination -hb

theorem weighted_transform (χ : MulChar (ZMod p) ℂ) (hχ : χ.IsQuadratic)
    (hN : χ (-(M.level : ZMod p)) = 1) (z : ℍ) :
    weighted M χ (frickeMatrix (M.level*p^2) (mul_pos M.level_pos (pow_pos (NeZero.pos p) 2)) • z) =
      M.eigenvalue * ((M.level*p^2 : ℕ) : ℂ) * (z : ℂ)^2 * weighted M χ z := by
  classical
  have hn : IsUnit (-(M.level : ZMod p)) := by
    by_contra h
    exact zero_ne_one ((χ.map_nonunit h).symm.trans hN)
  let b : ZMod p → ZMod p := fun j =>
    if hj : IsUnit j then (↑((hn.unit * hj.unit)⁻¹) : ZMod p) else j
  have hb (j : (ZMod p)ˣ) : b j = ↑((hn.unit * j)⁻¹) := by
    simp [b, j.isUnit]
  have hinv : Function.Involutive b := by
    intro j
    by_cases hj : IsUnit j
    · obtain ⟨j, rfl⟩ := hj
      rw [hb, hb, mul_inv, inv_inv, inv_mul_cancel_left]
    · simp [b, hj]
  unfold weighted
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Function.Involutive.toPerm b hinv)
  intro j
  change χ j * _ = _ * (χ (b j) * M.form (shift z (b j).val p))
  by_cases hj : IsUnit j
  · obtain ⟨j, rfl⟩ := hj
    have hb' : χ (b j) = χ j := by
      rw [hb, ← Ring.inverse_unit, ← MulChar.inv_apply, hχ.inv, Units.val_mul, map_mul, IsUnit.unit_spec, hN, one_mul]
    have hprod : -(M.level : ZMod p)*(j : ZMod p)*b j = 1 := by
      rw [hb]
      exact Units.mul_inv (hn.unit * j)
    obtain ⟨a, ha⟩ := matrix_entry M _ _ hprod
    rw [reflect_translate M (NeZero.pos p) ha, hb']
    ring
  · simp [b, hj, χ.map_nonunit hj]

end BSDFrickeTranslate
#print axioms BSDFrickeTranslate.weighted_transform
