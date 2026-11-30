import OMAStatements.S_mo_193974
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193974.main) := by
  intro h
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) = (1 + Real.sqrt 5) / 4 := by
    rw [show Real.pi * ((3 / 10 : ℚ) : ℝ) = Real.pi / 2 - Real.pi / 5 by push_cast; ring,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_five]
  have h2 : Real.sin (Real.pi * ((1 / 10 : ℚ) : ℝ)) = (Real.sqrt 5 - 1) / 4 := by
    rw [show Real.pi * ((1 / 10 : ℚ) : ℝ) = Real.pi / 2 - 2 * (Real.pi / 5) by push_cast; ring,
      Real.sin_pi_div_two_sub, Real.cos_two_mul, Real.cos_pi_div_five]
    linear_combination (1 / 8) * hs
  have := h (1 / 10) (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨2, -2, 1, Or.inl (by norm_num), by rw [h1, h2]; push_cast; ring⟩
  norm_num at this
