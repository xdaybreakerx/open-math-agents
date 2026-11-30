import OMAStatements.S_mo_271912
import Mathlib

/-!
# The one-dimensional block similarity condition as a quadratic in `t`

Multiply `d - (a + b / t - t c)` by `t ≠ 0`: the product is `c t^2 + (d - a) t - b`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_271912.main := by
  intro a b c d t ht
  have h2 : (d - (a + b / t - t * c)) * t = c * t ^ 2 + (d - a) * t - b := by
    field_simp
    ring
  rw [← h2, mul_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact Or.inl h
  · rintro (h | h)
    · exact h
    · exact absurd h ht
