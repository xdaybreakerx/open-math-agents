import OMAStatements.S_oeis_a019459
import Mathlib

namespace OEISA019459

open PowerSeries OMA.S_oeis_a019459

theorem disproof : ¬ (type_of% @OMA.S_oeis_a019459.main) := by
  intro h
  have h0 := congrArg (constantCoeff) h
  have hP : constantCoeff P = 1 := by simp [P]
  have hQ : constantCoeff Q = 1 := by simp [Q]
  rw [map_mul, PowerSeries.constantCoeff_inv, hP, hQ] at h0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk] at h0
  norm_num at h0

end OEISA019459

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a019459.main) := OEISA019459.disproof
