import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1

-- Credit: @Oceanswave
/-! Proves `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1`: writes
`r ∈ [0, 1) ∩ ℚ` in lowest terms as `a / c` (`a = r.num.toNat`, `c = r.den`, `Nat.Coprime a c`),
and lifts the explicit bound on `(0, 1)` to `=O[𝓝[>] 0]` via `Ioo_mem_nhdsGT` and
`Real.rpow_natCast`. -/

open Complex Filter Asymptotics Topology

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro h2 E hE r hr0 hr1 N
  let a : ℕ := r.num.toNat
  let c : ℕ := r.den
  have hc_pos : 0 < c := r.pos
  have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
  have ha_cast : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_nn
  have ha_abs : a = r.num.natAbs := by
    have : (a : ℤ) = (r.num.natAbs : ℤ) := ha_cast.trans (Int.natAbs_of_nonneg hnum_nn).symm
    exact_mod_cast this
  have hcop : Nat.Coprime a c := by
    rw [ha_abs]
    exact r.reduced
  have ha_lt : a < c := by
    have h1 : (r.num : ℚ) / (r.den : ℚ) < 1 := by
      rwa [Rat.num_div_den]
    have hden_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr hc_pos
    have h2' : (r.num : ℚ) < (r.den : ℚ) := (div_lt_one hden_pos).mp h1
    have h3 : r.num < (c : ℤ) := by exact_mod_cast h2'
    omega
  have hr_eq : (r : ℝ) = (a : ℝ) / (c : ℝ) := by
    rw [Rat.cast_def, ← ha_cast]
    push_cast
    rfl
  obtain ⟨C, _, hC⟩ := h2 E a c hc_pos ha_lt hcop N
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun y hy => ?_⟩
  rw [hr_eq, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hy.1.le N)]
  exact hC y hy.1 hy.2
