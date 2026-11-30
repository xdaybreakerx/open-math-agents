import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Oceanswave
/-! Proves `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1`: identifies
`(((q : ℝ) ^ 2 : ℝ) : ℂ) ^ ((s - 1) / 2) = (q : ℂ) ^ (s - 1)` for `q > 0` via `Complex.cpow_def_of_ne_zero`
and `Real.log_pow`, and evaluates the global reflection `F (2 - conj s) = -conj (F s)` on the
critical-line points `z = 1 + (1 / (k + 1)) * I` to deduce `(F z).re = 0`. -/

private lemma q_sq_cpow (q : ℕ) [NeZero q] (s : ℂ) :
    (((q : ℝ) ^ 2 : ℝ) : ℂ) ^ ((s - 1) / 2) = (q : ℂ) ^ (s - 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hq2_ne : (((q : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos hq_pos 2).ne'
  rw [Complex.cpow_def_of_ne_zero hq2_ne, Complex.cpow_def_of_ne_zero hq_ne]
  rw [← Complex.ofReal_log (pow_nonneg hq_pos.le 2), Real.log_pow, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_log hq_pos.le]
  congr 1
  push_cast
  ring

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h2 E hE
  obtain ⟨N, hN, hcomp⟩ := h2 E
  refine ⟨N, hN, fun q hq hdvd χ => ?_⟩
  obtain ⟨F, hdiff, hser, hrefl⟩ := hcomp q hdvd χ
  refine ⟨F, hdiff, ?_, ?_⟩
  · intro s hs
    rw [q_sq_cpow q s]
    exact hser s hs
  · intro k
    let z : ℂ := 1 + (1 / ((k : ℂ) + 1)) * Complex.I
    have hz : 2 - starRingEnd ℂ z = z := by
      simp only [z, map_add, map_one, map_mul, map_div₀, map_natCast, Complex.conj_I]
      ring
    have hfz : F z = -starRingEnd ℂ (F z) := by
      have h := hrefl z
      rwa [hz] at h
    have hre : (F z).re = -(F z).re := by
      have h := congrArg Complex.re hfz
      simpa only [Complex.neg_re, Complex.conj_re] using h
    linarith
