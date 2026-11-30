import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R2.H2.R1
-- Credit: @kulltc

/-!
# From bounded residues to all integer entries in the transformation law

This step is an implication between two forms of the same transformation law for the series
`∑ aₙ exp (2 π i n z)` on vertical lines: the form with natural numbers `a, d < c` such that
`a d ≡ 1 (mod c)` implies the form with arbitrary integers `A, B, C, D` such that `A D - B C = 1`.
Nothing about elliptic curves or modularity is proved here: the coefficients enter as an arbitrary
sequence, and the law itself is the other hypothesis of the reduction.

The argument: write `C = σ c` with `σ = ±1` and `c = |C|`, and let `a`, `d` be the residues of `σ A`,
`σ D` modulo `c`. Then `A / C` and `a / c` differ by an integer, as do `-D / C` and `-d / c`, and
`exp (2 π i n z)` does not change when `z` moves by an integer; `C² = c²`; and `a d ≡ 1 (mod c)`
because `A D = 1 + B C`.

The file is self-contained: two lemmas proved from Mathlib and the final theorem.
-/

/-- The function `z ↦ exp (2 π i n z)` does not change when `z` is moved by an integer. -/
private lemma exp_two_pi_shift (n : ℕ) (k : ℤ) (z : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * n * (z + k)) =
      Complex.exp (2 * Real.pi * Complex.I * n * z) := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * n * (z + k) =
      2 * Real.pi * Complex.I * n * z + ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Normalising the entries in a transformation law on vertical lines.** Suppose that for all
`c > 0` divisible by `N` and all residues `a, d < c` with `a d ≡ 1 (mod c)` the series with
coefficients `u` satisfies the law relating its values at `a / c + i / (c² t)` and at `-d / c + i t`.
Then the same law holds for all integers `A, B, C, D` with `A D - B C = 1`, `N ∣ C` and `C ≠ 0`:
write `C = σ c` with `σ = ±1` and `c = |C|`, and replace `σ A` and `σ D` by their residues modulo
`c`; this moves `A / C` and `-D / C` by integers, which the exponentials do not see, and it keeps
`a d ≡ 1` because `A D = 1 + B C`. -/
private lemma law_int_of_law_nat (u : ℕ → ℂ) (N : ℕ)
    (h : ∀ c : ℕ, 0 < c → N ∣ c → ∀ a d : ℕ, a < c → d < c → a * d ≡ 1 [MOD c] →
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, u n * Complex.exp (2 * Real.pi * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((c : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((c : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, u n *
            Complex.exp (2 * Real.pi * Complex.I * n * (((-(d : ℝ) / (c : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ)))) :
    ∀ A B C D : ℤ, A * D - B * C = 1 → (N : ℤ) ∣ C → C ≠ 0 →
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, u n * Complex.exp (2 * Real.pi * Complex.I * n *
          ((((A : ℝ) / (C : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((C : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((C : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, u n *
            Complex.exp (2 * Real.pi * Complex.I * n * (((-(D : ℝ) / (C : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ))) := by
  intro A B C D hdet hN hC t ht
  obtain ⟨c, hc, hNc, σ, hσ, hσC⟩ :
      ∃ c : ℕ, 0 < c ∧ N ∣ c ∧ ∃ σ : ℤ, σ * σ = 1 ∧ C = σ * (c : ℤ) := by
    refine ⟨C.natAbs, Int.natAbs_pos.mpr hC, Int.natCast_dvd.mp hN, ?_⟩
    rcases Int.natAbs_eq C with h1 | h1
    · exact ⟨1, by norm_num, by rw [one_mul]; exact h1⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_mul]; exact h1⟩
  have hcZ : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcZpos : (0 : ℤ) < c := by exact_mod_cast hc
  obtain ⟨a, haeq⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (σ * A) hcZ)
  obtain ⟨d, hdeq⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (σ * D) hcZ)
  have ha : a < c := by
    have := Int.emod_lt_of_pos (σ * A) hcZpos
    rw [haeq] at this
    exact_mod_cast this
  have hd : d < c := by
    have := Int.emod_lt_of_pos (σ * D) hcZpos
    rw [hdeq] at this
    exact_mod_cast this
  have hAdiv : σ * A = (c : ℤ) * (σ * A / c) + a := by
    rw [← haeq]
    exact (Int.mul_ediv_add_emod (σ * A) c).symm
  have hDdiv : σ * D = (c : ℤ) * (σ * D / c) + d := by
    rw [← hdeq]
    exact (Int.mul_ediv_add_emod (σ * D) c).symm
  have hmod : a * d ≡ 1 [MOD c] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    have h1 : (a : ℤ) * d ≡ σ * A * (σ * D) [ZMOD c] := by
      rw [← haeq, ← hdeq]
      exact (Int.mod_modEq _ _).mul (Int.mod_modEq _ _)
    have h2 : σ * A * (σ * D) = 1 + (c : ℤ) * (B * σ) := by
      have h3 : σ * A * (σ * D) = σ * σ * (A * D) := by ring
      rw [h3, hσ, one_mul]
      rw [hσC] at hdet
      linear_combination hdet
    rw [h2] at h1
    refine h1.trans (Int.modEq_iff_dvd.mpr ⟨-(B * σ), ?_⟩)
    ring
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hσR : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  have hσne : (σ : ℝ) ≠ 0 := by
    intro h0
    rw [h0] at hσR
    norm_num at hσR
  have hCR : (C : ℝ) = σ * c := by exact_mod_cast hσC
  have hAR : (σ : ℝ) * A = c * ((σ * A / (c : ℤ) : ℤ) : ℝ) + a := by exact_mod_cast hAdiv
  have hDR : (σ : ℝ) * D = c * ((σ * D / (c : ℤ) : ℤ) : ℝ) + d := by exact_mod_cast hDdiv
  have e3 : (C : ℝ) ^ 2 = (c : ℝ) ^ 2 := by
    rw [hCR]
    linear_combination ((c : ℝ) ^ 2) * hσR
  have e1 : (A : ℝ) / C = (a : ℝ) / c + ((σ * A / (c : ℤ) : ℤ) : ℝ) := by
    have h1 : (A : ℝ) / (σ * c) = (σ * A) / c := by
      rw [div_eq_div_iff (mul_ne_zero hσne hcR) hcR]
      linear_combination (-(A : ℝ) * c) * hσR
    rw [hCR, h1, hAR, add_div, mul_div_cancel_left₀ _ hcR]
    ring
  have e2 : -(D : ℝ) / C = -(d : ℝ) / c + ((-(σ * D / (c : ℤ)) : ℤ) : ℝ) := by
    have h1 : -(D : ℝ) / (σ * c) = -(σ * D) / c := by
      rw [div_eq_div_iff (mul_ne_zero hσne hcR) hcR]
      linear_combination ((D : ℝ) * c) * hσR
    rw [hCR, h1, hDR, neg_add, add_div, neg_mul_eq_mul_neg, mul_div_cancel_left₀ _ hcR]
    push_cast
    ring
  have hL : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * n *
      ((((A : ℝ) / (C : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((C : ℝ) ^ 2 * t) : ℝ) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * n *
        ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((c : ℝ) ^ 2 * t) : ℝ) : ℂ))) := by
    intro n
    rw [e3, e1, Complex.ofReal_add, Complex.ofReal_intCast, add_right_comm, exp_two_pi_shift]
  have hR : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * n *
      (((-(D : ℝ) / (C : ℝ) : ℝ) : ℂ) + Complex.I * (t : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * n *
        (((-(d : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * (t : ℂ))) := by
    intro n
    rw [e2, Complex.ofReal_add, Complex.ofReal_intCast, add_right_comm, exp_two_pi_shift]
  have key := h c hc hNc a d ha hd hmod t ht
  simp_rw [hL, hR, e3]
  exact key

/-- **Normalising the transformation law**: if for every elliptic curve over `ℚ` the law holds for
bounded natural residues `a, d < c` with `a d ≡ 1 (mod c)`, then for every such curve it holds for all
integer entries `A, B, C, D` with `A D - B C = 1`: step `H1` of the reduction
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R2.H2.R1`. This is an implication between two
forms of the law; it does not prove the law. -/
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h E _
  obtain ⟨N, hN, hlaw⟩ := h E
  exact ⟨N, hN, law_int_of_law_nat (fun n => (E.LFunction n : ℂ)) N hlaw⟩
