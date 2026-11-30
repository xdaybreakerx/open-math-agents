import FormalConjectures.OEIS.«105751»

-- SPDX-License-Identifier: Apache-2.0
-- Original proof: eitanteperman; Gaussian integer pairing: B221393.

open Finset OeisA105751

theorem OMA.solution : type_of% @OeisA105751.prime_divides_some_term := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨m, hm⟩
  · exact ⟨4, by norm_num [a_4]⟩
  let g (k : ℕ) : GaussianInt := ⟨1, k⟩
  have ha (n : ℕ) : a n = (∏ k ∈ range (n + 1), g k).im := by
    have h : (∏ k ∈ range (n + 1), (1 + (k : ℂ) * Complex.I)) =
        GaussianInt.toComplex (∏ k ∈ range (n + 1), g k) := by
      rw [map_prod]; refine prod_congr rfl fun k _ => ?_
      rw [GaussianInt.toComplex_def']; push_cast; ring
    rw [a, h, ← GaussianInt.intCast_im, Int.floor_intCast]
  set Z : GaussianInt := ∏ k ∈ range p, g k with hZ
  have hdvd : (p : ℤ) ∣ Z.im := by
    conv_rhs =>
      rw [hZ, hm, prod_range_succ', two_mul, prod_range_add,
        ← prod_range_reflect (fun k => g (m + k + 1)) m, ← prod_mul_distrib,
        show g 0 = 1 by rfl, mul_one]
    refine prod_induction _ (fun z : GaussianInt => (p : ℤ) ∣ z.im) ?_ (dvd_zero _) ?_
    · intro x y hx hy
      exact dvd_add (hy.mul_left x.re) (hx.mul_right y.re)
    · intro k hk
      have := mem_range.mp hk
      exact ⟨1, by simp [Zsqrtd.im_mul, g]; omega⟩
  by_cases him : Z.im = 0
  · have hnz : Z ≠ 0 := prod_ne_zero_iff.2 fun k _ h => one_ne_zero (congrArg Zsqrtd.re h)
    have hre : Z.re ≠ 0 := fun h => hnz (Zsqrtd.ext h him)
    have h : a p = Z.re * p := by
      rw [ha, prod_range_succ, ← hZ, Zsqrtd.im_mul, him]; simp [g]
    exact ⟨p, by simp [h, hre, hp.ne_zero], by simp [h]⟩
  · have h := ha (2 * m)
    rw [← hm, ← hZ] at h
    exact ⟨2 * m, h ▸ him, h ▸ hdvd⟩
