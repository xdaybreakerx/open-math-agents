import BSDSplitDescent

/-! The Hilbert norm tests at two and at infinity, with trivial radical. -/
namespace BSDExceptionalHilbert
open BSDHilbertForm BSDPadicHilbertNorm BSDDyadicHilbertNorm
open scoped Classical Padic

local notation "D" => ℚ_[2]

theorem symm_two (a b : Dˣ) : dyadicSymbol a b = dyadicSymbol b a := by
  have he : dyadicSymbol a b = 1 ↔ dyadicSymbol b a = 1 := by
    rw [dyadicSymbol_one_iff,dyadicSymbol_one_iff]
    obtain ⟨e,u,x,hx,ha⟩ := exists_small_square_class a
    obtain ⟨f,v,y,hy,hb⟩ := exists_small_square_class b
    rw [representsNorm_of_squareClasses hx hy ha hb,representsNorm_of_squareClasses hy hx hb ha]
    unfold signExponent
    rw [Nat.mul_comm u.val v.val,add_right_comm]
  rcases Int.units_eq_one_or (dyadicSymbol a b) with h|h
  · exact h.trans (he.mp h).symm
  rcases Int.units_eq_one_or (dyadicSymbol b a) with k|k
  · exact (show (-1 : ℤˣ) ≠ 1 by decide).elim (h.symm.trans (he.mpr k))
  exact h.trans k.symm

theorem rep_ne (f : Fin 2) (v : Fin 4) : (representative f v : D) ≠ 0 := by
  exact_mod_cast (show ∀ f v, representative f v ≠ 0 by decide) f v

theorem radical_two (a : Dˣ) (h : ∀ b, dyadicSymbol a b = 1) :
    ∃ t : Dˣ, t^2 = a := by
  obtain ⟨e,u,x,hx,ha⟩ := exists_small_square_class a
  have he (f : Fin 2) (v : Fin 4) : Even (signExponent e f u v) := by
    let b := Units.mk0 _ (rep_ne f v)
    have hb : b.val = (1 : D)^2 * representative f v := by simp [b]
    exact (representsNorm_of_squareClasses hx one_ne_zero ha hb).mp
      ((dyadicSymbol_one_iff _ _).mp (h b))
  have ht : ∀ (e : Fin 2) (u : Fin 4),
      (∀ f v, signExponent e f u v % 2 = 0) → representative e u = 1 := by decide
  rw [ht e u (fun f v => Nat.even_iff.mp (he f v)),Nat.cast_one,mul_one] at ha
  exact ⟨Units.mk0 x hx,Units.ext (by simpa using ha.symm)⟩

noncomputable def realSign : ℝˣ →* ℤˣ where
  toFun a := if (a : ℝ) < 0 then -1 else 1
  map_one' := by norm_num
  map_mul' a b := by
    rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;>
      rcases lt_or_gt_of_ne b.ne_zero with hb | hb <;>
      simp [Units.val_mul, mul_neg_iff, ha, ha.not_gt, hb, hb.not_gt]

noncomputable def realSymbol : ℝˣ →* ℝˣ →* ℤˣ where
  toFun a := if (a : ℝ) < 0 then realSign else 1
  map_one' := by norm_num
  map_mul' a b := by
    ext c
    have hi : realSign c * realSign c = 1 := by rw [← pow_two,Int.units_sq]
    rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;>
      rcases lt_or_gt_of_ne b.ne_zero with hb | hb <;>
      simp [Units.val_mul, mul_neg_iff, ha, ha.not_gt, hb, hb.not_gt, hi]

theorem real_apply (a b : ℝˣ) :
    realSymbol a b = if (a : ℝ) < 0 ∧ (b : ℝ) < 0 then -1 else 1 := by
  by_cases h : (a : ℝ) < 0 <;> simp [realSymbol, realSign, h]

theorem real_iff (a b : ℝˣ) :
    realSymbol a b = 1 ↔ BSDSplitConic.norm a.val b.val := by
  rw [real_apply]
  rcases lt_or_gt_of_ne a.ne_zero with ha|ha
  · rcases lt_or_gt_of_ne b.ne_zero with hb|hb
    · rw [if_pos ⟨ha,hb⟩]
      exact iff_of_false (by decide) (by
        rintro ⟨x,y,he⟩
        linarith [sq_nonneg x,mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg y)])
    rw [if_neg (fun h => hb.not_gt h.2),eq_self_iff_true,true_iff]
    have hh : 0 ≤ -a.val/b.val := div_nonneg (neg_nonneg.mpr ha.le) hb.le
    exact ⟨0,Real.sqrt (-a.val/b.val),by rw [Real.sq_sqrt hh,mul_div_cancel₀ _ b.ne_zero]; ring⟩
  rw [if_neg (fun h => ha.not_gt h.1),eq_self_iff_true,true_iff]
  exact ⟨Real.sqrt a.val,0,by simp [Real.sq_sqrt ha.le]⟩

theorem radical_real (a : ℝˣ) (h : ∀ b, realSymbol a b = 1) : ∃ t : ℝˣ, t^2 = a := by
  have ha : 0 < a.val := by
    rcases lt_or_gt_of_ne a.ne_zero with ha|ha
    · have he := h (-1)
      rw [real_apply,if_pos ⟨ha,by norm_num⟩] at he
      exact (show (-1 : ℤˣ) ≠ 1 by decide).elim he
    exact ha
  exact ⟨Units.mk0 (Real.sqrt a.val) (Real.sqrt_pos.mpr ha).ne',
    Units.ext (by simp [Real.sq_sqrt ha.le])⟩

end BSDExceptionalHilbert
#print axioms BSDExceptionalHilbert.radical_real
#print axioms BSDExceptionalHilbert.radical_two
