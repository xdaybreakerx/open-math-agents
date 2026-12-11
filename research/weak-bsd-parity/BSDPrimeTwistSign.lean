import BSDFrickeFourier
import BSDSplitTwists

/-! Split twists chosen to preserve the Fricke sign by quadratic reciprocity. -/
namespace BSDPrimeTwistSign
open WeierstrassCurve BSDFrickeMellin BSDSplitTwists BSDGoodComparison

variable {p : ℕ} [Fact p.Prime]

noncomputable def character (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem character_apply (x : ZMod p) :
    character p x = (quadraticChar (ZMod p) x : ℂ) := rfl

theorem quadratic (p : ℕ) [Fact p.Prime] : (character p).IsQuadratic :=
  (quadraticChar_isQuadratic _).comp _

theorem nontrivial (hp : p ≠ 2) : character p ≠ 1 := by
  apply (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) (by exact Int.cast_injective)).mpr
  exact quadraticChar_ne_one (by simpa [ZMod.ringChar_zmod_n] using hp)

theorem prime_value (h8 : p ≡ 1 [MOD 8]) (q : ℕ) [Fact q.Prime] (h : p ≡ 1 [MOD q]) :
    legendreSym p q = 1 := by
  have h4 : p % 4 = 1 := h8.of_dvd (by decide : 4 ∣ 8)
  have hp : p ≠ 2 := by omega
  by_cases hq : q = 2
  · subst q
    have he : (p : ZMod 8) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h8
    rw [Nat.cast_ofNat, legendreSym.at_two hp, he, map_one]
  · have he : (p : ZMod q) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    rw [← legendreSym.quadratic_reciprocity_one_mod_four h4 hq, legendreSym, Int.cast_natCast, he, map_one]

theorem level_value (h8 : p ≡ 1 [MOD 8]) (N : ℕ) (hn : N ≠ 0) (h : p ≡ 1 [MOD N]) :
    legendreSym p N = 1 := by
  induction N using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime q hq =>
    let : Fact q.Prime := ⟨hq⟩
    exact prime_value h8 q h
  | mul a b ha hb =>
    rw [Nat.cast_mul, legendreSym.mul, ha (left_ne_zero_of_mul hn) (h.of_dvd (dvd_mul_right a b)),
      hb (right_ne_zero_of_mul hn) (h.of_dvd (dvd_mul_left b a)), one_mul]

theorem negative_level (h8 : p ≡ 1 [MOD 8]) (N : ℕ) (hn : N ≠ 0) (h : p ≡ 1 [MOD N]) :
    character p (-(N : ZMod p)) = 1 := by
  have h4 : p % 4 = 1 := h8.of_dvd (by decide : 4 ∣ 8)
  have hp : p ≠ 2 := by omega
  have hminus : legendreSym p (-1) = 1 := by
    have he : (p : ZMod 4) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h8.of_dvd (by decide : 4 ∣ 8))
    rw [legendreSym.at_neg_one hp, he, map_one]
  have hv := level_value h8 N hn h
  simp only [legendreSym, Int.cast_natCast, Int.cast_neg, Int.cast_one] at hminus hv
  rw [character_apply, neg_eq_neg_one_mul, map_mul, hminus, hv, one_mul, Int.cast_one]

theorem progression {E : Affine ℚ} [E.IsElliptic] (M : FrickeModel E) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ 1 [MOD k] →
      p ≡ 1 [MOD 8] ∧ SplitOutsideGood E p ∧ character p (-(M.level : ZMod p)) = 1 := by
  obtain ⟨m, hm, h8, hs⟩ := exists_modulus E
  refine ⟨m*M.level, mul_ne_zero hm M.level_pos.ne', ?_⟩
  intro p _ h
  have h' := h.of_dvd (dvd_mul_right m M.level)
  exact ⟨h'.of_dvd h8, hs p h', negative_level (h'.of_dvd h8) _ M.level_pos.ne'
    (h.of_dvd (dvd_mul_left M.level m))⟩

end BSDPrimeTwistSign
#print axioms BSDPrimeTwistSign.progression
