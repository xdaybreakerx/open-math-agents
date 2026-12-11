import Mathlib

/-! A primitive quadratic character for positive odd squarefree discriminants. -/
namespace BSDJacobiTwist
open scoped NumberTheorySymbols Classical

variable {d : ℕ} [NeZero d]

private theorem mod_eq {a b n : ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym a n = jacobiSym b n := by
  apply jacobiSym.mod_left'
  exact_mod_cast (show a % n = b % n from h)

private theorem nonunit (x : ZMod d) (h : ¬IsUnit x) : ¬x.val.Coprime d := by
  intro hc
  exact h (by simpa using (ZMod.isUnit_iff_coprime x.val d).mpr hc)

noncomputable def symbol (d : ℕ) [NeZero d] : MulChar (ZMod d) ℤ where
  toFun x := jacobiSym x.val d
  map_one' := by
    have h : (1 : ZMod d).val ≡ 1 [MOD d] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [mod_eq h, Nat.cast_one, jacobiSym.one_left]
  map_mul' x y := by
    have h : (x*y).val ≡ x.val*y.val [MOD d] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
      simp
    rw [mod_eq h, Nat.cast_mul, jacobiSym.mul_left]
  map_nonunit' x hx := by
    change jacobiSym (x.val : ℤ) d = 0
    apply jacobiSym.eq_zero_iff_not_coprime.mpr
    simpa only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] using nonunit x hx

theorem symbol_cast (n : ℕ) : symbol d n = jacobiSym n d := by
  apply mod_eq
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

theorem symbol_int (n : ℤ) : symbol d n = jacobiSym n d := by
  apply jacobiSym.mod_left'
  rw [ZMod.val_intCast, Int.emod_emod]

noncomputable def character (d : ℕ) [NeZero d] : MulChar (ZMod d) ℂ :=
  (symbol d).ringHomComp (Int.castRingHom ℂ)

theorem quadratic (d : ℕ) [NeZero d] : (character d).IsQuadratic :=
  MulChar.IsQuadratic.comp (χ := symbol d) (fun x => jacobiSym.trichotomy x.val d) _

theorem character_cast (n : ℕ) : character d n = (jacobiSym n d : ℂ) :=
  congrArg (fun a : ℤ => (a : ℂ)) (symbol_cast (d := d) n)

/-- For a nonunit frequency there is a unit stabilizing the frequency
and reversing the character. This is the key use of squarefreeness. -/
theorem reversing_unit (hs : Squarefree d) (ho : Odd d) (x : ZMod d) (hx : ¬ IsUnit x) :
    ∃ u : (ZMod d)ˣ, (u : ZMod d) * x = x ∧ character d u = -1 := by
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd (nonunit x hx)
  have hqx := dvd_trans hdiv (Nat.gcd_dvd_left x.val d)
  have hqd := dvd_trans hdiv (Nat.gcd_dvd_right x.val d)
  have hq2 : q ≠ 2 := fun he => ho.not_two_dvd_nat (he ▸ hqd)
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, hm⟩ := hqd
  have hmn : m ≠ 0 := right_ne_zero_of_mul (hm.symm.trans_ne (NeZero.ne d))
  have hc : q.Coprime m := Nat.coprime_of_squarefree_mul (hm ▸ hs)
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod q) (by rw [ZMod.ringChar_zmod_n]; exact hq2)
  obtain ⟨n, hnq, hnm⟩ := Nat.chineseRemainder hc (a : ZMod q).val 1
  have hχ : jacobiSym n d = -1 := by
    rw [hm, jacobiSym.mul_right' _ hq.ne_zero hmn, mod_eq hnq, mod_eq hnm, Nat.cast_one,
      jacobiSym.one_left, mul_one, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym,
      Int.cast_natCast, ZMod.natCast_zmod_val, ha]
  have hu : IsUnit (n : ZMod d) := by
    by_contra h
    have he := (symbol d).map_nonunit h
    rw [symbol_cast, hχ] at he
    norm_num at he
  refine ⟨hu.unit, ?_, ?_⟩
  · rw [IsUnit.unit_spec, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    obtain ⟨k, hk⟩ := hqx
    rw [hk, hm]
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hnm.mul_right k).mul_left' q
  · rw [IsUnit.unit_spec, character_cast, hχ, Int.cast_neg, Int.cast_one]

end BSDJacobiTwist
#print axioms BSDJacobiTwist.reversing_unit

namespace BSDJacobiTwist
variable {d : ℕ} [NeZero d]

theorem shift (hs : Squarefree d) (ho : Odd d) (x : ZMod d) :
    gaussSum (character d) (ZMod.stdAddChar.mulShift x) =
      character d x * gaussSum (character d) ZMod.stdAddChar := by
  by_cases hx : IsUnit x
  · simpa only [(quadratic d).inv, IsUnit.unit_spec] using
      gaussSum_mulShift_eq (character d) ZMod.stdAddChar hx.unit
  obtain ⟨u, hu, hχ⟩ := reversing_unit hs ho x hx
  have he := gaussSum_mulShift (character d) (ZMod.stdAddChar.mulShift x) u
  rw [AddChar.mulShift_mulShift, mul_comm x, hu, hχ] at he
  rw [(character d).map_nonunit hx, zero_mul]
  linear_combination -he / 2

theorem gauss_ne_zero (hs : Squarefree d) (ho : Odd d) :
    gaussSum (character d) ZMod.stdAddChar ≠ 0 := by
  intro he
  have hf : ZMod.dft (fun j => character d j) = 0 := by
    ext k
    rw [ZMod.dft_apply, Pi.zero_apply]
    have h := shift hs ho (-k)
    rw [he, mul_zero] at h
    simp only [gaussSum, AddChar.mulShift_apply, neg_mul] at h
    simpa only [smul_eq_mul, mul_comm] using h
  have hz := ZMod.dft.injective (hf.trans (map_zero ZMod.dft).symm)
  have h := congrFun hz 1
  simp at h

end BSDJacobiTwist
#print axioms BSDJacobiTwist.gauss_ne_zero

namespace BSDJacobiTwist
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem odd (h8 : d ≡ 1 [MOD 8]) : Odd d :=
  Nat.odd_iff.mpr (h8.of_dvd (by decide : 2 ∣ 8))

theorem symbol_two (h8 : d ≡ 1 [MOD 8]) : symbol d 2 = 1 := by
  have he : (d : ZMod 8) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h8
  simpa only [Nat.cast_ofNat, jacobiSym.at_two (odd h8), he, map_one] using
    (symbol_cast (d := d) 2)

theorem negative_level (h8 : d ≡ 1 [MOD 8]) (N : ℕ) (hn : 0 < N)
    (hc : d ≡ 1 [MOD 4*N]) :
    character d (-(N : ZMod d)) = 1 := by
  have h : d % (4*N) = 1 := (show d % (4*N) = 1 % (4*N) from hc).trans (Nat.mod_eq_of_lt (by omega))
  have he : symbol d (-(N : ZMod d)) = 1 := by
    have ha := symbol_int (d := d) (-(N : ℤ))
    rw [jacobiSym.mod_right _ (odd h8), Int.natAbs_neg, Int.natAbs_natCast, h,
      jacobiSym.one_right, Int.cast_neg, Int.cast_natCast] at ha
    exact ha
  change (symbol d (-(N : ZMod d)) : ℂ) = _
  rw [he, Int.cast_one]

theorem symbol_prime (h8 : d ≡ 1 [MOD 8]) {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) :
    symbol d q = quadraticChar (ZMod q) (d : ZMod q) := by
  have h4 : d % 4 = 1 := h8.of_dvd (by decide : 4 ∣ 8)
  rw [symbol_cast, ← jacobiSym.quadratic_reciprocity_one_mod_four h4
    ((Fact.out : q.Prime).odd_of_ne_two hq), ← jacobiSym.legendreSym.to_jacobiSym, legendreSym,
    Int.cast_natCast]

theorem prime_val {q : ℕ} [Fact q.Prime] (hs : Squarefree d) (hq : q ∣ d) :
    padicValNat q d = 1 := by
  have h := one_le_padicValNat_of_dvd (NeZero.ne d) hq
  by_contra he
  have h2 : q^2 ∣ d := (padicValNat_dvd_iff_le (NeZero.ne d)).mpr (by omega)
  exact (Fact.out : q.Prime).ne_one (Nat.isUnit_iff.mp (hs q (by simpa [sq] using h2)))

end BSDJacobiTwist
