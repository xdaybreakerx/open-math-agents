import Mathlib

/-! The norm equation defining the quadratic Hilbert symbol at odd primes. -/

namespace BSDPadicHilbertNorm

open Polynomial
open scoped Padic Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "I" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "res" => (PadicInt.toZMod : I →+* ZMod p)

private theorem residue_ne_zero_iff_isUnit (z : I) : res z ≠ 0 ↔ IsUnit z := by
  change z ∉ RingHom.ker res ↔ IsUnit z
  rw [PadicInt.ker_toZMod, IsLocalRing.notMem_maximalIdeal]

/-- A simple root of the reduced polynomial lifts with its residue fixed. -/
theorem existsUnique_root_of_simple_residue_root (F : I[X]) (x : ZMod p)
    (h₀ : (F.map res).eval x = 0) (h₁ : (F.map res).derivative.eval x ≠ 0) :
    ∃! w : I, res w = x ∧ F.eval w = 0 := by
  obtain ⟨z, hz⟩ := ZMod.ringHom_surjective res x
  have hzero : res (F.eval z) = 0 := by rwa [← eval_map_apply, hz]
  have hunit : IsUnit (F.derivative.eval z) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rwa [← eval_map_apply, ← derivative_map, hz]
  have hnorm : ‖F.derivative.eval z‖ = 1 := PadicInt.isUnit_iff.mp hunit
  have hsmall : ‖F.eval z‖ < 1 := PadicInt.not_isUnit_iff.mp fun hu =>
    (residue_ne_zero_iff_isUnit _).mpr hu hzero
  have hhensel : ‖F.aeval z‖ < ‖F.derivative.aeval z‖ ^ 2 := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, hnorm, one_pow] using hsmall
  obtain ⟨w, hw, hwz, _, huniq⟩ := hensels_lemma hhensel
  have hres (t : I) : res t = x ↔ ‖t - z‖ < 1 := by
    rw [← hz, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  have hbound : ‖F.derivative.aeval z‖ = 1 := by simpa using hnorm
  refine ⟨w, ⟨(hres w).mpr (hbound ▸ hwz), by simpa using hw⟩, ?_⟩
  rintro t ⟨ht, htF⟩
  exact huniq t (by simpa using htF) (hbound.symm ▸ (hres t).mp ht)

theorem exists_root_of_simple_residue_root (F : I[X]) (x : ZMod p)
    (h₀ : (F.map res).eval x = 0) (h₁ : (F.map res).derivative.eval x ≠ 0) :
    ∃ w : I, res w = x ∧ F.eval w = 0 :=
  (existsUnique_root_of_simple_residue_root F x h₀ h₁).exists

private theorem residue_two_ne_zero (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact hp (le_antisymm hle hge)

/-- Apply Hensel's lemma to the polynomial `X² - u`. -/
theorem exists_square_of_norm_sub_lt (u z : I) (h : ‖z^2 - u‖ < ‖2*z‖^2) : ∃ w : I, w^2 = u := by
  let f : I[X] := X^2 - C u
  have hder : f.derivative = C (2 : I) * X := by
    simp only [f, derivative_sub, derivative_C, sub_zero, derivative_X_pow]
    norm_num
  have h' : ‖f.aeval z‖ < ‖f.derivative.aeval z‖^2 := by
    rw [hder]
    simpa [f] using h
  obtain ⟨w, hw, _⟩ := hensels_lemma h'
  exact ⟨w, sub_eq_zero.mp (by simpa [f] using hw)⟩

/-- A simple square root of the residue of a p-adic integer lifts to a
square root in the p-adic integers. -/
theorem exists_square_of_residue_square (hp : p ≠ 2) (u : I)
    (h : ∃ x : ZMod p, x ≠ 0 ∧ x^2 = res u) : ∃ x : I, x^2 = u := by
  obtain ⟨x, hx, hroot⟩ := h
  obtain ⟨z, hz⟩ := ZMod.ringHom_surjective res x
  have h₀ : res (z^2 - u) = 0 := by
    simp [hz, hroot]
  have h₁ : res (2*z) ≠ 0 := by
    rw [map_mul, map_ofNat, hz]
    exact mul_ne_zero (residue_two_ne_zero hp) hx
  apply exists_square_of_norm_sub_lt u z
  rw [PadicInt.isUnit_iff.mp ((residue_ne_zero_iff_isUnit _).mp h₁), one_pow]
  exact PadicInt.not_isUnit_iff.mp (fun hunit => (residue_ne_zero_iff_isUnit _).mpr hunit h₀)

/-- For an integral unit at an odd prime, being a square over the p-adic
field is equivalent to being a square in the residue field. -/
theorem isSquare_unit_iff_residue (hp : p ≠ 2) (u : Iˣ) :
    IsSquare ((u : I) : K) ↔ IsSquare (res (u : I)) := by
  simp only [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨x, hx⟩
    have hnorm : ‖x‖ ≤ 1 := by
      have h : ‖x‖^2 = 1 := by
        rw [← norm_pow, ← hx]
        exact PadicInt.norm_units u
      nlinarith [norm_nonneg x]
    let z : I := ⟨x, hnorm⟩
    have he : z^2 = (u : I) := Subtype.ext hx.symm
    exact ⟨res z, by rw [← map_pow, he]⟩
  · rintro ⟨x, hx⟩
    have hx₀ : x ≠ 0 := fun h => (residue_ne_zero_iff_isUnit _).mpr u.isUnit
      (hx.trans (by simp [h]))
    obtain ⟨z, hz⟩ := exists_square_of_residue_square hp (u : I) ⟨x, hx₀, hx.symm⟩
    exact ⟨(z : K), (congrArg (fun w : I => (w : K)) hz).symm⟩

private theorem exists_residue_norm_equation (hp : p ≠ 2) (a b : ZMod p) (hb : b ≠ 0) :
    ∃ x y : ZMod p, x^2 = a + b*y^2 := by
  let f : (ZMod p)[X] := X^2 - C a
  let g : (ZMod p)[X] := C (-b) * X^2
  have hf : f.degree = 2 := degree_X_pow_sub_C (by decide) a
  have hg : g.degree = 2 := degree_C_mul_X_pow 2 (neg_ne_zero.mpr hb)
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  simp only [f, g, eval_sub, eval_pow, eval_X, eval_C, eval_mul, neg_mul] at h
  exact ⟨x, y, by linear_combination h⟩

/-- At odd primes every unit is represented by the norm equation for a
unit radicand, with both coordinates in the p-adic integers. -/
theorem exists_unit_norm_equation (hp : p ≠ 2) (a b : Iˣ) :
    ∃ x y : I, x^2 - (b : I) * y^2 = (a : I) := by
  have ha : res (a : I) ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr a.isUnit
  have hb : res (b : I) ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr b.isUnit
  obtain ⟨x, y, h⟩ := exists_residue_norm_equation hp (res a.val) (res b.val) hb
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy
      exact ha (by simpa [hx, hy] using h.symm)
    let c : I := -(a : I) * (↑(b⁻¹) : I)
    have hmul : (b : I) * c = -(a : I) := by simp [c, mul_left_comm]
    have hc : res c = y^2 := by
      apply mul_left_cancel₀ hb
      rw [← map_mul, hmul, map_neg]
      linear_combination (by simpa [hx] using h : 0 = res a.val + res b.val * y^2)
    obtain ⟨z, hz⟩ := exists_square_of_residue_square hp c ⟨y, hy, hc.symm⟩
    refine ⟨0, z, ?_⟩
    rw [zero_pow (by decide), hz, hmul, zero_sub, neg_neg]
  · obtain ⟨w, hw⟩ := ZMod.ringHom_surjective res y
    let c : I := (a : I) + (b : I) * w^2
    have hc : x^2 = res c := by simpa [c, hw] using h
    obtain ⟨z, hz⟩ := exists_square_of_residue_square hp c ⟨x, hx, hc⟩
    exact ⟨z, w, by rw [hz]; exact add_sub_cancel_right _ _⟩

/-- The equation for a norm from the quadratic algebra of radicand `b`. -/
def RepresentsNorm (a b : K) : Prop := ∃ x y : K, x^2 = a + b*y^2

/-- A solution over the p-adic field gives a projective integral solution
with at least one unit coordinate. -/
theorem exists_integral_projective_solution {a b : I}
    (h : RepresentsNorm (a : K) (b : K)) :
    ∃ x y z : I, x^2 = a*z^2 + b*y^2 ∧ (res x ≠ 0 ∨ res y ≠ 0 ∨ res z ≠ 0) := by
  obtain ⟨x, y, hxy⟩ := h
  have hT : ∃ t : K, 1 ≤ ‖t‖ ∧ ‖x‖ ≤ ‖t‖ ∧ ‖y‖ ≤ ‖t‖ ∧ (t = 1 ∨ t = x ∨ t = y) := by
    by_cases hxy : ‖x‖ ≤ ‖y‖
    · by_cases hy : ‖y‖ ≤ 1
      · exact ⟨1, by simp, by simpa using hxy.trans hy, by simpa using hy, Or.inl rfl⟩
      · exact ⟨y, (lt_of_not_ge hy).le, hxy, le_rfl, Or.inr (Or.inr rfl)⟩
    · have hxy' := (lt_of_not_ge hxy).le
      by_cases hx : ‖x‖ ≤ 1
      · exact ⟨1, by simp, by simpa using hx, by simpa using hxy'.trans hx, Or.inl rfl⟩
      · exact ⟨x, (lt_of_not_ge hx).le, le_rfl, hxy', Or.inr (Or.inl rfl)⟩
  obtain ⟨t, ht, hxt, hyt, hcases⟩ := hT
  have ht₀ : t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ht)
  let X : I := ⟨x/t, by rw [norm_div]; exact div_le_one_of_le₀ hxt (norm_nonneg t)⟩
  let Y : I := ⟨y/t, by rw [norm_div]; exact div_le_one_of_le₀ hyt (norm_nonneg t)⟩
  let Z : I := ⟨1/t, by rw [norm_div, norm_one]; exact div_le_one_of_le₀ ht (norm_nonneg t)⟩
  refine ⟨X, Y, Z, ?_, ?_⟩
  · apply Subtype.ext
    change (x/t)^2 = (a : K)*(1/t)^2 + (b : K)*(y/t)^2
    field_simp
    linear_combination hxy
  · rcases hcases with h | h | h
    · have hz : Z = 1 := Subtype.ext (by change 1/t = 1; simp [h])
      exact Or.inr (Or.inr (by simp [hz]))
    · have hx : X = 1 := Subtype.ext (by change x/t = 1; rw [← h, div_self ht₀])
      exact Or.inl (by simp [hx])
    · have hy : Y = 1 := Subtype.ext (by change y/t = 1; rw [← h, div_self ht₀])
      exact Or.inr (Or.inl (by simp [hy]))

private theorem residue_p : res (p : I) = 0 := by simp

private theorem p_dvd_of_residue_zero {x : I} (hx : res x = 0) : (p : I) ∣ x := by
  have h : x ∈ RingHom.ker res := hx
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  exact h

/-- A unit is a norm for a radicand of valuation one exactly when its
residue is a square. -/
theorem unit_norm_uniformizer_iff (hp : p ≠ 2) (a b : Iˣ) :
    RepresentsNorm ((a : I) : K) ((p : K) * ((b : I) : K)) ↔ IsSquare (res a.val) := by
  constructor
  · intro h
    have h' : RepresentsNorm ((a : I) : K) (((p : I) * (b : I) : I) : K) := h
    obtain ⟨x, y, z, hEq, hprim⟩ := exists_integral_projective_solution h'
    have hred : (res x)^2 = res a.val * (res z)^2 := by
      simpa only [map_pow, map_add, map_mul, residue_p, zero_mul, add_zero] using congrArg res hEq
    have hb : res b.val ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr b.isUnit
    have hz : res z ≠ 0 := by
      intro hz
      have hx : res x = 0 := by
        have hx₂ : (res x)^2 = 0 := by simp [hred, hz]
        exact (pow_eq_zero_iff (by decide)).mp hx₂
      obtain ⟨u, hu⟩ := p_dvd_of_residue_zero hx
      obtain ⟨v, hv⟩ := p_dvd_of_residue_zero hz
      have hp₀ : (p : I) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hyEq : (b : I) * y^2 = (p : I) * (u^2 - (a : I)*v^2) := by
        apply mul_left_cancel₀ hp₀
        rw [hu, hv] at hEq
        linear_combination -hEq
      have hres : res b.val * (res y)^2 = 0 := by
        simpa only [map_mul, map_pow, residue_p, zero_mul] using congrArg res hyEq
      have hy := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
        ((mul_eq_zero.mp hres).resolve_left hb)
      exact hprim.elim (fun hn => hn hx) (fun h => h.elim (fun hn => hn hy) (fun hn => hn hz))
    refine (isSquare_iff_exists_sq _).mpr ⟨res x / res z, ?_⟩
    rw [div_pow, hred, mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
  · intro h
    obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp ((isSquare_unit_iff_residue hp a).mpr h)
    exact ⟨x, 0, by simp [← hx]⟩

private theorem swap_arguments {a b : K} (ha : a ≠ 0) (h : RepresentsNorm a b) : RepresentsNorm b a := by
  obtain ⟨x, y, he⟩ := h
  by_cases hy : y = 0
  · have hsq : x^2 = a := by simpa [hy] using he
    have hx : x ≠ 0 := fun h => ha (hsq.symm.trans (by simp [h]))
    refine ⟨(b+1)/2, (b-1)/(2*x), ?_⟩
    rw [← hsq]
    field_simp
    ring
  · refine ⟨x/y, 1/y, ?_⟩
    field_simp
    linear_combination he

theorem uniformizer_norm_unit_iff (hp : p ≠ 2) (a b : Iˣ) :
    RepresentsNorm ((p : K) * ((a : I) : K)) ((b : I) : K) ↔ IsSquare (res b.val) := by
  have hp₀ : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ha : ((a : I) : K) ≠ 0 := by
    intro h
    exact a.ne_zero (Subtype.ext h)
  have hb : ((b : I) : K) ≠ 0 := by
    intro h
    exact b.ne_zero (Subtype.ext h)
  exact ⟨fun h => (unit_norm_uniformizer_iff hp b a).mp (swap_arguments (mul_ne_zero hp₀ ha) h),
    fun h => swap_arguments hb ((unit_norm_uniformizer_iff hp b a).mpr h)⟩

/-- If both valuations are one, the norm test is the square test for the
negative ratio of the two unit parts. -/
theorem uniformizer_norm_uniformizer_iff (hp : p ≠ 2) (a b : Iˣ) :
    RepresentsNorm ((p : K) * ((a : I) : K)) ((p : K) * ((b : I) : K)) ↔
      IsSquare (-res a.val / res b.val) := by
  have hb : res b.val ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr b.isUnit
  constructor
  · intro h
    have h' : RepresentsNorm (((p : I) * (a : I) : I) : K) (((p : I) * (b : I) : I) : K) := h
    obtain ⟨x, y, z, hEq, hprim⟩ := exists_integral_projective_solution h'
    have hx₂ : (res x)^2 = 0 := by
      simpa only [map_pow, map_add, map_mul, residue_p, zero_mul, add_zero] using congrArg res hEq
    have hx := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hx₂
    obtain ⟨u, hu⟩ := p_dvd_of_residue_zero hx
    have hp₀ : (p : I) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hEq' : (p : I)*u^2 = (a : I)*z^2 + (b : I)*y^2 := by
      apply mul_left_cancel₀ hp₀
      rw [hu] at hEq
      linear_combination hEq
    have hred : 0 = res a.val*(res z)^2 + res b.val*(res y)^2 := by
      simpa only [map_pow, map_add, map_mul, residue_p, zero_mul] using congrArg res hEq'
    have hz : res z ≠ 0 := by
      intro hz
      have hy₂ : res b.val * (res y)^2 = 0 := by simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0),
        mul_zero, zero_add] using hred.symm
      have hy := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
        ((mul_eq_zero.mp hy₂).resolve_left hb)
      exact hprim.elim (fun hn => hn hx) (fun h => h.elim (fun hn => hn hy) (fun hn => hn hz))
    refine (isSquare_iff_exists_sq _).mpr ⟨res y / res z, ?_⟩
    field_simp
    linear_combination hred
  · let c : Iˣ := -a * b⁻¹
    have hmul : (b : I) * (c : I) = -(a : I) := by simp [c, mul_left_comm]
    have hc : res (c : I) = -res a.val / res b.val := by
      apply mul_left_cancel₀ hb
      rw [← map_mul, hmul, map_neg, ← mul_div_assoc, mul_div_cancel_left₀ _ hb]
    intro h
    obtain ⟨y, hy⟩ := (isSquare_iff_exists_sq _).mp ((isSquare_unit_iff_residue hp c).mpr (hc.symm ▸ h))
    have hm : ((b : I) : K) * y^2 = -((a : I) : K) := by
      rw [← hy]
      exact congrArg (fun z : I => (z : K)) hmul
    refine ⟨0, y, ?_⟩
    rw [zero_pow (by decide), mul_assoc, hm]
    ring

private theorem uniformizer_ne_zero : (p : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private theorem norm_unit_part (a : Kˣ) : ‖(a : K) * (p : K)^(-(a : K).valuation)‖ = 1 := by
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [norm_mul, Padic.norm_eq_zpow_neg_valuation a.ne_zero, Padic.norm_p_zpow,
    neg_neg, ← zpow_add₀ hp₀, neg_add_cancel, zpow_zero]

/-- The unit part of a nonzero p-adic number, after removing its valuation. -/
noncomputable def unitPart (a : Kˣ) : Iˣ := PadicInt.mkUnits (norm_unit_part a)

theorem coe_unitPart (a : Kˣ) : ((unitPart a : I) : K) = (a : K) * (p : K)^(-(a : K).valuation) :=
  PadicInt.mkUnits_eq (norm_unit_part a)

theorem unitPart_mul (a b : Kˣ) : unitPart (a*b) = unitPart a * unitPart b := by
  apply Units.ext
  apply Subtype.ext
  change ((unitPart (a*b) : I) : K) = ((unitPart a : I) : K) * ((unitPart b : I) : K)
  rw [coe_unitPart, coe_unitPart, coe_unitPart, Units.val_mul,
    Padic.valuation_mul a.ne_zero b.ne_zero, neg_add,
    zpow_add₀ uniformizer_ne_zero]
  ring

/-- A unit part times the uniformizer to the residual valuation represents
the square class of a p-adic unit. -/
theorem valuation_decompose (a : Kˣ) :
    (a : K) = ((p : K)^((a : K).valuation/2))^2 *
      ((p : K)^((a : K).valuation % 2) * ((unitPart a : I) : K)) := by
  have hval : ((a : K).valuation / 2) * ((2 : ℕ) : ℤ) + (a : K).valuation % 2 = (a : K).valuation := by
    omega
  rw [coe_unitPart, ← zpow_natCast (n := 2), ← zpow_mul]
  have hpow : (p : K)^((a : K).valuation) =
      (p : K)^(((a : K).valuation / 2) * ((2 : ℕ) : ℤ)) * (p : K)^((a : K).valuation % 2) := by
    rw [← zpow_add₀ uniformizer_ne_zero, hval]
  calc
    (a : K) = ((p : K)^((a : K).valuation) * ((p : K)^(-(a : K).valuation))) * (a : K) := by
      rw [← zpow_add₀ uniformizer_ne_zero, add_neg_cancel, zpow_zero, one_mul]
    _ = _ := by rw [hpow]; ring

/-- A nonzero square factor in the value does not change the norm test. -/
theorem norm_scale_left {a b c : K} (hc : c ≠ 0) :
    RepresentsNorm (c^2*a) b ↔ RepresentsNorm a b := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨x/c, y/c, ?_⟩
    field_simp
    linear_combination h
  · rintro ⟨x, y, h⟩
    exact ⟨c*x, c*y, by linear_combination c^2 * h⟩

/-- A nonzero square factor in the radicand does not change the norm test. -/
theorem norm_scale_right {a b c : K} (hc : c ≠ 0) :
    RepresentsNorm a (c^2*b) ↔ RepresentsNorm a b := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x, c*y, by linear_combination h⟩
  · rintro ⟨x, y, h⟩
    refine ⟨x, y/c, ?_⟩
    field_simp
    linear_combination h

/-- The complete odd-prime norm criterion, stated using the parity of the
valuations and square tests in the residue field. -/
theorem representsNorm_iff (hp : p ≠ 2) (a b : Kˣ) :
    RepresentsNorm (a : K) (b : K) ↔
      if (a : K).valuation % 2 = 0 then
        if (b : K).valuation % 2 = 0 then True else IsSquare (res (unitPart a : I))
      else if (b : K).valuation % 2 = 0 then IsSquare (res (unitPart b : I))
      else IsSquare (-res (unitPart a : I) / res (unitPart b : I)) := by
  let va := (a : K).valuation
  let vb := (b : K).valuation
  let ua := unitPart a
  let ub := unitPart b
  have ht : RepresentsNorm (a : K) (b : K) ↔ RepresentsNorm
      ((p : K)^(va % 2) * ((ua : I) : K)) ((p : K)^(vb % 2) * ((ub : I) : K)) := by
    calc
      _ ↔ RepresentsNorm
          (((p : K)^(va/2))^2 * ((p : K)^(va % 2) * ((ua : I) : K)))
          (((p : K)^(vb/2))^2 * ((p : K)^(vb % 2) * ((ub : I) : K))) :=
        Iff.of_eq (congrArg₂ RepresentsNorm (valuation_decompose a) (valuation_decompose b))
      _ ↔ _ := (norm_scale_left (zpow_ne_zero _ uniformizer_ne_zero)).trans
        (norm_scale_right (zpow_ne_zero _ uniformizer_ne_zero))
  rw [ht]
  change _ ↔ if va % 2 = 0 then
    (if vb % 2 = 0 then True else IsSquare (res (ua : I))) else
    (if vb % 2 = 0 then IsSquare (res (ub : I)) else IsSquare (-res (ua : I) / res (ub : I)))
  rcases (show va % 2 = 0 ∨ va % 2 = 1 by omega) with ha | ha <;>
    rcases (show vb % 2 = 0 ∨ vb % 2 = 1 by omega) with hb | hb
  · simp only [ha, hb, zpow_zero, one_mul, if_true, iff_true]
    obtain ⟨x, y, h⟩ := exists_unit_norm_equation hp ua ub
    exact ⟨x, y, congrArg (fun t : I => (t : K)) (sub_eq_iff_eq_add.mp h)⟩
  · simpa only [ha, hb, zpow_zero, zpow_one, one_mul, if_true, one_ne_zero, if_false] using
      unit_norm_uniformizer_iff hp ua ub
  · simpa only [ha, hb, zpow_zero, zpow_one, one_mul, if_true, one_ne_zero, if_false] using
      uniformizer_norm_unit_iff hp ua ub
  · simpa only [ha, hb, zpow_one, one_ne_zero, if_false] using uniformizer_norm_uniformizer_iff hp ua ub

private noncomputable def residueCharacter : (ZMod p)ˣ →* ℤˣ :=
  Units.map (quadraticChar (ZMod p)).toMonoidHom

private theorem residueCharacter_one_iff (u : (ZMod p)ˣ) :
    residueCharacter u = 1 ↔ IsSquare (u : ZMod p) :=
  Units.ext_iff.trans (quadraticChar_one_iff_isSquare u.ne_zero)

private noncomputable abbrev residueUnit : Iˣ →* (ZMod p)ˣ :=
  Units.map (PadicInt.toZMod : I →+* ZMod p).toMonoidHom

private noncomputable def unitLegendre : Iˣ →* ℤˣ := residueCharacter.comp residueUnit

private noncomputable def oddValue (a b : Kˣ) : ℤˣ :=
  (residueCharacter (-1 : (ZMod p)ˣ))^((a : K).valuation * (b : K).valuation) *
  (unitLegendre (unitPart a))^((b : K).valuation) * (unitLegendre (unitPart b))^((a : K).valuation)

private theorem regroup_products {R : Type*} [CommMonoid R] (a b c d e f : R) :
    (a*b)*(c*d)*(e*f) = (a*c*e)*(b*d*f) := by ac_rfl

private theorem oddValue_mul_left (a a' b : Kˣ) : oddValue (a*a') b = oddValue a b * oddValue a' b := by
  simp only [oddValue, Units.val_mul, Padic.valuation_mul a.ne_zero a'.ne_zero, add_mul, zpow_add,
    unitPart_mul, map_mul, mul_zpow]
  exact regroup_products _ _ _ _ _ _

private theorem oddValue_mul_right (a b b' : Kˣ) : oddValue a (b*b') = oddValue a b * oddValue a b' := by
  simp only [oddValue, Units.val_mul, Padic.valuation_mul b.ne_zero b'.ne_zero, mul_add, zpow_add,
    unitPart_mul, map_mul, mul_zpow]
  exact regroup_products _ _ _ _ _ _

/-- The bilinear formula for the Hilbert symbol at an odd prime. -/
noncomputable def oddSymbol : Kˣ →* Kˣ →* ℤˣ :=
  MonoidHom.mk' (fun a => MonoidHom.mk' (oddValue a) (oddValue_mul_right a))
    (fun a a' => MonoidHom.ext (oddValue_mul_left a a'))

theorem oddSymbol_comm (a b : Kˣ) : oddSymbol a b = oddSymbol b a := by
  change oddValue a b = oddValue b a
  unfold oddValue
  rw [mul_comm (a : K).valuation (b : K).valuation, mul_right_comm]

private theorem intUnit_zpow_mod_two (u : ℤˣ) (n : ℤ) : u^n = u^(n % 2) := by
  have h2 : u^(2 : ℤ) = 1 := Int.units_sq u
  calc
    _ = u^(n % 2 + 2*(n/2)) := congrArg (fun m : ℤ => u^m) (by omega)
    _ = _ := by rw [zpow_add, zpow_mul, h2, one_zpow, mul_one]

/-- The odd-prime formula is the norm symbol on the actual p-adic field. -/
theorem oddSymbol_one_iff (hp : p ≠ 2) (a b : Kˣ) :
    oddSymbol a b = 1 ↔ RepresentsNorm (a : K) (b : K) := by
  let va := (a : K).valuation
  let vb := (b : K).valuation
  let na := residueUnit (unitPart a)
  let nb := residueUnit (unitPart b)
  let m := residueCharacter (-1 : (ZMod p)ˣ)
  have hm : m^(va*vb) = m^((va%2)*(vb%2)) := by
    rw [zpow_mul, zpow_mul, intUnit_zpow_mod_two m va, intUnit_zpow_mod_two (m^(va%2)) vb]
  change m^(va*vb) * (residueCharacter na)^vb * (residueCharacter nb)^va = 1 ↔ _
  rw [hm, intUnit_zpow_mod_two (residueCharacter na) vb, intUnit_zpow_mod_two (residueCharacter nb) va,
    representsNorm_iff hp]
  change _ ↔ if va % 2 = 0 then (if vb % 2 = 0 then True else IsSquare (na : ZMod p))
    else if vb % 2 = 0 then IsSquare (nb : ZMod p)
    else IsSquare (-(na : ZMod p) / (nb : ZMod p))
  rcases (show va % 2 = 0 ∨ va % 2 = 1 by omega) with ha | ha <;>
    rcases (show vb % 2 = 0 ∨ vb % 2 = 1 by omega) with hb | hb
  · simp [ha, hb]
  · simpa [ha, hb] using residueCharacter_one_iff na
  · simpa [ha, hb] using residueCharacter_one_iff nb
  · have hchar : residueCharacter (-1 * na / nb) = m * residueCharacter na * residueCharacter nb := by
      rw [_root_.map_div, map_mul, Int.units_div_eq_mul]
    have hval : ((-1 * na / nb : (ZMod p)ˣ) : ZMod p) = -(na : ZMod p) / (nb : ZMod p) := by
      rw [Units.val_div_eq_div_val, Units.val_mul]
      simp
    simp only [ha, hb, one_ne_zero, if_false, mul_one, zpow_one]
    rw [← hchar, ← hval]
    exact residueCharacter_one_iff (-1 * na / nb)

/-- Embed rational units into the p-adic field. -/
noncomputable def rationalUnit : ℚˣ →* Kˣ := Units.map (algebraMap ℚ K).toMonoidHom

/-- Pull a bilinear p-adic sign back to rational units and take its integer value. -/
noncomputable def rationalIntegerSymbol (H : Kˣ →* Kˣ →* ℤˣ) : ℚˣ →* ℚˣ →* ℤ :=
  let f : ℚˣ →* Kˣ := rationalUnit
  { toFun := fun a => (Units.coeHom ℤ).comp ((H (f a)).comp f)
    map_one' := by ext c; simp
    map_mul' := by
      intro a b
      ext c
      change (Units.coeHom ℤ) (H (f (a*b)) (f c)) =
        (Units.coeHom ℤ) (H (f a) (f c)) * (Units.coeHom ℤ) (H (f b) (f c))
      simp only [map_mul, MonoidHom.mul_apply] }

/-- The odd-prime Hilbert symbol restricted to rational units. -/
noncomputable def oddRationalSymbol (p : ℕ) [Fact p.Prime] : ℚˣ →* ℚˣ →* ℤ :=
  rationalIntegerSymbol (p := p) oddSymbol

theorem oddRationalSymbol_one_iff (hp : p ≠ 2) (a b : ℚˣ) :
    oddRationalSymbol p a b = 1 ↔ RepresentsNorm ((a : ℚ) : K) ((b : ℚ) : K) := by
  change ((oddSymbol (rationalUnit a) (rationalUnit b) : ℤˣ) : ℤ) = ↑(1 : ℤˣ) ↔
    RepresentsNorm ((rationalUnit a : Kˣ) : K) ((rationalUnit b : Kˣ) : K)
  exact Units.ext_iff.symm.trans (oddSymbol_one_iff hp (rationalUnit a) (rationalUnit b))

/-- The local symbol is symmetric in the two rational units. -/
theorem oddRationalSymbol_comm (a b : ℚˣ) : oddRationalSymbol p a b = oddRationalSymbol p b a := by
  change (oddValue (rationalUnit a) (rationalUnit b) : ℤ) = (oddValue (rationalUnit b) (rationalUnit a) : ℤ)
  apply congrArg (fun x : ℤˣ => (x : ℤ))
  unfold oddValue
  rw [mul_comm ((rationalUnit a : Kˣ) : K).valuation ((rationalUnit b : Kˣ) : K).valuation,
    mul_right_comm]

/-- Two inputs of valuation zero have trivial symbol at an odd prime. -/
theorem oddRationalSymbol_zero_zero (a b : ℚˣ)
    (ha : (((a : ℚ) : K)).valuation = 0) (hb : (((b : ℚ) : K)).valuation = 0) :
    oddRationalSymbol p a b = 1 := by
  change (oddValue (rationalUnit a) (rationalUnit b) : ℤ) = 1
  change ((rationalUnit a : Kˣ) : K).valuation = 0 at ha
  change ((rationalUnit b : Kˣ) : K).valuation = 0 at hb
  simp [oddValue, ha, hb]

private theorem valuation_uniformizer (a : ℚˣ) (ha : (a : ℚ) = p) :
    ((rationalUnit a : Kˣ) : K).valuation = 1 := by
  change (((a : ℚ) : K)).valuation = 1
  rw [ha, Rat.cast_natCast, Padic.valuation_p]

private theorem valuation_integer (a : ℚˣ) (n : ℤ) (ha : (a : ℚ) = n) :
    ((rationalUnit a : Kˣ) : K).valuation = padicValInt p n := by
  change (((a : ℚ) : K)).valuation = _
  rw [ha, Rat.cast_intCast, Padic.valuation_intCast]

/-- The uniformizer has unit part one. -/
theorem unitPart_uniformizer (a : ℚˣ) (ha : (a : ℚ) = p) :
    unitPart (rationalUnit (p := p) a) = 1 := by
  apply Units.ext
  apply Subtype.ext
  change (((unitPart (rationalUnit (p := p) a) : Iˣ) : I) : K) = 1
  rw [coe_unitPart, valuation_uniformizer a ha]
  change ((a : ℚ) : K) * (p : K)^(-(1 : ℤ)) = 1
  rw [ha, Rat.cast_natCast, zpow_neg, zpow_one]
  exact mul_inv_cancel₀ uniformizer_ne_zero

/-- An integer of valuation zero is its own unit part. -/
theorem unitPart_integer_of_valuation_zero (a : ℚˣ) (n : ℤ) (ha : (a : ℚ) = n)
    (hv : padicValInt p n = 0) : (unitPart (rationalUnit (p := p) a) : I) = n := by
  apply Subtype.ext
  change (((unitPart (rationalUnit (p := p) a) : Iˣ) : I) : K) = n
  have hv₀ : ((rationalUnit (p := p) a : Kˣ) : K).valuation = 0 := by
    rw [valuation_integer a n ha, hv]
    rfl
  rw [coe_unitPart, hv₀, neg_zero, zpow_zero, mul_one]
  change ((a : ℚ) : K) = n
  rw [ha, Rat.cast_intCast]

theorem oddRationalSymbol_uniformizer_integer (a b : ℚˣ) (n : ℤ) (ha : (a : ℚ) = p)
    (hb : (b : ℚ) = n) (hv : padicValInt p n = 0) : oddRationalSymbol p a b = legendreSym p n := by
  change (oddValue (rationalUnit a) (rationalUnit b) : ℤ) = _
  have hv₀ : ((rationalUnit (p := p) b : Kˣ) : K).valuation = 0 := by
    rw [valuation_integer b n hb, hv]
    rfl
  rw [oddValue, valuation_uniformizer a ha, hv₀]
  simp only [mul_zero, zpow_zero, zpow_one, one_mul]
  change quadraticChar (ZMod p) (res ((unitPart (rationalUnit (p := p) b)) : I)) = _
  rw [unitPart_integer_of_valuation_zero b n hb hv, map_intCast]
  simp [legendreSym]

theorem oddRationalSymbol_uniformizer_uniformizer (a b : ℚˣ) (ha : (a : ℚ) = p)
    (hb : (b : ℚ) = p) : oddRationalSymbol p a b = legendreSym p (-1) := by
  change (oddValue (rationalUnit a) (rationalUnit b) : ℤ) = _
  rw [oddValue, valuation_uniformizer a ha, valuation_uniformizer b hb,
    unitPart_uniformizer a ha, unitPart_uniformizer b hb]
  simp only [mul_one, zpow_one, map_one]
  change quadraticChar (ZMod p) ((-1 : (ZMod p)ˣ) : ZMod p) = legendreSym p (-1)
  simp [legendreSym]

end BSDPadicHilbertNorm

#print axioms BSDPadicHilbertNorm.isSquare_unit_iff_residue
#print axioms BSDPadicHilbertNorm.exists_unit_norm_equation
#print axioms BSDPadicHilbertNorm.unit_norm_uniformizer_iff
#print axioms BSDPadicHilbertNorm.uniformizer_norm_unit_iff
#print axioms BSDPadicHilbertNorm.uniformizer_norm_uniformizer_iff
#print axioms BSDPadicHilbertNorm.representsNorm_iff
#print axioms BSDPadicHilbertNorm.oddSymbol_one_iff
#print axioms BSDPadicHilbertNorm.oddRationalSymbol_one_iff
#print axioms BSDPadicHilbertNorm.oddRationalSymbol_uniformizer_integer
#print axioms BSDPadicHilbertNorm.oddRationalSymbol_uniformizer_uniformizer
