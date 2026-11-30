import BSDPadicHilbertNorm

/-! The square criterion and square classes needed for quadratic norms
over the dyadic field. -/

namespace BSDDyadicHilbertNorm

open BSDPadicHilbertNorm
open scoped Padic

local notation "I" => ℤ_[2]
local notation "K" => ℚ_[2]

/-- Reduction of the dyadic integers modulo eight. -/
noncomputable def modEight : I →+* ZMod 8 := PadicInt.toZModPow (p := 2) 3

private theorem norm_two : ‖(2 : I)‖ = (2 : ℝ)⁻¹ := by
  change ‖(2 : K)‖ = (2 : ℝ)⁻¹
  exact Padic.norm_p

/-- An odd square root modulo eight lifts to the dyadic integers. -/
theorem exists_square_of_modEight (u : I) (z : Iˣ)
    (h : modEight (z : I)^2 = modEight u) : ∃ w : I, w^2 = u := by
  have hmod : (z : I)^2 - u ∈ RingHom.ker modEight := by
    change modEight ((z : I)^2 - u) = 0
    rw [map_sub, map_pow, h, sub_self]
  have hker : RingHom.ker modEight = Ideal.span {(2 : I)^3} := PadicInt.ker_toZModPow 3
  have hbound : ‖(z : I)^2 - u‖ ≤ (2 : ℝ)^(-(3 : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ 3).mpr (hker ▸ hmod)
  apply exists_square_of_norm_sub_lt u (z : I)
  rw [norm_mul, norm_two, PadicInt.norm_units, mul_one]
  exact hbound.trans_lt (by norm_num)

private theorem modEight_unit_sq (w : (ZMod 8)ˣ) : (w : ZMod 8)^2 = 1 := by
  exact (show ∀ w : (ZMod 8)ˣ, (w : ZMod 8)^2 = 1 by decide) w

/-- A dyadic unit is a square in the field exactly when its residue modulo
eight is one. -/
theorem isSquare_unit_iff_modEight (u : Iˣ) :
    IsSquare ((u : I) : K) ↔ modEight (u : I) = 1 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp h
    have hnorm : ‖x‖ = 1 := by
      have h : ‖x‖^2 = 1 := by
        rw [← norm_pow, ← hx]
        exact PadicInt.norm_units u
      nlinarith [norm_nonneg x]
    let w : Iˣ := PadicInt.mkUnits hnorm
    have hw : (w : I)^2 = (u : I) := Subtype.ext hx.symm
    have he := congrArg modEight hw
    rw [map_pow] at he
    exact he.symm.trans (modEight_unit_sq (Units.map modEight.toMonoidHom w))
  · intro h
    obtain ⟨w, hw⟩ := exists_square_of_modEight (u : I) 1 (by simp [h])
    exact (isSquare_iff_exists_sq _).mpr ⟨(w : K), (congrArg (fun x : I => (x : K)) hw).symm⟩

/-- Each dyadic unit is a square times its odd representative modulo eight. -/
theorem exists_odd_square_class (u : Iˣ) :
    ∃ n : ℕ, n < 8 ∧ n % 2 = 1 ∧ modEight (n : I) = modEight (u : I) ∧
      ∃ x : K, x ≠ 0 ∧ ((u : I) : K) = (n : K) * x^2 := by
  let f : Iˣ →* (ZMod 8)ˣ := Units.map modEight.toMonoidHom
  let n := ((f u : (ZMod 8)ˣ) : ZMod 8).val
  have hn : n < 8 := ZMod.val_lt _
  have ho : n % 2 = 1 :=
    (show ∀ y : (ZMod 8)ˣ, (y : ZMod 8).val % 2 = 1 by decide) (f u)
  have hunit : IsUnit (n : I) := by
    apply PadicInt.isUnit_iff.mpr
    rw [PadicInt.norm_natCast_eq_one_iff, Nat.prime_two.coprime_iff_not_dvd]
    exact fun h => by omega
  let a := hunit.unit
  have ha : (a : I) = n := hunit.unit_spec
  have he : f a = f u := by
    apply Units.ext
    change modEight (a : I) = modEight (u : I)
    rw [ha, map_natCast]
    exact ZMod.natCast_zmod_val _
  let v := u * a⁻¹
  have hv : modEight (v : I) = 1 := by
    have h : f v = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
    exact congrArg (fun z : (ZMod 8)ˣ => (z : ZMod 8)) h
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp ((isSquare_unit_iff_modEight v).mpr hv)
  have hx₀ : x ≠ 0 := fun h => v.ne_zero (Subtype.ext (hx.trans (by simp [h])))
  refine ⟨n, hn, ho, ?_, x, hx₀, ?_⟩
  · rw [map_natCast]
    exact ZMod.natCast_zmod_val _
  have hu : a * v = u := by simp [v, mul_left_comm]
  have hh := congrArg (fun z : Iˣ => ((z : I) : K)) hu
  change ((a : I) : K) * ((v : I) : K) = ((u : I) : K) at hh
  rw [ha, PadicInt.coe_natCast, hx] at hh
  exact hh.symm

private theorem isUnit_of_modEight {a : I} (ha : IsUnit (modEight a)) : IsUnit a := by
  by_contra h
  have hmem : a ∈ IsLocalRing.maximalIdeal I := by
    by_contra he
    exact h (IsLocalRing.notMem_maximalIdeal.mp he)
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, rfl⟩ := hmem
  rw [map_mul, map_natCast] at ha
  exact (show ¬ IsUnit (2 : ZMod 8) by decide) (IsUnit.mul_iff.mp ha).1

private theorem lift_nonzero_modEight (x : ZMod 8) : ∃ z : I, modEight z = x ∧ z ≠ 0 := by
  obtain ⟨z, hz⟩ := ZMod.ringHom_surjective modEight x
  by_cases h : z = 0
  · refine ⟨8, ?_, by norm_num⟩
    have hx : x = 0 := by simpa [h] using hz.symm
    rw [hx, map_ofNat]
    decide
  · exact ⟨z, hz, h⟩

private theorem representsNorm_of_projective {a b x y z : I} (hz : z ≠ 0)
    (h : x^2 = a*z^2 + b*y^2) : RepresentsNorm (a : K) (b : K) := by
  have hz₀ : (z : K) ≠ 0 := fun hz₀ => hz (Subtype.ext hz₀)
  have h' : (x : K)^2 = (a : K)*(z : K)^2 + (b : K)*(y : K)^2 :=
    congrArg (fun t : I => (t : K)) h
  refine ⟨(x : K)/(z : K), (y : K)/(z : K), ?_⟩
  field_simp
  linear_combination h'

private theorem lift_square_with_unit_coefficient (a t z : I) (ha : IsUnit a)
    (hz : IsUnit (modEight z)) (he : modEight (a*z^2) = modEight t) :
    ∃ w : I, w ≠ 0 ∧ a*w^2 = t := by
  let u := ha.unit
  have hu : (u : I) = a := ha.unit_spec
  let c := (↑(u⁻¹) : I) * t
  have hmul : a*c = t := by rw [← hu]; simp [c, ← mul_assoc]
  have h : modEight z^2 = modEight c := by
    apply (ha.map modEight).mul_left_cancel
    rw [← map_pow, ← map_mul, ← map_mul, he, hmul]
  have hz' := isUnit_of_modEight hz
  have he' : modEight (hz'.unit : I)^2 = modEight c := by rw [hz'.unit_spec, h]
  obtain ⟨w, hw⟩ := exists_square_of_modEight c hz'.unit he'
  have hw₀ : w ≠ 0 := by
    intro hzero
    have hzero' : c = 0 := by simpa [hzero] using hw.symm
    rw [hzero', map_zero] at h
    have hone : modEight z^2 = 1 := by
      rw [← hz.unit_spec]
      exact modEight_unit_sq hz.unit
    exact (show (1 : ZMod 8) ≠ 0 by decide) (hone.symm.trans h)
  exact ⟨w, hw₀, by rw [hw, hmul]⟩

/-- A solution modulo eight lifts to an actual norm if some odd
coordinate has an odd coefficient in the homogeneous equation. -/
theorem representsNorm_of_modEight (a b : I)
    (h : ∃ x y z : ZMod 8, x^2 = modEight a*z^2 + modEight b*y^2 ∧
      (IsUnit x ∨ (IsUnit (modEight b) ∧ IsUnit y) ∨ (IsUnit (modEight a) ∧ IsUnit z))) :
    RepresentsNorm (a : K) (b : K) := by
  obtain ⟨x, y, z, he, hgood⟩ := h
  obtain ⟨X, hX⟩ := ZMod.ringHom_surjective modEight x
  obtain ⟨Y, hY⟩ := ZMod.ringHom_surjective modEight y
  obtain ⟨Z, hZ, hz₀⟩ := lift_nonzero_modEight z
  rcases hgood with hx | ⟨hb, hy⟩ | ⟨ha, hz⟩
  · have hu := isUnit_of_modEight (hX.symm ▸ hx)
    have hq : modEight (hu.unit : I)^2 = modEight (a*Z^2+b*Y^2) := by
      simpa only [hu.unit_spec, map_add, map_mul, map_pow, hX, hY, hZ] using he
    obtain ⟨w, hw⟩ := exists_square_of_modEight _ hu.unit hq
    exact representsNorm_of_projective hz₀ hw
  · have hq : modEight (b*Y^2) = modEight (X^2 - a*Z^2) := by
      simp only [map_mul, map_pow, map_sub, hX, hY, hZ]
      linear_combination -he
    obtain ⟨w, _, hw⟩ := lift_square_with_unit_coefficient b _ Y (isUnit_of_modEight hb) (hY.symm ▸ hy) hq
    exact representsNorm_of_projective (a := a) (b := b) (x := X) (y := w) hz₀ (by rw [hw]; ring)
  · have hq : modEight (a*Z^2) = modEight (X^2 - b*Y^2) := by
      simp only [map_mul, map_pow, map_sub, hX, hY, hZ]
      linear_combination -he
    obtain ⟨w, hw₀, hw⟩ := lift_square_with_unit_coefficient a _ Z (isUnit_of_modEight ha) (hZ.symm ▸ hz) hq
    exact representsNorm_of_projective (a := a) (b := b) (x := X) (y := Y) hw₀ (by rw [hw]; ring)

/-- An actual dyadic norm gives a projective congruence with at least one
odd coordinate modulo eight. -/
theorem modEight_primitive_of_representsNorm {a b : I} (h : RepresentsNorm (a : K) (b : K)) :
    ∃ x y z : ZMod 8, x^2 = modEight a*z^2 + modEight b*y^2 ∧
      (IsUnit x ∨ IsUnit y ∨ IsUnit z) := by
  obtain ⟨x, y, z, he, hprim⟩ := exists_integral_projective_solution h
  have hunit (c : I) (hc : (PadicInt.toZMod c : ZMod 2) ≠ 0) : IsUnit (modEight c) := by
    have hu : IsUnit c := IsLocalRing.notMem_maximalIdeal.mp (fun hmem => by
      have hker : c ∈ RingHom.ker (PadicInt.toZMod : I →+* ZMod 2) :=
        (PadicInt.ker_toZMod (p := 2)).symm ▸ hmem
      exact hc hker)
    exact hu.map modEight
  refine ⟨modEight x, modEight y, modEight z, ?_, ?_⟩
  · simpa only [map_pow, map_add, map_mul] using congrArg modEight he
  · exact hprim.elim (fun hx => Or.inl (hunit _ hx)) (fun hyz =>
      hyz.imp (hunit _) (hunit _) |> Or.inr)

/-- The eight standard representatives for dyadic square classes. -/
def representative (e : Fin 2) (u : Fin 4) : ℕ := 2^e.val * (2*u.val + 1)

/-- The exponent of the dyadic sign on the standard representatives. -/
def signExponent (e f : Fin 2) (u v : Fin 4) : ℕ :=
  u.val*v.val + e.val*(v.val*(v.val+1)/2) + f.val*(u.val*(u.val+1)/2)

section ResidueCalculation

local instance (x : ZMod 8) : Decidable (IsUnit x) :=
  decidable_of_iff (x.val.Coprime 8) (by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem representative_congruences : ∀ (e f : Fin 2) (u v : Fin 4),
    e = 0 ∨ f = 0 →
    let a := (representative e u : ZMod 8)
    let b := (representative f v : ZMod 8)
    ((∃ x y z : ZMod 8, x^2 = a*z^2+b*y^2 ∧ (IsUnit x ∨ IsUnit y ∨ IsUnit z)) →
      Even (signExponent e f u v)) ∧
    (Even (signExponent e f u v) → ∃ x y z : ZMod 8, x^2 = a*z^2+b*y^2 ∧
      (IsUnit x ∨ (IsUnit b ∧ IsUnit y) ∨ (IsUnit a ∧ IsUnit z))) := by
  decide

end ResidueCalculation

/-- The dyadic norm formula on the standard representatives when at least
one input has even valuation. -/
theorem representsNorm_representative_of_unit (e f : Fin 2) (u v : Fin 4) (h : e = 0 ∨ f = 0) :
    RepresentsNorm ((representative e u : ℕ) : K) ((representative f v : ℕ) : K) ↔
      Even (signExponent e f u v) := by
  let a : I := representative e u
  let b : I := representative f v
  obtain ⟨hNec, hSuf⟩ := representative_congruences e f u v h
  change RepresentsNorm (a : K) (b : K) ↔ _
  constructor
  · intro hn
    have he := modEight_primitive_of_representsNorm hn
    exact hNec (by simpa only [a, b, map_natCast] using he)
  · intro he
    apply representsNorm_of_modEight a b
    simpa only [a, b, map_natCast] using hSuf he

private theorem norm_mul_neg_radicand {a b : K} (hb : b ≠ 0) :
    RepresentsNorm a b ↔ RepresentsNorm (-b*a) b := by
  have step (t : K) (h : RepresentsNorm t b) : RepresentsNorm (-b*t) b := by
    obtain ⟨x, y, he⟩ := h
    exact ⟨b*y, x, by linear_combination -b*he⟩
  refine ⟨step a, fun h => (norm_scale_left hb).mp ?_⟩
  have he : -b*(-b*a) = b^2*a := by ring
  simpa only [he] using step (-b*a) h

private noncomputable def oddRepresentativeUnit (u : Fin 4) : Iˣ :=
  let hn : IsUnit ((2*u.val+1 : ℕ) : I) := by
    apply PadicInt.isUnit_iff.mpr
    rw [PadicInt.norm_natCast_eq_one_iff, Nat.prime_two.coprime_iff_not_dvd]
    omega
  hn.unit

@[simp] private theorem coe_oddRepresentativeUnit (u : Fin 4) :
    (oddRepresentativeUnit u : I) = (2*u.val+1 : ℕ) := by
  unfold oddRepresentativeUnit
  exact IsUnit.unit_spec _

private theorem signExponent_transform : ∀ u v k : Fin 4,
    ((2*k.val+1 : ℕ) : ZMod 8) = -((2*u.val+1 : ℕ) : ZMod 8)*((2*v.val+1 : ℕ) : ZMod 8) →
      (Even (signExponent 1 1 u v) ↔ Even (signExponent 0 1 k v)) := by decide

private theorem representsNorm_representative_both_even (u v : Fin 4) :
    RepresentsNorm ((representative 1 u : ℕ) : K) ((representative 1 v : ℕ) : K) ↔
      Even (signExponent 1 1 u v) := by
  let a : K := ((representative 1 u : ℕ) : K)
  let b : K := ((representative 1 v : ℕ) : K)
  let U : Iˣ := oddRepresentativeUnit u
  let V : Iˣ := oddRepresentativeUnit v
  let W := -U*V
  have hb : b ≠ 0 := by
    change ((representative 1 v : ℕ) : K) ≠ 0
    exact_mod_cast (show representative 1 v ≠ 0 by unfold representative; positivity)
  obtain ⟨n, hn, hodd, hres, y, hy, hW⟩ := exists_odd_square_class W
  have hn₄ : n / 2 < 4 := by omega
  let k : Fin 4 := ⟨n/2, hn₄⟩
  have hk : 2*k.val+1 = n := by change 2*(n/2)+1 = n; omega
  have hres' : ((2*k.val+1 : ℕ) : ZMod 8) =
      -((2*u.val+1 : ℕ) : ZMod 8)*((2*v.val+1 : ℕ) : ZMod 8) := by
    rw [hk, ← map_natCast modEight, hres]
    simp only [W, U, V, Units.val_mul, Units.val_neg, coe_oddRepresentativeUnit, map_mul, map_neg, map_natCast]
  have heq : (2 : K)^2 * ((W : I) : K) = -b*a := by
    have hRep (w : Fin 4) : ((representative 1 w : ℕ) : K) =
        (2 : K) * ((2*w.val+1 : ℕ) : K) := by
      change ((2^1 * (2*w.val+1) : ℕ) : K) = _
      rw [pow_one, Nat.cast_mul]
      rfl
    have hWcast : ((W : I) : K) = -((2*u.val+1 : ℕ) : K) * ((2*v.val+1 : ℕ) : K) := by
      simp only [W, U, V, Units.val_mul, Units.val_neg, coe_oddRepresentativeUnit, PadicInt.coe_mul,
        PadicInt.coe_neg, PadicInt.coe_natCast]
    change (2 : K)^2 * ((W : I) : K) =
      -((representative 1 v : ℕ) : K) * ((representative 1 u : ℕ) : K)
    rw [hWcast, hRep, hRep]
    ring
  have hW' : ((W : I) : K) = y^2 * ((representative 0 k : ℕ) : K) := by
    simpa [representative, hk, mul_comm] using hW
  change RepresentsNorm a b ↔ Even (signExponent 1 1 u v)
  rw [norm_mul_neg_radicand hb, ← heq, norm_scale_left (by norm_num : (2 : K) ≠ 0), hW',
    norm_scale_left hy]
  exact (representsNorm_representative_of_unit 0 1 k v (Or.inl rfl)).trans
    ((signExponent_transform u v k hres').symm)

/-- The dyadic norm formula on all pairs of standard representatives. -/
theorem representsNorm_representative (e f : Fin 2) (u v : Fin 4) :
    RepresentsNorm ((representative e u : ℕ) : K) ((representative f v : ℕ) : K) ↔
      Even (signExponent e f u v) := by
  by_cases h : e = 0 ∨ f = 0
  · exact representsNorm_representative_of_unit e f u v h
  have hFin : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide
  rw [hFin e (fun he => h (Or.inl he)), hFin f (fun hf => h (Or.inr hf))]
  exact representsNorm_representative_both_even u v

/-- The same test applies to any inputs represented by the given square classes. -/
theorem representsNorm_of_squareClasses {a b x y : K} {e f : Fin 2} {u v : Fin 4}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : a = x^2 * ((representative e u : ℕ) : K))
    (hb : b = y^2 * ((representative f v : ℕ) : K)) :
    RepresentsNorm a b ↔ Even (signExponent e f u v) := by
  rw [ha, hb, norm_scale_left hx, norm_scale_right hy]
  exact representsNorm_representative e f u v

private noncomputable def unitResidue (a : Kˣ) : (ZMod 8)ˣ :=
  Units.map modEight.toMonoidHom (unitPart a)

private def halfResidue (u : (ZMod 8)ˣ) : ℕ := (u : ZMod 8).val / 2

private def epsilon (u : (ZMod 8)ˣ) : ZMod 2 := (halfResidue u : ZMod 2)

private def omegaBit (u : (ZMod 8)ˣ) : ZMod 2 :=
  (halfResidue u * (halfResidue u + 1) / 2 : ℕ)

private theorem epsilon_mul : ∀ u v : (ZMod 8)ˣ, epsilon (u*v) = epsilon u + epsilon v := by decide

private theorem omegaBit_mul : ∀ u v : (ZMod 8)ˣ, omegaBit (u*v) = omegaBit u + omegaBit v := by decide

private noncomputable def valuationBit (a : Kˣ) : ZMod 2 := ((a : K).valuation : ZMod 2)

private theorem valuationBit_mul (a b : Kˣ) : valuationBit (a*b) = valuationBit a + valuationBit b := by
  simp only [valuationBit, Units.val_mul, Padic.valuation_mul a.ne_zero b.ne_zero, Int.cast_add]

private theorem unitResidue_mul (a b : Kˣ) : unitResidue (a*b) = unitResidue a * unitResidue b := by
  simp only [unitResidue, unitPart_mul, map_mul]

private def signOfBit (b : ZMod 2) : ℤˣ := (-1 : ℤˣ)^b.val

private theorem signOfBit_add : ∀ a b : ZMod 2, signOfBit (a+b) = signOfBit a * signOfBit b := by decide

private theorem signOfBit_eq_one : ∀ b : ZMod 2, signOfBit b = 1 ↔ b = 0 := by decide

private noncomputable def dyadicExponent (a b : Kˣ) : ZMod 2 :=
  epsilon (unitResidue a) * epsilon (unitResidue b) +
  valuationBit a * omegaBit (unitResidue b) + valuationBit b * omegaBit (unitResidue a)

private theorem dyadicExponent_mul_left (a b c : Kˣ) :
    dyadicExponent (a*b) c = dyadicExponent a c + dyadicExponent b c := by
  simp only [dyadicExponent, unitResidue_mul, valuationBit_mul, epsilon_mul, omegaBit_mul]
  ring

private theorem dyadicExponent_mul_right (a b c : Kˣ) :
    dyadicExponent a (b*c) = dyadicExponent a b + dyadicExponent a c := by
  simp only [dyadicExponent, unitResidue_mul, valuationBit_mul, epsilon_mul, omegaBit_mul]
  ring

/-- The Hilbert symbol over the dyadic field, as a bilinear map. -/
noncomputable def dyadicSymbol : Kˣ →* Kˣ →* ℤˣ :=
  MonoidHom.mk' (fun a => MonoidHom.mk' (fun b => signOfBit (dyadicExponent a b)) (fun b c => by
    rw [dyadicExponent_mul_right, signOfBit_add])) (fun a b => MonoidHom.ext (fun c => by
    change signOfBit (dyadicExponent (a*b) c) = signOfBit (dyadicExponent a c) * signOfBit (dyadicExponent b c)
    rw [dyadicExponent_mul_left, signOfBit_add]))

private theorem exists_representative_with_bits (a : Kˣ) :
    ∃ (e : Fin 2) (u : Fin 4) (x : K), x ≠ 0 ∧
      (a : K) = x^2 * ((representative e u : ℕ) : K) ∧
      (e.val : ZMod 2) = valuationBit a ∧ u.val = halfResidue (unitResidue a) := by
  let va := (a : K).valuation
  let m := (va % 2).toNat
  have hm : (m : ℤ) = va % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm₂ : m < 2 := by omega
  obtain ⟨n, hn, ho, hres, y, hy, hu⟩ := exists_odd_square_class (unitPart a)
  have hn₂ : n/2 < 4 := by omega
  have hn' : 2*(n/2)+1 = n := by omega
  have hp : (2 : K) ≠ 0 := by norm_num
  refine ⟨⟨m, hm₂⟩, ⟨n/2, hn₂⟩, (2 : K)^(va/2)*y, mul_ne_zero (zpow_ne_zero _ hp) hy, ?_, ?_, ?_⟩
  · have h : (a : K) = ((2 : K)^(va/2))^2 * ((2 : K)^(va % 2) * ((unitPart a : I) : K)) :=
      valuation_decompose a
    change (a : K) = ((2 : K)^(va/2)*y)^2 * ((2^m*(2*(n/2)+1) : ℕ) : K)
    rw [hn', Nat.cast_mul, Nat.cast_pow]
    change (a : K) = ((2 : K)^(va/2)*y)^2 * ((2 : K)^m * (n : K))
    rw [← hm, zpow_natCast, hu] at h
    rw [h]
    ring
  · change (m : ZMod 2) = (va : ZMod 2)
    rw [← Int.cast_natCast, hm]
    exact ZMod.intCast_mod va 2
  · change n/2 = (modEight (unitPart a : I)).val / 2
    rw [← hres, map_natCast, ZMod.val_natCast_of_lt hn]

/-- The standard representatives cover all nonzero dyadic numbers up to squares. -/
theorem exists_small_square_class (a : Kˣ) :
    ∃ (e : Fin 2) (u : Fin 4) (x : K), x ≠ 0 ∧
      (a : K) = x^2 * ((representative e u : ℕ) : K) := by
  obtain ⟨e, u, x, hx, ha, _, _⟩ := exists_representative_with_bits a
  exact ⟨e, u, x, hx, ha⟩

private theorem exponent_eq_of_bits {a b : Kˣ} {e f : Fin 2} {u v : Fin 4}
    (he : (e.val : ZMod 2) = valuationBit a) (hf : (f.val : ZMod 2) = valuationBit b)
    (hu : u.val = halfResidue (unitResidue a)) (hv : v.val = halfResidue (unitResidue b)) :
    dyadicExponent a b = (signExponent e f u v : ZMod 2) := by
  simp only [dyadicExponent, epsilon, omegaBit, signExponent, ← he, ← hf, ← hu, ← hv,
    Nat.cast_add, Nat.cast_mul]

/-- The bilinear dyadic symbol equals one exactly on quadratic norms. -/
theorem dyadicSymbol_one_iff (a b : Kˣ) : dyadicSymbol a b = 1 ↔ RepresentsNorm (a : K) (b : K) := by
  obtain ⟨e, u, x, hx, ha, he, hu⟩ := exists_representative_with_bits a
  obtain ⟨f, v, y, hy, hb, hf, hv⟩ := exists_representative_with_bits b
  change signOfBit (dyadicExponent a b) = 1 ↔ _
  rw [signOfBit_eq_one, exponent_eq_of_bits he hf hu hv, ZMod.natCast_eq_zero_iff_even,
    representsNorm_of_squareClasses hx hy ha hb]

/-- The dyadic Hilbert symbol on rational units. -/
noncomputable def dyadicRationalSymbol : ℚˣ →* ℚˣ →* ℤ := rationalIntegerSymbol dyadicSymbol

theorem dyadicRationalSymbol_one_iff (a b : ℚˣ) :
    dyadicRationalSymbol a b = 1 ↔ RepresentsNorm ((a : ℚ) : K) ((b : ℚ) : K) :=
  Units.ext_iff.symm.trans (dyadicSymbol_one_iff (rationalUnit a) (rationalUnit b))

theorem dyadicRationalSymbol_comm (a b : ℚˣ) : dyadicRationalSymbol a b = dyadicRationalSymbol b a := by
  let A := rationalUnit (p := 2) a
  let B := rationalUnit (p := 2) b
  change (signOfBit (dyadicExponent A B) : ℤ) = (signOfBit (dyadicExponent B A) : ℤ)
  apply congrArg (fun t => (signOfBit t : ℤ))
  simp only [dyadicExponent]
  ring

private theorem uniformizer_bits (a : ℚˣ) (ha : (a : ℚ) = 2) :
    valuationBit (rationalUnit a) = 1 ∧ unitResidue (rationalUnit a) = 1 := by
  constructor
  · change (((((a : ℚ) : K)).valuation : ℤ) : ZMod 2) = 1
    rw [ha]
    change (((2 : K).valuation : ℤ) : ZMod 2) = 1
    rw [show (2 : K).valuation = 1 from Padic.valuation_p]
    rfl
  · simp only [unitResidue, unitPart_uniformizer (p := 2) a ha, map_one]

private theorem integer_bits (a : ℚˣ) (n : ℤ) (ha : (a : ℚ) = n) (hv : padicValInt 2 n = 0) :
    valuationBit (rationalUnit a) = 0 ∧ (unitResidue (rationalUnit a) : ZMod 8) = n := by
  constructor
  · change (((((a : ℚ) : K)).valuation : ℤ) : ZMod 2) = 0
    rw [ha, Rat.cast_intCast, Padic.valuation_intCast, hv]
    rfl
  · change modEight ((unitPart (rationalUnit (p := 2) a) : Iˣ) : I) = (n : ZMod 8)
    rw [unitPart_integer_of_valuation_zero (p := 2) a n ha hv, map_intCast]

private theorem omegaBit_sign : ∀ u : (ZMod 8)ˣ,
    (signOfBit (omegaBit u) : ℤ) = ZMod.χ₈ (u : ZMod 8) := by decide

private theorem signOfBit_natCast (n : ℕ) : (signOfBit (n : ZMod 2) : ℤ) = (-1 : ℤ)^n := by
  rw [neg_one_pow_eq_pow_mod_two n]
  simp [signOfBit, ZMod.val_natCast, Units.val_pow_eq_pow_val]

theorem dyadicRationalSymbol_uniformizer_uniformizer (a b : ℚˣ) (ha : (a : ℚ) = 2) (hb : (b : ℚ) = 2) :
    dyadicRationalSymbol a b = 1 := by
  obtain ⟨ha₁, ha₂⟩ := uniformizer_bits a ha
  obtain ⟨hb₁, hb₂⟩ := uniformizer_bits b hb
  change (signOfBit (dyadicExponent (rationalUnit a) (rationalUnit b)) : ℤ) = 1
  rw [dyadicExponent, ha₁, ha₂, hb₁, hb₂]
  decide

theorem dyadicRationalSymbol_uniformizer_integer (a b : ℚˣ) (n : ℤ) (ha : (a : ℚ) = 2) (hb : (b : ℚ) = n)
    (hv : padicValInt 2 n = 0) : dyadicRationalSymbol a b = ZMod.χ₈ (n : ZMod 8) := by
  obtain ⟨ha₁, ha₂⟩ := uniformizer_bits a ha
  obtain ⟨hb₁, hb₂⟩ := integer_bits b n hb hv
  change (signOfBit (dyadicExponent (rationalUnit a) (rationalUnit b)) : ℤ) = _
  have hε : epsilon (1 : (ZMod 8)ˣ) = 0 := by decide
  simp only [dyadicExponent, ha₁, ha₂, hb₁, hε, zero_mul, one_mul, zero_add, add_zero,
    omegaBit_sign, hb₂]

theorem dyadicRationalSymbol_integer_integer (a b : ℚˣ) (m n : ℤ) (ha : (a : ℚ) = m) (hb : (b : ℚ) = n)
    (hm : padicValInt 2 m = 0) (hn : padicValInt 2 n = 0) :
    dyadicRationalSymbol a b = (-1 : ℤ)^(((m : ZMod 8).val/2) * ((n : ZMod 8).val/2)) := by
  obtain ⟨ha₁, ha₂⟩ := integer_bits a m ha hm
  obtain ⟨hb₁, hb₂⟩ := integer_bits b n hb hn
  change (signOfBit (dyadicExponent (rationalUnit a) (rationalUnit b)) : ℤ) = _
  simp only [dyadicExponent, ha₁, hb₁, zero_mul, add_zero, epsilon, halfResidue, ha₂, hb₂, ← Nat.cast_mul,
    signOfBit_natCast]

end BSDDyadicHilbertNorm

#print axioms BSDDyadicHilbertNorm.exists_square_of_modEight
#print axioms BSDDyadicHilbertNorm.isSquare_unit_iff_modEight
#print axioms BSDDyadicHilbertNorm.exists_small_square_class
#print axioms BSDDyadicHilbertNorm.representsNorm_of_modEight
#print axioms BSDDyadicHilbertNorm.modEight_primitive_of_representsNorm
#print axioms BSDDyadicHilbertNorm.representsNorm_representative_of_unit
#print axioms BSDDyadicHilbertNorm.representsNorm_representative
#print axioms BSDDyadicHilbertNorm.representsNorm_of_squareClasses
#print axioms BSDDyadicHilbertNorm.dyadicSymbol_one_iff
#print axioms BSDDyadicHilbertNorm.dyadicRationalSymbol_one_iff
#print axioms BSDDyadicHilbertNorm.dyadicRationalSymbol_integer_integer
