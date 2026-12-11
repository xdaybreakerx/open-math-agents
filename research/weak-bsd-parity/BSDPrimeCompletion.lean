import BSDTwistEuler
import BSDTwistLocalFactor

/-! Match the rational prime, the local valuation, and the residue field used by the Euler factor. -/
namespace BSDPrimeCompletion
open WeierstrassCurve IsDedekindDomain NumberField BSDTwistEuler
open scoped Classical Padic

noncomputable abbrev prime (v : PrimePlace) := (Rat.HeightOneSpectrum.primesEquiv v).val
theorem prime_prime (v : PrimePlace) : (prime v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).property

variable (v : PrimePlace)
local notation "R" => v.adicCompletionIntegers ℚ
local notation "K" => v.adicCompletion ℚ
local notation "κ" => IsLocalRing.ResidueField R

noncomputable def residueEquiv : κ ≃+* ZMod (prime v) := by
  let : Fact (prime v).Prime := ⟨prime_prime v⟩
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let f := (PadicInt.toZMod : ℤ_[prime v] →+* ZMod (prime v)).comp e.toRingHom
  have hf : Function.Surjective f := (ZMod.ringHom_surjective PadicInt.toZMod).comp e.surjective
  exact (Ideal.quotEquivOfEq (IsLocalRing.ker_eq_maximalIdeal f hf).symm).trans
    (RingHom.quotientKerEquivOfSurjective hf)

theorem size_eq : size v = prime v := by
  let : Fact (prime v).Prime := ⟨prime_prime v⟩
  exact (Nat.card_congr (residueEquiv v).toEquiv).trans (by rw [Nat.card_eq_fintype_card, ZMod.card])

private theorem padic_unit_zero {q : ℕ} [Fact q.Prime] (u : ℤ_[q]) (hu : IsUnit u) :
    (u : ℚ_[q]).valuation = 0 := by
  have hn : ‖(u : ℚ_[q])‖ = 1 := PadicInt.isUnit_iff.mp hu
  have hne : (u : ℚ_[q]) ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hne] at hn
  have he := (zpow_right_inj₀ (by linarith : 0 < (q : ℝ)) hq.ne').mp
    (hn.trans (zpow_zero (q : ℝ)).symm)
  exact neg_eq_zero.mp he

theorem no_unit_square_mul_of_one {n : ℕ} (hnv : padicValNat (prime v) n = 1) (u : Kˣ) :
    HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
      ((u : K)^2 * (n : K)) ≠ 1 := by
  let q := prime v
  let : Fact q.Prime := ⟨prime_prime v⟩
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv
  let eI := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  intro h
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.associated_of_valuation_eq (A := R) (1 : K)
    ((u : K)^2 * (n : K)) ((map_one _).trans h.symm)
  have he : algebraMap R K (b : R) = (u : K)^2 * (n : K) := by
    simpa only [Units.smul_def, Algebra.smul_def, mul_one] using hb
  have he' : ((eI (b : R) : ℤ_[q]) : ℚ_[q]) = e (u : K)^2 * (n : ℚ_[q]) := by
    rw [Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply]
    change e (algebraMap R K (b : R)) = _
    rw [he, map_mul, map_pow, map_natCast]
  have hz := padic_unit_zero (eI (b : R)) (b.isUnit.map eI.toRingHom)
  have hne : e (u : K) ≠ 0 := (map_ne_zero e).mpr u.ne_zero
  have hn : (n : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h; simp [h] at hnv)
  have hv : (n : ℚ_[q]).valuation = 1 := by rw [Padic.valuation_natCast, hnv]; rfl
  rw [he', Padic.valuation_mul (pow_ne_zero _ hne) hn, Padic.valuation_pow, hv] at hz
  omega

theorem no_unit_square_mul_prime (u : Kˣ) :
    HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
      ((u : K)^2 * (prime v : K)) ≠ 1 := by
  let : Fact (prime v).Prime := ⟨prime_prime v⟩
  exact no_unit_square_mul_of_one v padicValNat_self u

theorem square_residue {n : ℕ} (hs : ∃ x : K, x^2 = (n : K)) :
    IsSquare (n : ZMod (prime v)) := by
  let q := prime v
  let : Fact q.Prime := ⟨prime_prime v⟩
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv
  obtain ⟨x, hx⟩ := hs
  have he : e x ^ 2 = (n : ℚ_[q]) := by rw [← map_pow, hx, map_natCast]
  have hn : ‖e x‖ ≤ 1 := by
    have h : ‖e x‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, he, ← PadicInt.coe_natCast]
      exact (n : ℤ_[q]).property
    nlinarith
  let y : ℤ_[q] := ⟨e x, hn⟩
  have hy : y^2 = (n : ℤ_[q]) := by
    apply Subtype.ext
    exact (PadicInt.coe_pow y 2).trans (he.trans (PadicInt.coe_natCast n).symm)
  rw [isSquare_iff_exists_sq]
  exact ⟨PadicInt.toZMod y, by rw [← map_pow, hy, map_natCast]⟩

end BSDPrimeCompletion
#print axioms BSDPrimeCompletion.no_unit_square_mul_prime

namespace BSDPrimeCompletion
open BSDTwistEuler
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem distinct {q : ℕ} [Fact q.Prime] (hne : p ≠ q) : (p : ZMod q) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  intro hd
  exact hne (((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left
    (Fact.out : q.Prime).ne_one).symm

theorem reciprocity (h8 : p ≡ 1 [MOD 8]) {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) :
    quadraticChar (ZMod p) (q : ZMod p) = quadraticChar (ZMod q) (p : ZMod q) := by
  have h4 : p % 4 = 1 := h8.of_dvd (by decide : 4 ∣ 8)
  simpa only [legendreSym, Int.cast_natCast] using
    (legendreSym.quadratic_reciprocity_one_mod_four h4 hq).symm

theorem char_transport {F L : Type*} [Field F] [Field L] [Fintype F] [Fintype L]
    [DecidableEq F] [DecidableEq L] (e : F ≃+* L) (x : F) (hx : x ≠ 0) :
    quadraticChar F x = quadraticChar L (e x) := by
  have hy := (map_ne_zero e).mpr hx
  have he : IsSquare x ↔ IsSquare (e x) := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨e a, by rw [ha, map_mul]⟩
    · rintro ⟨a, ha⟩
      exact ⟨e.symm a, by rw [← map_mul, ← ha, e.symm_apply_apply]⟩
  rw [← quadraticChar_one_iff_isSquare hx, ← quadraticChar_one_iff_isSquare hy] at he
  have h1 := quadraticChar_dichotomy hx
  have h2 := quadraticChar_dichotomy hy
  omega
end BSDPrimeCompletion
