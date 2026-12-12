import BSDGoodEven

/-! Uniform local comparison for all odd primes with smooth integral reduction. -/
namespace BSDGoodComparison

open WeierstrassCurve NumberField IsDedekindDomain BSDTwistedSelmerLocalization BSDTwistParity
open BSDTwistRootNumber BSDPadicHilbertNorm
open scoped Padic

private theorem unit_even {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ℤ_[p]ˣ) (b : ℚ_[p]ˣ)
    (hb : (b : ℚ_[p]).valuation % 2 = 0) :
    RepresentsNorm ((a : ℤ_[p]) : ℚ_[p]) (b : ℚ_[p]) := by
  have h := valuation_decompose b
  rw [hb, zpow_zero, one_mul] at h
  rw [h, norm_scale_right (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))]
  obtain ⟨x, y, hxy⟩ := exists_unit_norm_equation hp a (unitPart b)
  refine ⟨x, y, ?_⟩
  simpa only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow] using
    congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (sub_eq_iff_eq_add.mp hxy)

variable (A : Affine ℚ) [A.IsElliptic] {d : ℚ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) d) (hd : d ≠ 0)

theorem hilbert_one_of_even (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : (Rat.HeightOneSpectrum.primesEquiv p).val ≠ 2)
    (hGood : hasSmoothIntegralModel p (localCurve A (.inr p)))
    (hEven : padicValRat (Rat.HeightOneSpectrum.primesEquiv p).val d % 2 = 0) :
    hilbertSymbolAt (.inr p) (negativeDiscriminant A) (Units.mk0 d hd) = 1 := by
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let K := ℚ_[q.val]
  let I := ℤ_[q.val]
  let e₀ := Rat.HeightOneSpectrum.adicCompletion.padicEquiv p
  let e := e₀.toAlgEquiv.toRingEquiv
  obtain ⟨W₀, hW, hE⟩ := exists_padic_model p (localCurve A (.inr p)) hGood
  let := hE
  have hΔ := congrArg (fun W : Affine K => W.Δ) hW
  simp only [map_Δ] at hΔ
  change e (completionMap (.inr p) A.Δ) = algebraMap I K W₀.Δ at hΔ
  have hΔ' : (A.Δ : K) = algebraMap I K W₀.Δ := (e₀.commutes A.Δ).symm.trans hΔ
  have hunit : IsUnit (-W₀.Δ) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
    change PadicInt.toZMod (-W₀.Δ) ≠ 0
    rw [map_neg, neg_ne_zero, ← map_Δ]
    exact (W₀.map PadicInt.toZMod).isUnit_Δ.ne_zero
  let b := rationalUnit (p := q.val) (Units.mk0 d hd)
  have hb : (b : K).valuation % 2 = 0 := by
    change (d : K).valuation % 2 = 0
    rw [Padic.valuation_ratCast]
    exact hEven
  have hq : q.val ≠ 2 := hp
  change BSDRationalHilbertReciprocity.hilbertSymbols (some q) (negativeDiscriminant A) (Units.mk0 d hd) = _
  simp only [BSDRationalHilbertReciprocity.hilbertSymbols, BSDRationalHilbertReciprocity.rationalSymbols, if_neg hq]
  apply (oddRationalSymbol_one_iff hq _ _).mpr
  change RepresentsNorm ((-A.Δ : ℚ) : K) (b : K)
  rw [Rat.cast_neg, hΔ', ← map_neg]
  exact unit_even hq hunit.unit b hb

theorem local_comparison (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : (Rat.HeightOneSpectrum.primesEquiv p).val ≠ 2)
    (hGood : hasSmoothIntegralModel p (localCurve A (.inr p))) :
    let q := Rat.HeightOneSpectrum.primesEquiv p
    letI : Fact q.val.Prime := ⟨q.property⟩
    (-1 : ℤ)^localNormIndex (completionMap (.inr p)) A hr hs =
      (if padicValRat q.val d % 2 = 0 then 1 else quadraticChar (ZMod q.val) (-1)) *
      hilbertSymbolAt (.inr p) (negativeDiscriminant A) (Units.mk0 d hd) := by
  dsimp only
  rw [BSDGoodEven.good_norm_sign A hr hs hd p hp hGood]
  split
  · next h => rw [hilbert_one_of_even A hd p hp hGood h, one_mul]
  · rfl

end BSDGoodComparison
#print axioms BSDGoodComparison.hilbert_one_of_even
#print axioms BSDGoodComparison.local_comparison

namespace BSDGoodComparison
open WeierstrassCurve NumberField IsDedekindDomain BSDTwistedSelmerLocalization BSDTwistParity
open BSDTwistRootNumber BSDPadicHilbertNorm
open scoped Padic

private theorem minus_one_formula {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (d : ℚˣ) :
    oddRationalSymbol p (-1) d =
      if padicValRat p (d : ℚ) % 2 = 0 then 1 else quadraticChar (ZMod p) (-1) := by
  let a := rationalUnit (p := p) (-1)
  let b := rationalUnit (p := p) d
  have ha : ((-1 : ℚˣ) : ℚ) = ((-1 : ℤ) : ℚ) := by simp
  have hz : padicValInt p (-1) = 0 := by
    simp
    right
    exact_mod_cast (Fact.out : p.Prime).not_dvd_one
  have hv : (a : ℚ_[p]).valuation = 0 := by
    change ((((-1 : ℚˣ) : ℚ) : ℚ_[p])).valuation = 0
    rw [ha, Rat.cast_intCast, Padic.valuation_intCast, hz]
    rfl
  have hw : (b : ℚ_[p]).valuation = padicValRat p (d : ℚ) := Padic.valuation_ratCast _
  have hu : (unitPart a : ℤ_[p]) = -1 := by
    simpa only [Int.cast_neg, Int.cast_one] using unitPart_integer_of_valuation_zero (p := p) (-1) (-1) ha hz
  have h1 : oddRationalSymbol p (-1) d = 1 ↔
      (if padicValRat p (d : ℚ) % 2 = 0 then True else IsSquare (-1 : ZMod p)) := by
    rw [oddRationalSymbol_one_iff hp]
    change RepresentsNorm (a : ℚ_[p]) (b : ℚ_[p]) ↔ _
    rw [representsNorm_iff hp, hv, hw, hu, map_neg, map_one]
    simp
  split
  · next h => exact h1.mpr (by simp [h])
  · next h =>
    rw [if_neg h, ← quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)] at h1
    have hn : oddRationalSymbol p (-1) d = 1 ∨ oddRationalSymbol p (-1) d = -1 := by
      rcases Int.units_eq_one_or (oddSymbol a b) with he | he
      · exact Or.inl (congrArg Units.val he)
      · exact Or.inr (congrArg Units.val he)
    have hc := quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0))
    omega

end BSDGoodComparison

namespace BSDGoodComparison
open WeierstrassCurve NumberField IsDedekindDomain BSDTwistedSelmerLocalization BSDTwistParity
open BSDTwistRootNumber
open scoped Padic

variable (A : Affine ℚ) [A.IsElliptic] {d : ℚ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) d) (hd : d ≠ 0)

/-- At every remaining place require a split twist, including at infinity. -/
def SplitOutsideGood (A : Affine ℚ) (d : ℚ) : Prop :=
  ∀ v : BSDTwistParity.Place, (∃ t : Completion v, t^2 = completionMap v d) ∨
    ∃ p : HeightOneSpectrum (𝓞 ℚ), v = .inr p ∧
      (Rat.HeightOneSpectrum.primesEquiv p).val ≠ 2 ∧
      hasSmoothIntegralModel p (localCurve A (.inr p))

theorem norm_sign_as_symbol (h : SplitOutsideGood A d) (v : BSDTwistParity.Place) :
    (-1 : ℤ)^localNormIndex (completionMap v) A hr hs =
      hilbertSymbolAt v ((-1 : ℚˣ) * negativeDiscriminant A) (Units.mk0 d hd) := by
  rcases h v with hsq | ⟨p, rfl, hp, hg⟩
  · have hz := localNormIndex_eq_zero_of_conditions_eq A hr hs hd v
      (twistedCondition_eq_of_square A hr hs hd v hsq)
    rw [hz, pow_zero, hilbertSymbolAt_one_of_square v _ _ hsq]
  · let q := Rat.HeightOneSpectrum.primesEquiv p
    let : Fact q.val.Prime := ⟨q.property⟩
    have hq : q.val ≠ 2 := hp
    have he : hilbertSymbolAt (.inr p) (-1) (Units.mk0 d hd) =
        if padicValRat q.val d % 2 = 0 then 1 else quadraticChar (ZMod q.val) (-1) := by
      change BSDRationalHilbertReciprocity.hilbertSymbols (some q) (-1) (Units.mk0 d hd) = _
      simp only [BSDRationalHilbertReciprocity.hilbertSymbols, BSDRationalHilbertReciprocity.rationalSymbols, if_neg hq]
      exact minus_one_formula hq (Units.mk0 d hd)
    rw [map_mul, MonoidHom.mul_apply, he]
    exact local_comparison A hr hs hd p hp hg

local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective

noncomputable local instance {K : Type*} [Field K] (E : Affine K) :
    Module (ZMod 2) (BSDTwoKummer.H1 E) := BSDTwoKummer.cohomologyModule E

/-- Reciprocity cancels the entire norm correction on this family of twists. -/
theorem even_total_norm (h : SplitOutsideGood A d) (S : Finset BSDTwistParity.Place)
    (hAway : ∀ v ∉ S, twistedCondition A hr hs hd v =
      BSDLocalKummerCohomology.originalSubmodule (localCurve A v)) :
    (∑ v : S, localNormIndex (completionMap v.val) A hr hs) % 2 = 0 := by
  let a := (-1 : ℚˣ) * negativeDiscriminant A
  let b := Units.mk0 d hd
  let f v := hilbertSymbolAt v a b
  let δ (v : BSDTwistParity.Place) := localNormIndex (completionMap v) A hr hs
  have hprod : (∏ v ∈ S, f v) = 1 := by
    rw [← finprod_eq_prod_of_mulSupport_subset f (s := S) (fun v hv => by
      by_contra hv'
      have hz := localNormIndex_eq_zero_of_conditions_eq A hr hs hd v (hAway v hv')
      apply hv
      exact (norm_sign_as_symbol A hr hs hd h v).symm.trans (by rw [hz, pow_zero]))]
    exact hilbertSymbolAt_finprod a b
  have he : (-1 : ℤ) ^ (∑ v : S, δ v.val) = 1 := by
    rw [Finset.sum_coe_sort S δ, ← Finset.prod_pow_eq_pow_sum]
    exact (Finset.prod_congr rfl (fun v _ => norm_sign_as_symbol A hr hs hd h v)).trans hprod
  let n := ∑ v : S, δ v.val
  change n % 2 = 0
  rw [neg_one_pow_eq_pow_mod_two n] at he
  by_contra hn
  rw [show n % 2 = 1 by omega] at he
  norm_num at he

end BSDGoodComparison
#print axioms BSDGoodComparison.even_total_norm
