import BSDTwistRootNumber

/-! A good prime of even twist valuation can be normalized to a unit twist. -/
namespace BSDGoodEven
open WeierstrassCurve NumberField IsDedekindDomain BSDTwistedSelmerLocalization BSDTwistParity
open scoped Padic
variable (A : Affine ℚ) [A.IsElliptic] {d : ℚ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) d) (hd : d ≠ 0)

include hd in
set_option maxHeartbeats 900000 in
theorem normIndex_zero_of_even (p : HeightOneSpectrum (𝓞 ℚ))
    (hq : (Rat.HeightOneSpectrum.primesEquiv p).val ≠ 2)
    (hGood : hasSmoothIntegralModel p (localCurve A (.inr p)))
    (hRam : padicValRat (Rat.HeightOneSpectrum.primesEquiv p).val d % 2 = 0) :
    localNormIndex (completionMap (.inr p)) A hr hs = 0 := by
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let n := padicValRat q.val d / 2
  let t := (q.val : ℚ)^(-n)
  have ht : t ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr q.property.ne_zero)
  let d' := t^2*d
  have hd' : d' ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) hd
  let j := algebraMap ℚ (AlgebraicClosure ℚ)
  let s := j t*r
  have hr' : s ≠ 0 := mul_ne_zero ((map_ne_zero j).mpr ht) hr
  have hs' : s^2 = j d' := by
    simp only [s, d', mul_pow, hs, map_mul, map_pow]
    rfl
  have htVal : padicValRat q.val t = -n := by
    dsimp only [t]
    rw [padicValRat.zpow, padicValRat.self q.property.one_lt, mul_one]
  have hVal : padicValRat q.val d' = 0 := by
    dsimp only [d']
    rw [padicValRat.mul (pow_ne_zero _ ht) hd, padicValRat.pow, htVal]
    change padicValRat q.val d % 2 = 0 at hRam
    dsimp only [n]
    omega
  refine (localNormIndex_eq_of_square_mul (completionMap (.inr p)) A hr hs ht hr' hs' rfl).trans ?_
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
  obtain ⟨V₀, hV₀, hV₀'⟩ := exists_padic_model p (localCurve A (.inr p)) hGood
  let := hV₀'
  let K := ℚ_[q.val]
  let b := BSDPadicHilbertNorm.rationalUnit (p := q.val) (Units.mk0 d' hd')
  let u := BSDPadicHilbertNorm.unitPart b
  have hb : (b : K) = (d' : K) := rfl
  have hv : (b : K).valuation = 0 := by rw [hb, Padic.valuation_ratCast]; exact hVal
  refine localNormIndex_eq_zero_of_padic_model (completionMap (.inr p)) A hr' hs' e V₀ hV₀ hq u u.isUnit ?_
  calc
    _ = (d' : K) := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).commutes d'
    _ = _ := by
      change (d' : K) = ((BSDPadicHilbertNorm.unitPart b : ℤ_[q.val]) : K)
      rw [BSDPadicHilbertNorm.coe_unitPart, hv, neg_zero, zpow_zero, mul_one, hb]

end BSDGoodEven
#print axioms BSDGoodEven.normIndex_zero_of_even

namespace BSDGoodEven
open WeierstrassCurve NumberField IsDedekindDomain BSDTwistedSelmerLocalization BSDTwistParity
open BSDTwistRootNumber

/-- Both valuation classes, including parameters with denominators. -/
theorem good_norm_sign (A : Affine ℚ) [A.IsElliptic] {d : ℚ} {r : AlgebraicClosure ℚ}
    (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) d) (hd : d ≠ 0)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hq : (Rat.HeightOneSpectrum.primesEquiv p).val ≠ 2)
    (hGood : hasSmoothIntegralModel p (localCurve A (.inr p))) :
    let q := Rat.HeightOneSpectrum.primesEquiv p
    letI : Fact q.val.Prime := ⟨q.property⟩
    (-1 : ℤ)^localNormIndex (completionMap (.inr p)) A hr hs =
      if padicValRat q.val d % 2 = 0 then 1
      else quadraticChar (ZMod q.val) (-1) *
        hilbertSymbolAt (.inr p) (negativeDiscriminant A) (Units.mk0 d hd) := by
  dsimp only
  split
  · next h => rw [normIndex_zero_of_even A hr hs hd p hq hGood h, pow_zero]
  · exact localNormSign_eq_ramified_good_prime_of_odd A hr hs hd p hq hGood (by omega)

end BSDGoodEven
#print axioms BSDGoodEven.good_norm_sign
