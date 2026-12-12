import BSDPrimeTwistSign

/-! Rescaling each local polynomial gives the quadratic twist of the Euler product. -/
namespace BSDTwistEuler
open WeierstrassCurve NumberField IsDedekindDomain ArithmeticFunction
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

abbrev PrimePlace := HeightOneSpectrum (𝓞 ℚ)
noncomputable def size (v : PrimePlace) := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
noncomputable def series (A : Affine ℚ) (v : PrimePlace) :=
  (A.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
noncomputable def poly (A : Affine ℚ) (v : PrimePlace) : PowerSeries ℤ :=
  ((A.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) : PowerSeries ℤ)

theorem series_mul (A : Affine ℚ) (v : PrimePlace) : series A v * poly A v = 1 := by
  have h0 : (poly A v).constantCoeff = 1 := by
    unfold poly localPolynomial
    split_ifs <;> simp
  exact PowerSeries.invOfUnit_mul (poly A v) 1 h0

theorem rescale_series (A T : Affine ℚ) (v : PrimePlace) (a : ℤ)
    (h : poly T v = PowerSeries.rescale a (poly A v)) :
    series T v = PowerSeries.rescale a (series A v) := by
  have h1 : PowerSeries.rescale a (series A v) * poly T v = 1 := by
    rw [h, ← map_mul, series_mul, map_one]
  calc
    _ = series T v * (PowerSeries.rescale a (series A v) * poly T v) := by rw [h1, mul_one]
    _ = _ := by rw [mul_left_comm, series_mul, mul_one]

def Rescales (A T : Affine ℚ) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ v, poly T v = PowerSeries.rescale (quadraticChar (ZMod p) (size v)) (poly A v)

def RescalesBy {d : ℕ} (A T : Affine ℚ) (χ : MulChar (ZMod d) ℤ) : Prop :=
  ∀ v, poly T v = PowerSeries.rescale (χ (size v)) (poly A v)

variable {d : ℕ} {χ : MulChar (ZMod d) ℤ}

private theorem factor (A T : Affine ℚ) (h : RescalesBy A T χ) (v : PrimePlace) (n : ℕ) :
    ofPowerSeries (size v) (series T v) n =
      χ n * ofPowerSeries (size v) (series A v) n := by
  let : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := ℚ)).toEquiv
  have hq : 1 < size v := Finite.one_lt_card
  by_cases hn : n ∈ Set.range (fun k : ℕ => size v ^ k)
  · obtain ⟨k, rfl⟩ := hn
    rw [ofPowerSeries_apply_pow hq, ofPowerSeries_apply_pow hq,
      rescale_series A T v _ (h v), PowerSeries.coeff_rescale, Nat.cast_pow, map_pow]
  · rw [ofPowerSeries_apply hq, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn,
      Function.extend_apply' _ _ _ hn, Pi.zero_apply, mul_zero]

private theorem finiteProduct (A T : Affine ℚ) (h : RescalesBy A T χ) (S : Finset PrimePlace) (n : ℕ) :
    (∏ v ∈ S, ofPowerSeries (size v) (series T v)) n =
      χ n * (∏ v ∈ S, ofPowerSeries (size v) (series A v)) n := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    by_cases hn : n = 1
    · simp [hn]
    · simp [one_apply_ne hn]
  | insert v S hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    rw [factor A T h, ih, ← hmul, Nat.cast_mul, map_mul]
    ring

theorem integer_coefficients (A T : Affine ℚ) (h : RescalesBy A T χ) (n : ℕ) :
    T.LFunction n = χ n * A.LFunction n := by
  let : Northcott size := BSDResearch.local_card_northcott
  have hs (W : Affine ℚ) (v : PrimePlace) : (series W v).constantCoeff = 1 := by
    simp [series, localPowerSeries]
  obtain ⟨S, hA, hT⟩ := ((tendsTo_eulerProduct_ofPowerSeries size (series A) (hs A) n).and
    (tendsTo_eulerProduct_ofPowerSeries size (series T) (hs T) n)).exists
  have he := finiteProduct A T h S n
  rw [hT, hA] at he
  change T.LFunction n = χ n * A.LFunction n at he
  exact he

theorem coefficients (A T : Affine ℚ) (h : Rescales A T p) (n : ℕ) :
    (T.LFunction n : ℂ) = BSDPrimeTwistSign.character p n * (A.LFunction n : ℂ) := by
  have he := integer_coefficients (χ := quadraticChar (ZMod p)) A T h n
  rw [BSDPrimeTwistSign.character_apply, he, Int.cast_mul]

end BSDTwistEuler
#print axioms BSDTwistEuler.coefficients
