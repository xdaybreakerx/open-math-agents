import BSDMomentSeries

/-! Uniform pointwise control of all rational elliptic Euler coefficients. -/
namespace BSDCoefficientBound
open WeierstrassCurve BSDPrimeCompletion BSDTwistEuler ArithmeticFunction
open NumberField IsDedekindDomain
open scoped Classical
variable (A : Affine ℚ)

noncomputable def factor (v : PrimePlace) := ofPowerSeries (size v) (series A v)

theorem multiplicative : A.LFunction.IsMultiplicative := by
  apply isMultiplicative_eulerProduct
  intro v
  apply isMultiplicative_ofPowerSeries_of_isPrimePow
  · change IsPrimePow (size v)
    rw [size_eq]
    exact (prime_prime v).isPrimePow
  · simp [localPowerSeries]

theorem away {k : ℕ} {v w : PrimePlace} (hne : w ≠ v) {n : ℕ} (hn : n ∣ prime v ^ k) :
    factor A w n = (1 : ArithmeticFunction ℤ) n := by
  by_cases h : n = 1
  · subst n
    simp [factor, ofPowerSeries_apply_one, series, localPowerSeries]
  unfold factor
  rw [size_eq, ofPowerSeries_apply (prime_prime w).one_lt, Function.extend_apply', Pi.zero_apply,
    one_apply_ne h]
  rintro ⟨i, rfl⟩
  have hi : i ≠ 0 := by intro he; simp [he] at h
  have hd : prime w ∣ prime v ^ k := (dvd_pow_self _ hi).trans hn
  have he := (prime_prime w).dvd_of_dvd_pow hd
  have hv := ((Nat.dvd_prime (prime_prime v)).mp he).resolve_left (prime_prime w).ne_one
  exact hne (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hv))

theorem away_prod (v : PrimePlace) (S : Finset PrimePlace) (hv : v ∉ S)
    (n k : ℕ) (hn : n ∣ prime v ^ k) :
    (∏ w ∈ S, factor A w) n = (1 : ArithmeticFunction ℤ) n := by
  induction S using Finset.induction_on generalizing n with
  | empty => simp
  | @insert w S hw ih =>
    rw [Finset.mem_insert, not_or] at hv
    rw [Finset.prod_insert hw, ← one_mul (1 : ArithmeticFunction ℤ), mul_apply, mul_apply]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have he := (Nat.mem_divisorsAntidiagonal.mp hj).1
    rw [away A (Ne.symm hv.1) ((show j.1 ∣ n from ⟨_,he.symm⟩).trans hn),
      ih hv.2 _ ((show j.2 ∣ n from Dvd.intro_left _ he).trans hn)]

theorem prime_power (v : PrimePlace) (k : ℕ) :
    A.LFunction (prime v ^ k) = (series A v).coeff k := by
  let : Northcott size := BSDResearch.local_card_northcott
  have hc (w : PrimePlace) : (series A w).constantCoeff = 1 := by simp [series, localPowerSeries]
  obtain ⟨S, he, hS⟩ := ((tendsTo_eulerProduct_ofPowerSeries size (series A) hc (prime v ^ k)).and
    (Filter.eventually_ge_atTop ({v} : Finset PrimePlace))).exists
  have hv : v ∈ S := hS (Finset.mem_singleton_self _)
  change (∏ w ∈ S, factor A w) (prime v ^ k) = A.LFunction (prime v ^ k) at he
  rw [← he, ← Finset.mul_prod_erase S (factor A) hv]
  have hloc : factor A v (prime v ^ k) = (series A v).coeff k := by
    unfold factor
    rw [size_eq, ofPowerSeries_apply_pow (prime_prime v).one_lt]
  rw [← hloc]
  conv_rhs => rw [← mul_one (factor A v)]
  rw [mul_apply, mul_apply]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [away_prod A v (S.erase v) (Finset.notMem_erase _ _) j.2 k
    (Dvd.intro_left _ (Nat.mem_divisorsAntidiagonal.mp hj).1)]

theorem bound_at (v : PrimePlace) (k : ℕ) :
    |(A.LFunction (prime v ^ k) : ℝ)| ≤ ((prime v ^ k : ℕ) : ℝ)^2 := by
  let : Fact (prime v).Prime := ⟨prime_prime v⟩
  let : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Finite.of_equiv _ (residueEquiv v).symm.toEquiv
  have hh := BSDResearch.local_coefficient_hasse (R := v.adicCompletionIntegers ℚ)
    (A.baseChange (v.adicCompletion ℚ)) k
  change |((series A v).coeff k : ℝ)| ≤ (k+1 : ℝ) * Real.sqrt (size v) ^ k at hh
  rw [size_eq] at hh
  rw [prime_power, Nat.cast_pow, sq]
  have hp : (2 : ℝ) ≤ prime v := by exact_mod_cast (prime_prime v).two_le
  have hk : (k+1 : ℝ) ≤ 2^k := by exact_mod_cast k.lt_two_pow_self.succ_le
  exact hh.trans (mul_le_mul (hk.trans (pow_le_pow_left₀ (by norm_num) hp k))
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩) k)
    (by positivity) (by positivity))

theorem bound (n : ℕ) : |(A.LFunction n : ℝ)| ≤ (n : ℝ)^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    let v : PrimePlace := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
    have he : prime v = p := congrArg Subtype.val
      (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
    rw [← he]
    exact bound_at A v k
  | coprime a b _ _ h ha hb =>
    rw [(multiplicative A).map_mul_of_coprime h, Int.cast_mul, abs_mul, Nat.cast_mul, mul_pow]
    exact mul_le_mul ha hb (abs_nonneg _) (sq_nonneg _)

theorem bound_complex (n : ℕ) : ‖(A.LFunction n : ℂ)‖ ≤ (n : ℝ)^2 := by
  simpa only [← Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_intCast] using
    (show ‖(A.LFunction n : ℝ)‖ ≤ (n : ℝ)^2 from bound A n)

end BSDCoefficientBound
#print axioms BSDCoefficientBound.bound_complex
#print axioms BSDCoefficientBound.prime_power
