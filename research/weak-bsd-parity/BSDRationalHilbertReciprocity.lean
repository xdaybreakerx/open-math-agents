import BSDDyadicHilbertNorm

/-! The product formula for bilinear local symbols over the rationals, via
the Legendre-symbol table on the generators of the rational multiplicative group. -/

namespace BSDRationalHilbertReciprocity

open scoped BigOperators Classical

private def natUnit (n : ℕ) (h : n ≠ 0) : ℚˣ :=
  Units.mk0 (n : ℚ) (by exact_mod_cast h)

/-- The generators are minus one and the positive rational primes. -/
def generator : Option Nat.Primes → ℚˣ
  | none => -1
  | some p => natUnit p.val p.property.ne_zero

/-- The integer represented by a rational multiplicative generator. -/
def generatorInteger : Option Nat.Primes → ℤ
  | none => -1
  | some p => p.val

theorem coe_generator (i : Option Nat.Primes) : (generator i : ℚ) = (generatorInteger i : ℚ) := by
  cases i <;> simp [generator, generatorInteger, natUnit]

private theorem natUnit_mem_closure (n : ℕ) (hn : n ≠ 0) :
    natUnit n hn ∈ Subgroup.closure (Set.range generator) := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one =>
    have e : natUnit 1 hn = 1 := Units.ext (by simp [natUnit])
    rw [e]
    exact Subgroup.one_mem _
  | prime p hp => exact Subgroup.subset_closure ⟨some ⟨p, hp⟩, rfl⟩
  | mul a b ha hb =>
    have ha₀ : a ≠ 0 := (mul_ne_zero_iff.mp hn).1
    have hb₀ : b ≠ 0 := (mul_ne_zero_iff.mp hn).2
    have e : natUnit (a*b) hn = natUnit a ha₀ * natUnit b hb₀ :=
      Units.ext (by simp [natUnit])
    rw [e]
    exact Subgroup.mul_mem _ (ha ha₀) (hb hb₀)

private theorem intUnit_mem_closure (n : ℤ) (hn : n ≠ 0) :
    Units.mk0 (n : ℚ) (by exact_mod_cast hn) ∈ Subgroup.closure (Set.range generator) := by
  cases n with
  | ofNat n =>
    exact natUnit_mem_closure n (fun h => hn (congrArg Int.ofNat h))
  | negSucc n =>
    have e : Units.mk0 ((Int.negSucc n : ℤ) : ℚ) (by exact_mod_cast hn) =
        generator none * natUnit (n+1) (by omega) := Units.ext (by simp [generator, natUnit])
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨none, rfl⟩)
      (natUnit_mem_closure _ (by omega))

theorem closure_generators : Subgroup.closure (Set.range generator) = ⊤ := by
  apply top_unique
  intro x _
  let q := (x : ℚ)
  have hnum : q.num ≠ 0 := fun h => x.ne_zero ((Rat.num_eq_zero).mp h)
  let num := Units.mk0 (q.num : ℚ) (by exact_mod_cast hnum)
  let den := natUnit q.den q.den_ne_zero
  have hq : x = num * den⁻¹ := by
    apply Units.ext
    exact q.num_div_den.symm.trans (div_eq_mul_inv _ _)
  rw [hq]
  exact Subgroup.mul_mem _ (intUnit_mem_closure _ hnum)
    (Subgroup.inv_mem _ (natUnit_mem_closure _ q.den_ne_zero))

variable {V R : Type*} [CommMonoid R]

private theorem finite_support_of_generators (L : ℚˣ →* V → R)
    (hgen : ∀ i, Function.HasFiniteMulSupport (L (generator i))) (a : ℚˣ) :
    Function.HasFiniteMulSupport (L a) := by
  let H : Subgroup ℚˣ := {
    carrier := {x | Function.HasFiniteMulSupport (L x)}
    one_mem' := by simp [Function.HasFiniteMulSupport]
    mul_mem' := fun hx hy => by
      change Function.HasFiniteMulSupport (L (_ * _))
      rw [map_mul]
      exact hx.mul hy
    inv_mem' := fun {x} hx => by
      apply hx.subset
      intro v hv
      contrapose! hv
      simp only [Function.mem_mulSupport, not_not] at hv ⊢
      have he := congrFun (map_mul L x x⁻¹) v
      simp only [mul_inv_cancel, map_one, Pi.one_apply, Pi.mul_apply, hv, one_mul] at he
      exact he.symm }
  have h : Subgroup.closure (Set.range generator) ≤ H := (Subgroup.closure_le H).mpr (by
    rintro _ ⟨i, rfl⟩
    exact hgen i)
  exact h (by rw [closure_generators]; exact Subgroup.mem_top a)

private theorem finite_support_of_generator_pairs (localSymbol : V → ℚˣ →* ℚˣ →* R)
    (hgen : ∀ i j, Function.HasFiniteMulSupport (fun v => localSymbol v (generator i) (generator j)))
    (a b : ℚˣ) : Function.HasFiniteMulSupport (fun v => localSymbol v a b) := by
  apply finite_support_of_generators (MonoidHom.pi (fun v => (localSymbol v).flip b)) _ a
  intro i
  exact finite_support_of_generators (MonoidHom.pi (fun v => localSymbol v (generator i))) (hgen i) b

private noncomputable def productSymbol (localSymbol : V → ℚˣ →* ℚˣ →* R)
    (hfinite : ∀ a b, Function.HasFiniteMulSupport (fun v => localSymbol v a b)) :
    ℚˣ →* ℚˣ →* R where
  toFun a := {
    toFun b := ∏ᶠ v : V, localSymbol v a b
    map_one' := by simp
    map_mul' b c := by
      simp only [map_mul]
      exact finprod_mul_distrib (hfinite a b) (hfinite a c) }
  map_one' := by ext; simp
  map_mul' a b := by
    ext c
    simp only [map_mul, MonoidHom.mul_apply]
    exact finprod_mul_distrib (hfinite a c) (hfinite b c)

/-- For a family of bilinear symbols of finite support, reciprocity on
the generator pairs implies reciprocity on all nonzero rationals. -/
theorem finprod_eq_one_of_generator_pairs (localSymbol : V → ℚˣ →* ℚˣ →* R)
    (hfinite : ∀ a b, Function.HasFiniteMulSupport (fun v => localSymbol v a b))
    (hgen : ∀ i j, ∏ᶠ v, localSymbol v (generator i) (generator j) = 1)
    (a b : ℚˣ) : ∏ᶠ v, localSymbol v a b = 1 := by
  let N := productSymbol localSymbol hfinite
  have hfirst (i : Option Nat.Primes) : N (generator i) = 1 := by
    apply MonoidHom.eq_of_eqOn_dense closure_generators
    rintro _ ⟨j, rfl⟩
    exact hgen i j
  have hN : N = 1 := by
    apply MonoidHom.eq_of_eqOn_dense closure_generators
    rintro _ ⟨i, rfl⟩
    exact hfirst i
  exact DFunLike.congr_fun (DFunLike.congr_fun hN a) b

/-- The places of `ℚ` indexed by the real place and the rational primes. -/
abbrev Place := Option Nat.Primes

private def two : Nat.Primes := ⟨2, Nat.prime_two⟩

private def primeSymbol (p : Nat.Primes) (a : ℤ) : ℤ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  legendreSym p.val a

private abbrev localAt (v : Place) (a : ℤ) : Place → ℤ := Pi.mulSingle v a

private def signPair (p : Nat.Primes) : Place → ℤ :=
  if p = two then 1
  else localAt (some two) (ZMod.χ₄ p.val) * localAt (some p) (primeSymbol p (-1))

private def twoPair (p : Nat.Primes) : Place → ℤ :=
  if p = two then 1
  else localAt (some two) (ZMod.χ₈ p.val) * localAt (some p) (primeSymbol p 2)

private def primePair (p q : Nat.Primes) : Place → ℤ :=
  if p = two then twoPair q
  else if q = two then twoPair p
  else if p = q then signPair p
  else localAt (some two) ((-1) ^ (p.val / 2 * (q.val / 2))) *
    localAt (some p) (primeSymbol p q.val) * localAt (some q) (primeSymbol q p.val)

/-- The usual values of the quadratic Hilbert symbol on pairs of generators. -/
def generatorValues : Option Nat.Primes → Option Nat.Primes → Place → ℤ
  | none, none => localAt none (-1) * localAt (some two) (-1)
  | none, some p | some p, none => signPair p
  | some p, some q => primePair p q

private theorem signPair_at_odd (p q : Nat.Primes) (hq : q ≠ two) :
    signPair p (some q) = if p = q then primeSymbol q (-1) else 1 := by
  by_cases h : p = q
  · subst p
    simp [signPair, hq, Pi.mul_apply]
  · by_cases hp : p = two <;> simp [signPair, hp, h, Ne.symm hq, Pi.mul_apply]

private theorem twoPair_at_odd (p q : Nat.Primes) (hq : q ≠ two) :
    twoPair p (some q) = if p = q then primeSymbol q 2 else 1 := by
  by_cases h : p = q
  · subst p
    simp [twoPair, hq, Pi.mul_apply]
  · by_cases hp : p = two <;> simp [twoPair, hp, h, Ne.symm hq, Pi.mul_apply]

/-- At an odd prime only generator pairs containing that prime can
contribute to the local symbol. -/
theorem generatorValues_at_odd (q : Nat.Primes) (hq : q.val ≠ 2) (i j : Option Nat.Primes) :
    generatorValues i j (some q) =
      if i = some q then
        if j = some q then primeSymbol q (-1) else primeSymbol q (generatorInteger j)
      else if j = some q then primeSymbol q (generatorInteger i) else 1 := by
  have hq' : q ≠ two := fun h => hq (congrArg Subtype.val h)
  have htwo : (two.val : ℤ) = 2 := rfl
  cases i <;> cases j
  · simp [generatorValues, Pi.mul_apply, Ne.symm hq', Pi.mulSingle_eq_of_ne]
  · simp [generatorValues, signPair_at_odd _ _ hq', generatorInteger]
  · simp [generatorValues, signPair_at_odd _ _ hq', generatorInteger]
  · rename_i p r
    by_cases hp : p = two
    · subst p
      simp [generatorValues, primePair, twoPair_at_odd _ _ hq', Ne.symm hq', generatorInteger, htwo]
    by_cases hr : r = two
    · subst r
      simp [generatorValues, primePair, hp, twoPair_at_odd _ _ hq', Ne.symm hq', generatorInteger, htwo]
    by_cases hpr : p = r
    · subst r
      by_cases he : p = q <;>
        simp [generatorValues, primePair, hp, he, hq', signPair_at_odd _ _ hq']
    by_cases he : p = q
    · subst p
      simp [generatorValues, primePair, hp, hr, hpr, Ne.symm hpr, generatorInteger, Pi.mul_apply]
    by_cases hf : r = q
    · subst r
      simp [generatorValues, primePair, hp, hr, hpr, generatorInteger, Pi.mul_apply]
    · simp [generatorValues, primePair, hp, hr, hpr, he, hf, Ne.symm hq', Pi.mul_apply]

private theorem localAt_finite (v : Place) (a : ℤ) : Function.HasFiniteMulSupport (localAt v a) :=
  (Set.finite_singleton v).subset Pi.mulSupport_mulSingle_subset

private theorem finprod_localAt (v : Place) (a : ℤ) : (∏ᶠ w, localAt v a w) = a := by
  have h : Function.mulSupport (localAt v a) ⊆ (↑({v} : Finset Place) : Set Place) := by
    rw [Finset.coe_singleton]
    exact Pi.mulSupport_mulSingle_subset
  rw [finprod_eq_prod_of_mulSupport_subset _ h]
  simp

private theorem finprod_two_values (v w : Place) (a b : ℤ) :
    (∏ᶠ x, (localAt v a * localAt w b) x) = a * b := by
  change (∏ᶠ x, localAt v a x * localAt w b x) = a * b
  rw [finprod_mul_distrib (localAt_finite v a) (localAt_finite w b),
    finprod_localAt, finprod_localAt]

private theorem finprod_three_values (u v w : Place) (a b c : ℤ) :
    (∏ᶠ x, (localAt u a * localAt v b * localAt w c) x) = a * b * c := by
  change (∏ᶠ x, (localAt u a * localAt v b) x * localAt w c x) = a * b * c
  rw [finprod_mul_distrib ((localAt_finite u a).mul (localAt_finite v b))
    (localAt_finite w c), finprod_two_values, finprod_localAt]

private theorem pow_sign_mul_self (n : ℕ) : (-1 : ℤ)^n * (-1)^n = 1 := by
  rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem coe_ne_two (p : Nat.Primes) (hp : p ≠ two) : p.val ≠ 2 :=
  fun h => hp (Subtype.ext h)

private theorem finprod_signPair (p : Nat.Primes) : (∏ᶠ v, signPair p v) = 1 := by
  by_cases hp : p = two
  · simp [signPair, hp]
  let : Fact p.val.Prime := ⟨p.property⟩
  rw [signPair, if_neg hp, finprod_two_values, primeSymbol,
    legendreSym.at_neg_one (coe_ne_two p hp),
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp (p.property.odd_of_ne_two (coe_ne_two p hp)))]
  exact pow_sign_mul_self _

private theorem finprod_twoPair (p : Nat.Primes) : (∏ᶠ v, twoPair p v) = 1 := by
  by_cases hp : p = two
  · simp [twoPair, hp]
  let : Fact p.val.Prime := ⟨p.property⟩
  have hmod := Nat.odd_iff.mp (p.property.odd_of_ne_two (coe_ne_two p hp))
  rw [twoPair, if_neg hp, finprod_two_values, primeSymbol, legendreSym.at_two (coe_ne_two p hp)]
  simp only [ZMod.χ₈_nat_eq_if_mod_eight, hmod, one_ne_zero, if_false]
  split <;> norm_num

private theorem finprod_primePair (p q : Nat.Primes) : (∏ᶠ v, primePair p q v) = 1 := by
  by_cases hp : p = two
  · simpa only [primePair, if_pos hp] using finprod_twoPair q
  by_cases hq : q = two
  · simpa only [primePair, if_neg hp, if_pos hq] using finprod_twoPair p
  by_cases hpq : p = q
  · simpa only [primePair, if_neg hp, if_neg hq, if_pos hpq] using finprod_signPair p
  let : Fact p.val.Prime := ⟨p.property⟩
  let : Fact q.val.Prime := ⟨q.property⟩
  rw [primePair, if_neg hp, if_neg hq, if_neg hpq, finprod_three_values, mul_assoc, primeSymbol,
    primeSymbol, mul_comm (legendreSym p.val (q.val : ℤ)),
    legendreSym.quadratic_reciprocity (coe_ne_two p hp) (coe_ne_two q hq) (fun h => hpq (Subtype.ext h))]
  exact pow_sign_mul_self _

theorem finprod_generatorValues (i j : Option Nat.Primes) : (∏ᶠ v, generatorValues i j v) = 1 := by
  cases i <;> cases j
  · change (∏ᶠ v, (localAt none (-1) * localAt (some two) (-1)) v) = 1
    rw [finprod_two_values]
    norm_num
  · exact finprod_signPair _
  · exact finprod_signPair _
  · exact finprod_primePair _ _

private theorem generatorValues_finite (i j : Option Nat.Primes) :
    Function.HasFiniteMulSupport (generatorValues i j) := by
  cases i <;> cases j <;> simp only [generatorValues, signPair, primePair, twoPair]
  all_goals repeat' split
  all_goals first
  | exact (localAt_finite _ _).mul (localAt_finite _ _)
  | exact ((localAt_finite _ _).mul (localAt_finite _ _)).mul (localAt_finite _ _)
  | simp [Function.HasFiniteMulSupport]

/-- The local table and bilinearity imply that only finitely many places
have a nontrivial symbol for any fixed pair of rational units. -/
theorem finite_support_of_local_table (localSymbol : Place → ℚˣ →* ℚˣ →* ℤ)
    (htable : ∀ i j v, localSymbol v (generator i) (generator j) = generatorValues i j v)
    (a b : ℚˣ) : Function.HasFiniteMulSupport (fun v => localSymbol v a b) := by
  apply finite_support_of_generator_pairs
  intro i j
  simpa only [htable] using generatorValues_finite i j

/-- Hilbert reciprocity over `ℚ` follows from the explicit local table
and bilinearity. The local formula is used only on generator pairs. -/
theorem finprod_eq_one_of_local_table (localSymbol : Place → ℚˣ →* ℚˣ →* ℤ)
    (htable : ∀ i j v, localSymbol v (generator i) (generator j) = generatorValues i j v)
    (a b : ℚˣ) : ∏ᶠ v, localSymbol v a b = 1 := by
  refine finprod_eq_one_of_generator_pairs localSymbol (finite_support_of_local_table localSymbol htable)
    (fun i j => ?_) a b
  simp only [htable, finprod_generatorValues]

private def realSign : ℚˣ →* ℤ where
  toFun a := if (a : ℚ) < 0 then -1 else 1
  map_one' := by norm_num
  map_mul' a b := by
    rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;>
      rcases lt_or_gt_of_ne b.ne_zero with hb | hb <;>
      simp [Units.val_mul, mul_neg_iff, ha, ha.not_gt, hb, hb.not_gt]

private theorem realSign_mul_self (a : ℚˣ) : realSign a * realSign a = 1 := by
  unfold realSign
  change (if (a : ℚ) < 0 then (-1 : ℤ) else 1) * (if (a : ℚ) < 0 then -1 else 1) = 1
  split <;> norm_num

/-- The real Hilbert symbol is negative exactly when both arguments are negative. -/
def realSymbol : ℚˣ →* ℚˣ →* ℤ where
  toFun a := if (a : ℚ) < 0 then realSign else 1
  map_one' := by norm_num
  map_mul' a b := by
    ext c
    rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;>
      rcases lt_or_gt_of_ne b.ne_zero with hb | hb <;>
      simp [Units.val_mul, mul_neg_iff, ha, ha.not_gt, hb, hb.not_gt, realSign_mul_self]

private theorem realSymbol_apply (a b : ℚˣ) :
    realSymbol a b = if (a : ℚ) < 0 ∧ (b : ℚ) < 0 then -1 else 1 := by
  by_cases h : (a : ℚ) < 0 <;> simp [realSymbol, realSign, h]

/-- At the real place the norm condition is the representation by the
binary quadratic form `x² - b y²`. -/
theorem realSymbol_eq_one_iff_norm (a b : ℚˣ) :
    realSymbol a b = 1 ↔ ∃ x y : ℝ, x^2 - ((b : ℚ) : ℝ) * y^2 = ((a : ℚ) : ℝ) := by
  let A : ℝ := (a : ℚ)
  let B : ℝ := (b : ℚ)
  rcases lt_or_gt_of_ne b.ne_zero with hb | hb
  · have hB : B < 0 := by
      change ((b : ℚ) : ℝ) < 0
      exact_mod_cast hb
    rw [realSymbol_apply]
    by_cases ha : (a : ℚ) < 0
    · have hA : A < 0 := by
        change ((a : ℚ) : ℝ) < 0
        exact_mod_cast ha
      simp only [ha, hb, and_self, if_true, neg_eq_self, one_ne_zero, false_iff]
      rintro ⟨x, y, hy⟩
      change x^2 - B * y^2 = A at hy
      have hz := mul_nonpos_of_nonpos_of_nonneg hB.le (sq_nonneg y)
      nlinarith [sq_nonneg x]
    · have hA : 0 ≤ A := by
        change 0 ≤ ((a : ℚ) : ℝ)
        exact_mod_cast le_of_not_gt ha
      simp only [ha, false_and, if_false, true_iff]
      exact ⟨Real.sqrt A, 0, by simp [A, Real.sq_sqrt hA]⟩
  · have hB : 0 < B := by
      change 0 < ((b : ℚ) : ℝ)
      exact_mod_cast hb
    have hS := Real.sq_sqrt hB.le
    have hS₀ := (Real.sqrt_pos.mpr hB).ne'
    simp only [realSymbol_apply, hb.not_gt, and_false, if_false, true_iff]
    refine ⟨(A + 1) / 2, (A - 1) / (2 * Real.sqrt B), ?_⟩
    change ((A + 1)/2)^2 - B * ((A - 1)/(2*Real.sqrt B))^2 = A
    have he : Real.sqrt B * ((A - 1)/(2*Real.sqrt B)) = (A - 1)/2 := by field_simp
    calc
      _ = ((A + 1)/2)^2 - (Real.sqrt B * ((A-1)/(2*Real.sqrt B)))^2 := by rw [mul_pow, hS]
      _ = A := by rw [he]; ring

@[simp] private theorem localAt_prime_at_real (p : Nat.Primes) (a : ℤ) :
    localAt (some p) a none = 1 := Pi.mulSingle_eq_of_ne (by simp) _

@[simp] private theorem signPair_at_real (p : Nat.Primes) : signPair p none = 1 := by
  by_cases hp : p = two <;> simp [signPair, hp]

@[simp] private theorem twoPair_at_real (p : Nat.Primes) : twoPair p none = 1 := by
  by_cases hp : p = two <;> simp [twoPair, hp]

@[simp] private theorem primePair_at_real (p q : Nat.Primes) : primePair p q none = 1 := by
  by_cases hp : p = two
  · simp [primePair, hp]
  by_cases hq : q = two
  · simp [primePair, hp, hq]
  by_cases hpq : p = q <;> simp [primePair, hp, hq, hpq]

theorem realSymbol_generatorValues (i j : Option Nat.Primes) :
    realSymbol (generator i) (generator j) = generatorValues i j none := by
  cases i <;> cases j
  all_goals simp only [realSymbol_apply, generatorValues]
  · norm_num [generator]
  · rename_i p
    have hp : 0 < (p.val : ℚ) := by exact_mod_cast p.property.pos
    simp [generator, natUnit, hp.not_gt]
  · rename_i p
    have hp : 0 < (p.val : ℚ) := by exact_mod_cast p.property.pos
    simp [generator, natUnit, hp.not_gt]
  · rename_i p q
    have hp : 0 < (p.val : ℚ) := by exact_mod_cast p.property.pos
    simp [generator, natUnit, hp.not_gt]

section OddPrimes

open BSDPadicHilbertNorm
open scoped Padic

private theorem generator_padVal_zero (q : Nat.Primes) (i : Option Nat.Primes) (h : i ≠ some q) :
    padicValInt q.val (generatorInteger i) = 0 := by
  cases i with
  | none => simp [generatorInteger, padicValInt]
  | some r =>
    have hqr : q.val ≠ r.val := fun he => h (congrArg some (Subtype.ext he.symm))
    change padicValNat q.val (Int.natAbs (r.val : ℤ)) = 0
    rw [Int.natAbs_natCast]
    exact padicValNat.eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq q.property r.property).mp hqr)

private theorem generator_valuation_zero (q : Nat.Primes) [Fact q.val.Prime]
    (i : Option Nat.Primes) (h : i ≠ some q) : (((generator i : ℚ) : ℚ_[q.val])).valuation = 0 := by
  rw [coe_generator, Rat.cast_intCast, Padic.valuation_intCast, generator_padVal_zero q i h]
  rfl

/-- The symbol defined by the odd-prime norm equation has the values used
in the global reciprocity table. -/
theorem oddSymbol_generatorValues (q : Nat.Primes) [Fact q.val.Prime] (hq : q.val ≠ 2)
    (i j : Option Nat.Primes) :
    oddRationalSymbol q.val (generator i) (generator j) = generatorValues i j (some q) := by
  have hgen : (generator (some q) : ℚ) = (q.val : ℚ) := rfl
  rw [generatorValues_at_odd q hq]
  by_cases hi : i = some q
  · subst i
    by_cases hj : j = some q
    · subst j
      simp only [if_pos (rfl : some q = some q)]
      exact oddRationalSymbol_uniformizer_uniformizer _ _ hgen hgen
    · simp only [if_neg hj]
      exact oddRationalSymbol_uniformizer_integer _ _ _ hgen (coe_generator j) (generator_padVal_zero q j hj)
  · by_cases hj : j = some q
    · subst j
      simp only [if_neg hi]
      rw [oddRationalSymbol_comm]
      exact oddRationalSymbol_uniformizer_integer _ _ _ hgen (coe_generator i) (generator_padVal_zero q i hi)
    · simp only [if_neg hi, if_neg hj]
      exact oddRationalSymbol_zero_zero _ _ (generator_valuation_zero q i hi) (generator_valuation_zero q j hj)

/-- The verified real and odd-prime symbols, together with a supplied
bilinear symbol at two. -/
noncomputable def rationalSymbols (atTwo : ℚˣ →* ℚˣ →* ℤ) : Place → ℚˣ →* ℚˣ →* ℤ
  | none => realSymbol
  | some q =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    if q.val = 2 then atTwo else oddRationalSymbol q.val

private theorem rationalSymbols_generatorValues (atTwo : ℚˣ →* ℚˣ →* ℤ)
    (hTwo : ∀ i j, atTwo (generator i) (generator j) = generatorValues i j (some ⟨2, Nat.prime_two⟩))
    (i j : Option Nat.Primes) (v : Place) : rationalSymbols atTwo v (generator i) (generator j) =
      generatorValues i j v := by
  cases v with
  | none => exact realSymbol_generatorValues i j
  | some q =>
    by_cases hq : q.val = 2
    · have he : q = ⟨2, Nat.prime_two⟩ := Subtype.ext hq
      subst q
      exact hTwo i j
    · let : Fact q.val.Prime := ⟨q.property⟩
      simpa only [rationalSymbols, if_neg hq] using oddSymbol_generatorValues q hq i j

/-- Only the dyadic generator values remain as an input to reciprocity
for the actual real and odd-prime symbols. -/
theorem finprod_rationalSymbols_eq_one (atTwo : ℚˣ →* ℚˣ →* ℤ)
    (hTwo : ∀ i j, atTwo (generator i) (generator j) = generatorValues i j (some ⟨2, Nat.prime_two⟩))
    (a b : ℚˣ) : ∏ᶠ v, rationalSymbols atTwo v a b = 1 :=
  finprod_eq_one_of_local_table _ (rationalSymbols_generatorValues atTwo hTwo) a b

end OddPrimes

section Dyadic

open BSDDyadicHilbertNorm

private theorem halves_sign (m n : ℕ) :
    (-1 : ℤ)^((m%8/2)*(n%8/2)) = (-1 : ℤ)^((m/2)*(n/2)) := by
  have hm : (m%8/2)%2 = (m/2)%2 := by omega
  have hn : (n%8/2)%2 = (n/2)%2 := by omega
  rw [neg_one_pow_eq_pow_mod_two ((m%8/2)*(n%8/2)), neg_one_pow_eq_pow_mod_two ((m/2)*(n/2))]
  congr 1
  calc
    _ = ((m%8/2)%2 * ((n%8/2)%2)) % 2 := Nat.mul_mod ..
    _ = _ := by rw [hm, hn, ← Nat.mul_mod]

private theorem half_diagonal_sign (n : ℕ) (hodd : n % 2 = 1) :
    (-1 : ℤ)^((n/2)*(n/2)) = ZMod.χ₄ n := by
  rw [ZMod.χ₄_eq_neg_one_pow hodd, neg_one_pow_eq_pow_mod_two ((n/2)*(n/2)),
    neg_one_pow_eq_pow_mod_two (n/2), Nat.mul_mod]
  rcases (show (n/2)%2 = 0 ∨ (n/2)%2 = 1 by omega) with h | h <;> simp [h]

private theorem dyadic_gen_minus_one_minus_one : dyadicRationalSymbol (generator none) (generator none) = -1 := by
  rw [dyadicRationalSymbol_integer_integer _ _ (-1) (-1) (coe_generator none) (coe_generator none)
    (generator_padVal_zero two none (by simp)) (generator_padVal_zero two none (by simp))]
  decide

private theorem dyadic_gen_minus_one_two : dyadicRationalSymbol (generator none) (generator (some two)) = 1 := by
  rw [dyadicRationalSymbol_comm, dyadicRationalSymbol_uniformizer_integer _ _ (-1) rfl (coe_generator none)
    (generator_padVal_zero two none (by simp))]
  decide

private theorem dyadic_gen_minus_one_odd (p : Nat.Primes) (hp : p ≠ two) :
    dyadicRationalSymbol (generator none) (generator (some p)) = ZMod.χ₄ p.val := by
  rw [dyadicRationalSymbol_integer_integer _ _ (-1) (p.val : ℤ) (coe_generator none) (coe_generator (some p))
    (generator_padVal_zero two none (by simp)) (generator_padVal_zero two (some p) (fun h => hp (Option.some.inj h)))]
  change (-1 : ℤ)^((7/2)*((((p.val : ℤ) : ZMod 8)).val/2)) = _
  rw [Int.cast_natCast, ZMod.val_natCast]
  have hodd := Nat.odd_iff.mp (p.property.odd_of_ne_two (coe_ne_two p hp))
  rw [show 7/2 = 7%8/2 from rfl, halves_sign 7 p.val, ZMod.χ₄_eq_neg_one_pow hodd,
    neg_one_pow_eq_pow_mod_two ((7/2)*(p.val/2)), neg_one_pow_eq_pow_mod_two (p.val/2)]
  congr 1
  omega

private theorem dyadic_gen_two_odd (q : Nat.Primes) (hq : q ≠ two) :
    dyadicRationalSymbol (generator (some two)) (generator (some q)) = ZMod.χ₈ q.val := by
  rw [dyadicRationalSymbol_uniformizer_integer _ _ (q.val : ℤ) rfl (coe_generator (some q))
    (generator_padVal_zero two (some q) (fun h => hq (Option.some.inj h))), Int.cast_natCast]

private theorem dyadic_gen_odd_odd (p q : Nat.Primes) (hp : p ≠ two) (hq : q ≠ two) :
    dyadicRationalSymbol (generator (some p)) (generator (some q)) = (-1 : ℤ)^((p.val/2)*(q.val/2)) := by
  rw [dyadicRationalSymbol_integer_integer _ _ (p.val : ℤ) (q.val : ℤ)
    (coe_generator (some p)) (coe_generator (some q))
    (generator_padVal_zero two (some p) (fun h => hp (Option.some.inj h)))
    (generator_padVal_zero two (some q) (fun h => hq (Option.some.inj h))),
    Int.cast_natCast, Int.cast_natCast, ZMod.val_natCast, ZMod.val_natCast]
  exact halves_sign p.val q.val

private theorem signPair_at_two (p : Nat.Primes) :
    signPair p (some two) = if p = two then 1 else ZMod.χ₄ p.val := by
  by_cases hp : p = two <;> simp [signPair, hp, Ne.symm, Pi.mul_apply]

private theorem twoPair_at_two (p : Nat.Primes) :
    twoPair p (some two) = if p = two then 1 else ZMod.χ₈ p.val := by
  by_cases hp : p = two <;> simp [twoPair, hp, Ne.symm, Pi.mul_apply]

/-- The norm symbol at two has the remaining generator values in the
reciprocity table. -/
theorem dyadicSymbol_generatorValues (i j : Option Nat.Primes) :
    dyadicRationalSymbol (generator i) (generator j) = generatorValues i j (some two) := by
  cases i <;> cases j
  · rw [dyadic_gen_minus_one_minus_one]
    simp [generatorValues, Pi.mul_apply, Pi.mulSingle_eq_of_ne]
  · rename_i q
    change _ = signPair q (some two)
    rw [signPair_at_two]
    by_cases hq : q = two
    · subst q
      simpa using dyadic_gen_minus_one_two
    · rw [if_neg hq]
      exact dyadic_gen_minus_one_odd q hq
  · rename_i p
    rw [dyadicRationalSymbol_comm]
    change _ = signPair p (some two)
    rw [signPair_at_two]
    by_cases hp : p = two
    · subst p
      simpa using dyadic_gen_minus_one_two
    · rw [if_neg hp]
      exact dyadic_gen_minus_one_odd p hp
  · rename_i p q
    change _ = primePair p q (some two)
    by_cases hp : p = two
    · subst p
      rw [primePair, if_pos rfl, twoPair_at_two]
      by_cases hq : q = two
      · subst q
        simp only [if_pos rfl]
        exact dyadicRationalSymbol_uniformizer_uniformizer _ _ rfl rfl
      · rw [if_neg hq]
        exact dyadic_gen_two_odd q hq
    by_cases hq : q = two
    · subst q
      rw [dyadicRationalSymbol_comm, primePair, if_neg hp, if_pos rfl, twoPair_at_two, if_neg hp]
      exact dyadic_gen_two_odd p hp
    by_cases hpq : p = q
    · subst q
      rw [primePair, if_neg hp, if_neg hp, if_pos rfl, signPair_at_two, if_neg hp,
        dyadic_gen_odd_odd p p hp hp]
      exact half_diagonal_sign p.val (Nat.odd_iff.mp (p.property.odd_of_ne_two (coe_ne_two p hp)))
    · rw [dyadic_gen_odd_odd p q hp hq]
      simp [primePair, hp, hq, hpq, Ne.symm hp, Ne.symm hq, Pi.mul_apply]

/-- The actual quadratic Hilbert symbols at every rational place. -/
noncomputable def hilbertSymbols : Place → ℚˣ →* ℚˣ →* ℤ := rationalSymbols dyadicRationalSymbol

theorem hilbertSymbols_generatorValues (i j : Option Nat.Primes) (v : Place) :
    hilbertSymbols v (generator i) (generator j) = generatorValues i j v :=
  rationalSymbols_generatorValues _ dyadicSymbol_generatorValues i j v

theorem hilbertSymbols_finiteSupport (a b : ℚˣ) :
    Function.HasFiniteMulSupport (fun v => hilbertSymbols v a b) :=
  finite_support_of_local_table _ hilbertSymbols_generatorValues a b

open scoped Padic in
theorem hilbertSymbols_prime_one_iff (p : Nat.Primes) [Fact p.val.Prime] (a b : ℚˣ) :
    hilbertSymbols (some p) a b = 1 ↔
      BSDPadicHilbertNorm.RepresentsNorm ((a : ℚ) : ℚ_[p.val]) ((b : ℚ) : ℚ_[p.val]) := by
  by_cases hp : p.val = 2
  · have he : p = ⟨2, Nat.prime_two⟩ := Subtype.ext hp
    subst p
    exact dyadicRationalSymbol_one_iff a b
  · simpa only [hilbertSymbols, rationalSymbols, if_neg hp] using
      BSDPadicHilbertNorm.oddRationalSymbol_one_iff hp a b

/-- Hilbert reciprocity for the norm symbols of the real and p-adic completions of `ℚ`. -/
theorem hilbert_reciprocity (a b : ℚˣ) : ∏ᶠ v, hilbertSymbols v a b = 1 :=
  finprod_rationalSymbols_eq_one _ dyadicSymbol_generatorValues a b

end Dyadic

end BSDRationalHilbertReciprocity

#print axioms BSDRationalHilbertReciprocity.closure_generators
#print axioms BSDRationalHilbertReciprocity.finprod_eq_one_of_generator_pairs
#print axioms BSDRationalHilbertReciprocity.finite_support_of_local_table
#print axioms BSDRationalHilbertReciprocity.finprod_eq_one_of_local_table
#print axioms BSDRationalHilbertReciprocity.realSymbol_eq_one_iff_norm
#print axioms BSDRationalHilbertReciprocity.realSymbol_generatorValues
#print axioms BSDRationalHilbertReciprocity.oddSymbol_generatorValues
#print axioms BSDRationalHilbertReciprocity.finprod_rationalSymbols_eq_one
#print axioms BSDRationalHilbertReciprocity.dyadicSymbol_generatorValues
#print axioms BSDRationalHilbertReciprocity.hilbertSymbols_prime_one_iff
#print axioms BSDRationalHilbertReciprocity.hilbert_reciprocity
