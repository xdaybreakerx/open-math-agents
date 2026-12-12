import BSDTwoKummer

/-! Finiteness of square classes over nonarchimedean local fields, including
residue characteristic two. -/

namespace BSDLocalSquareClasses

open IsLocalRing Polynomial
open scoped Classical

theorem exists_square_of_sub_one_mem {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)]
    (u : Rˣ) (hu : (u : R) - 1 ∈ Ideal.span {(4 : R)} * maximalIdeal R) :
    ∃ w : Rˣ, w^2 = u := by
  obtain ⟨m, hm, he⟩ := Ideal.mem_span_singleton_mul.mp hu
  let f : R[X] := X^2 + X - C m
  have hf : f.Monic := by
    rw [show f = X^2 + (X - C m) by simp [f, add_sub_assoc]]
    apply monic_X_pow_add
    exact (degree_sub_le _ _).trans_lt (max_lt (by simp) (degree_C_le.trans_lt (by decide)))
  have h₀ : f.eval 0 ∈ maximalIdeal R := by simpa [f] using (maximalIdeal R).neg_mem hm
  have h₁ : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval 0)) := by
    simp [f, derivative_pow]
  obtain ⟨t, ht, _⟩ := HenselianRing.is_henselian f hf 0 h₀ h₁
  have ht' : t^2 + t = m := sub_eq_zero.mp (by simpa [f, IsRoot] using ht)
  have hz : (1 + 2*t)^2 = (u : R) := by
    linear_combination 4 * ht' + he
  have hw : IsUnit (1 + 2*t) := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (hz.symm ▸ u.isUnit)
  exact ⟨hw.unit, Units.ext (by simpa [hw.unit_spec] using hz)⟩

private theorem finite_unit_squareClasses {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [IsDiscreteValuationRing R] [HenselianRing R (maximalIdeal R)]
    (hfin : ∀ n : ℕ, Finite (R ⧸ maximalIdeal R ^ n)) :
    Finite (BSDRestrictedSquareClasses.SquareClasses Rˣ) := by
  let I : Ideal R := Ideal.span {(4 : R)} * maximalIdeal R
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hI : I ≠ ⊥ := by
    change Ideal.span {(4 : R)} * maximalIdeal R ≠ ⊥
    intro h
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot] at h
    exact mul_ne_zero (by norm_num) hπ.ne_zero h
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hπ
  have hpow : I = maximalIdeal R ^ n := by
    rw [hn, hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  let : Finite (R ⧸ I) := hpow.symm ▸ hfin n
  let f := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have hk : f.ker ≤ BSDRestrictedSquareClasses.squares Rˣ := by
    intro u hu
    have he : Ideal.Quotient.mk I (u : R) = 1 := congrArg Units.val hu
    have hmem : (u : R) - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, he, sub_self]
    obtain ⟨w, hw⟩ := exists_square_of_sub_one_mem u hmem
    exact ⟨w, hw⟩
  let : Finite (Rˣ ⧸ f.ker) := Finite.of_equiv f.range (QuotientGroup.quotientKerEquivRange f).symm.toEquiv
  let j := QuotientGroup.map f.ker (BSDRestrictedSquareClasses.squares Rˣ) (MonoidHom.id Rˣ)
    (fun _ hu => hk hu)
  exact Finite.of_surjective j (by
    intro x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact ⟨QuotientGroup.mk u, rfl⟩)

theorem fraction_surjection {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    : ∃ f : Fin 2 × BSDRestrictedSquareClasses.SquareClasses Rˣ →
      BSDQuadraticCharacters.SquareClasses K, Function.Surjective f := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let v := Units.mk0 (algebraMap R K π) (by simpa using hπ.ne_zero)
  let q := QuotientGroup.mk' ((powMonoidHom 2 : Kˣ →* Kˣ).range)
  let m := Units.map (algebraMap R K).toMonoidHom
  let mSq := BSDRestrictedSquareClasses.squareClassMap m
  let f (a : Fin 2 × BSDRestrictedSquareClasses.SquareClasses Rˣ) : BSDQuadraticCharacters.SquareClasses K :=
    mSq a.2 * (q v)^a.1.val
  refine ⟨f, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ a.ne_zero
  have ha : a = m u * v^n := by
    apply Units.ext
    simpa [m, v, Algebra.smul_def, Units.smul_def] using hn
  have hsq : (q v)^2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (v^2)).mpr ⟨v, rfl⟩
  have hnmod : ((n % 2).toNat : ℤ) = n % 2 := Int.toNat_of_nonneg (Int.emod_nonneg n (by decide))
  have hnlt : (n % 2).toNat < 2 := by omega
  refine ⟨(⟨(n % 2).toNat, hnlt⟩, QuotientGroup.mk u), ?_⟩
  change q (m u) * (q v)^(n % 2).toNat = q a
  rw [ha, map_mul, map_zpow, ← zpow_natCast, hnmod]
  congr 1
  calc
    (q v)^(n % 2) = (q v)^(n % 2) * ((q v)^2)^(n / 2) := by
      rw [hsq, one_zpow]
      exact (mul_one ((q v)^(n % 2))).symm
    _ = (q v)^(n % 2) * (q v)^((2 : ℤ)*(n / 2)) := by
      exact congrArg (fun y => (q v)^(n % 2) * y) (zpow_mul (q v) 2 (n / 2)).symm
    _ = (q v)^n := by rw [← zpow_add, show n % 2 + 2*(n/2) = n by omega]

open ValuativeRel in
/-- A characteristic-zero nonarchimedean local field has finitely many square classes. -/
theorem finite_squareClasses (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] :
    Finite (BSDQuadraticCharacters.SquareClasses K) := by
  let : IsDiscreteValuationRing (Valued.integer (Γ₀ := ValueGroupWithZero K) K) :=
    inferInstanceAs (IsDiscreteValuationRing 𝒪[K])
  have hres : Finite (Valued.ResidueField (Γ₀ := ValueGroupWithZero K) K) := inferInstanceAs (Finite 𝓀[K])
  let : Finite (BSDRestrictedSquareClasses.SquareClasses 𝒪[K]ˣ) :=
    finite_unit_squareClasses (fun n => Valued.integer.finite_quotient_maximalIdeal_pow_of_finite_residueField
      hres n)
  obtain ⟨f, hf⟩ := fraction_surjection (R := 𝒪[K]) (K := K)
  exact Finite.of_surjective f hf

/-- The cardinality of square classes only depends on the underlying field. -/
theorem finite_of_ringEquiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    [Finite (BSDQuadraticCharacters.SquareClasses L)] : Finite (BSDQuadraticCharacters.SquareClasses K) := by
  let f := BSDRestrictedSquareClasses.squareClassMap (Units.map e.toRingHom.toMonoidHom)
  let g := BSDRestrictedSquareClasses.squareClassMap (Units.map e.symm.toRingHom.toMonoidHom)
  apply Finite.of_injective f
  apply Function.LeftInverse.injective (g := g)
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ x
  apply congrArg (QuotientGroup.mk' (BSDRestrictedSquareClasses.squares Kˣ))
  exact Units.ext (e.symm_apply_apply (a : K))

open scoped NNReal in
/-- Every finite extension of a characteristic-zero locally compact
nonarchimedean normed field has finitely many square classes. -/
theorem finite_squareClasses_of_finiteDimensional (K L : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [ProperSpace K] [CompleteSpace K] [Field L] [CharZero L] [Algebra K L]
    [FiniteDimensional K L] : Finite (BSDQuadraticCharacters.SquareClasses L) := by
  let : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField K L
  let : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  let : ProperSpace L := FiniteDimensional.proper K L
  let : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := K) (L := L))
  let v := NormedField.valuation (K := L)
  let : Valued L ℝ≥0 := NormedField.toValued
  let e : WithVal v ≃ᵤ L := WithVal.uniformEquiv rfl (Valuation.IsEquiv.refl (v := v))
  let : LocallyCompactSpace (WithVal v) := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  have hv : (WithVal.valuation v).IsNontrivial := by
    obtain ⟨a, ha⟩ := NormedField.exists_one_lt_nnnorm L
    have h : 1 < WithVal.valuation v (WithVal.toVal v a) := ha
    exact ⟨_, ne_of_gt (zero_lt_one.trans h), ne_of_gt h⟩
  let : ValuativeRel.IsNontrivial (WithVal v) :=
    (ValuativeRel.isNontrivial_iff_isNontrivial (WithVal.valuation v)).mpr hv
  let : IsNonarchimedeanLocalField (WithVal v) := ⟨⟩
  let : Finite (BSDQuadraticCharacters.SquareClasses (WithVal v)) := finite_squareClasses (WithVal v)
  exact finite_of_ringEquiv (WithVal.equiv v).symm

end BSDLocalSquareClasses

#print axioms BSDLocalSquareClasses.finite_squareClasses
#print axioms BSDLocalSquareClasses.finite_squareClasses_of_finiteDimensional
