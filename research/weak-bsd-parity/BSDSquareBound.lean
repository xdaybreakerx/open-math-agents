import BSDLocalSquareClasses

/-! A uniform bound on square classes at odd residue characteristic. -/
namespace BSDSquareBound
open IsLocalRing BSDLocalSquareClasses BSDRestrictedSquareClasses
open scoped Classical

theorem residue_bound (k : Type*) [Field k] [Finite k] :
    Nat.card (SquareClasses kˣ) ≤ 2 := by
  let G := (powMonoidHom 2 : kˣ →* kˣ)
  change G.range.index ≤ 2
  rw [Subgroup.index_range (f := G)]
  let f : G.ker → Bool := fun a => decide ((a.val : k) = 1)
  have h (a : G.ker) : (a.val : k) = 1 ∨ (a.val : k) = -1 :=
    sq_eq_one_iff.mp (congrArg Units.val a.property)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Units.ext
    simp only [f, decide_eq_decide] at he
    by_cases hx : (x.val : k) = 1
    · exact hx.trans (he.mp hx).symm
    exact ((h x).resolve_left hx).trans ((h y).resolve_left (mt he.mpr hx)).symm
  simpa using Nat.card_le_card_of_injective f hi

theorem unit_bound (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] [Finite (ResidueField R)] (h₂ : IsUnit (2 : R)) :
    Finite (SquareClasses Rˣ) ∧ Nat.card (SquareClasses Rˣ) ≤ 2 := by
  let f := Units.map (residue R).toMonoidHom
  let j := squareClassMap f
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_one j).mpr
    intro x hx
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨v,hv⟩ := (QuotientGroup.eq_one_iff (f u)).mp hx
    obtain ⟨a,ha⟩ := residue_surjective (v : ResidueField R)
    have hu := (residue_ne_zero_iff_isUnit a).mp (ha.symm ▸ v.ne_zero)
    have he : f (u / hu.unit ^ 2) = 1 := by
      rw [map_div, map_pow, show f hu.unit = v from Units.ext ha, ← hv, powMonoidHom_apply, div_self']
    have h₄ : IsUnit (4 : R) := by convert h₂.pow 2 using 1; norm_num
    have hm : ((u / hu.unit ^ 2 : Rˣ) : R) - 1 ∈ Ideal.span {(4 : R)} * maximalIdeal R := by
      rw [Ideal.span_singleton_eq_top.mpr h₄, Ideal.top_mul, ← Ideal.Quotient.eq_zero_iff_mem,
        map_sub, map_one, sub_eq_zero]
      exact congrArg Units.val he
    obtain ⟨w,hw⟩ := exists_square_of_sub_one_mem _ hm
    exact (QuotientGroup.eq_one_iff u).mpr ⟨w * hu.unit, by
      rw [powMonoidHom_apply, mul_pow, hw, div_mul_cancel]⟩
  exact ⟨Finite.of_injective j hj, (Nat.card_le_card_of_injective j hj).trans (residue_bound _)⟩

open ValuativeRel in
theorem local_bound (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]
    (h₂ : IsUnit (2 : 𝒪[K])) : Nat.card (BSDQuadraticCharacters.SquareClasses K) ≤ 4 := by
  let : IsDiscreteValuationRing (Valued.integer (Γ₀ := ValueGroupWithZero K) K) :=
    inferInstanceAs (IsDiscreteValuationRing 𝒪[K])
  have hres : Finite (Valued.ResidueField (Γ₀ := ValueGroupWithZero K) K) := inferInstanceAs (Finite 𝓀[K])
  obtain ⟨hfin,hcard⟩ := unit_bound _ h₂
  obtain ⟨f,hf⟩ := fraction_surjection (R := 𝒪[K]) (K := K)
  have h := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod, Nat.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left 2 hcard)

theorem transfer {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    [Finite (BSDQuadraticCharacters.SquareClasses L)] :
    Nat.card (BSDQuadraticCharacters.SquareClasses K) ≤ Nat.card (BSDQuadraticCharacters.SquareClasses L) := by
  let f := squareClassMap (Units.map e.toRingHom.toMonoidHom)
  let g := squareClassMap (Units.map e.symm.toRingHom.toMonoidHom)
  apply Nat.card_le_card_of_injective f
  apply Function.LeftInverse.injective (g := g)
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ x
  apply congrArg (QuotientGroup.mk' (squares Kˣ))
  exact Units.ext (e.symm_apply_apply (a : K))

open scoped NNReal in
open ValuativeRel in
theorem extension_bound (K L : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [ProperSpace K] [CompleteSpace K] [Field L] [CharZero L] [Algebra K L]
    [FiniteDimensional K L] (h₂ : ‖(2 : K)‖ = 1) :
    Nat.card (BSDQuadraticCharacters.SquareClasses L) ≤ 4 := by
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
  refine (transfer (WithVal.equiv v).symm).trans (local_bound (WithVal v) ?_)
  apply (Valuation.integer.integers (ValuativeRel.valuation (WithVal v))).isUnit_iff_valuation_eq_one.mpr
  apply (ValuativeRel.isEquiv (WithVal.valuation v) (ValuativeRel.valuation (WithVal v))).eq_one_iff_eq_one.mp
  change ‖(2 : L)‖₊ = 1
  rw [← NNReal.coe_inj]
  change ‖(2 : L)‖ = 1
  rw [← map_ofNat (algebraMap K L) 2, norm_algebraMap, h₂, norm_one, one_mul]

open scoped Padic in
theorem padic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {K : Type*} [Field K]
    (e : K ≃+* ℚ_[p]) (E : Type*) [Field E] [CharZero E] [Algebra K E] [FiniteDimensional K E] :
    Finite (BSDQuadraticCharacters.SquareClasses E) ∧
    Nat.card (BSDQuadraticCharacters.SquareClasses E) ≤ 4 := by
  let : Algebra K ℚ_[p] := e.toRingHom.toAlgebra
  let : Algebra ℚ_[p] E := ((algebraMap K E).comp e.symm.toRingHom).toAlgebra
  let : IsScalarTower K ℚ_[p] E := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K E x = algebraMap K E (e.symm (e x))
    rw [e.symm_apply_apply]
  let : FiniteDimensional ℚ_[p] E := Module.Finite.of_restrictScalars_finite K ℚ_[p] E
  refine ⟨finite_squareClasses_of_finiteDimensional ℚ_[p] E, extension_bound ℚ_[p] E ?_⟩
  apply le_antisymm (show ‖algebraMap ℤ_[p] ℚ_[p] (2 : ℤ_[p])‖ ≤ 1 from (2 : ℤ_[p]).property)
  apply le_of_not_gt
  intro hl
  have hdiv : p ∣ 2 := (Padic.norm_natCast_lt_one_iff (p := p) (n := 2)).mp hl
  exact hp (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left (Fact.out : p.Prime).ne_one)

end BSDSquareBound
#print axioms BSDSquareBound.padic
