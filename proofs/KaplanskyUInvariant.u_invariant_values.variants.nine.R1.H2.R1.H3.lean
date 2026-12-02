import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1
import Mathlib

/- The Clifford-index part of Izhboldin’s preservation argument. The proof descends a
putative square root over the rational chart by conjugating it into the polynomial
ring in one variable at a time. The resulting anticommuting roots give an injection
from a 64-dimensional simple Clifford algebra into a 16-dimensional division algebra. -/

namespace KaplanskyNineWittSplitting

open QuadraticMap

def hyperbolicPlane (F : Type*) [Field F] : QuadraticForm F (F × F) :=
  linMulLin (LinearMap.fst F F F) (LinearMap.snd F F F)

@[simp]
theorem hyperbolicPlane_apply {F : Type*} [Field F] (x : F × F) :
    hyperbolicPlane F x = x.1 * x.2 := rfl

/-- The orthogonal sum of `n` hyperbolic planes. -/
def hyperbolicSum (F : Type*) [Field F] (n : ℕ) :
    QuadraticForm F (Fin n → F × F) :=
  QuadraticMap.pi fun _ => hyperbolicPlane F

end KaplanskyNineWittSplitting

namespace KaplanskyNineWittBaseChange

open TensorProduct QuadraticMap
open scoped TensorProduct

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Invertible (2 : F)]

noncomputable def baseChangeDiagonal {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → F) :
    (QuadraticForm.baseChange E (weightedSumSquares F a)).IsometryEquiv
      (weightedSumSquares E (fun i => algebraMap F E (a i))) where
  toLinearEquiv := TensorProduct.piScalarRight F E E I
  map_app' := by
    have h : (weightedSumSquares E (fun i => algebraMap F E (a i))).comp
        (TensorProduct.piScalarRight F E E I).toLinearMap = QuadraticForm.baseChange E (weightedSumSquares F a) := by
      apply baseChange_ext
      intro v
      simp [weightedSumSquares_apply, Algebra.smul_def, map_sum, map_mul,
        TensorProduct.piScalarRightHom_tmul]
    intro v
    exact congrArg (fun p : QuadraticForm E (E ⊗[F] (I → F)) => p v) h

end KaplanskyNineWittBaseChange

/- Dimension bounds for the division-algebra part of a Clifford algebra
after finite scalar extension. -/

namespace KaplanskyNineCliffordIndex

open scoped Matrix.Module TensorProduct
open TensorProduct

/-- A representation of a division algebra on matrix columns imposes a
divisibility condition on their dimension over the base field. -/
theorem finrank_dvd_of_matrix_representation {F D B ι : Type*}
    [Field F] [DivisionRing D] [Ring B] [Algebra F D] [Algebra F B]
    [FiniteDimensional F B] [Fintype ι] [DecidableEq ι] (f : D →ₐ[F] Matrix ι ι B) :
    Module.finrank F D ∣ Fintype.card ι * Module.finrank F B := by
  let M := ι → B
  let _ : Module D M := Module.compHom M f.toRingHom
  let _ : IsScalarTower F D M := IsScalarTower.of_algebraMap_smul fun a v => by
    change f (algebraMap F D a) • v = a • v
    rw [f.commutes]
    have hs : algebraMap F (Matrix ι ι B) a = Matrix.scalar ι (algebraMap F B a) := by
      ext i j
      simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [hs, Matrix.Module.scalar_smul]
    ext i
    exact Algebra.smul_def a (v i) |>.symm
  have h := Module.finrank_dvd_finrank_right F D M
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h

private theorem finrank_scalar_extension {F E D : Type*}
    [Field F] [Field E] [Algebra F E] [Ring D] [Algebra F D]
    [FiniteDimensional F D] :
    Module.finrank E (E ⊗[F] D) = Module.finrank F D := by
  let b := Module.Free.chooseBasis F D
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex F D)
  exact (Module.finrank_eq_card_basis (b.baseChange E)).trans
    (Module.finrank_eq_card_basis b).symm

/-- If the scalar extension of a division algebra is written as a matrix
algebra over another division algebra, the matrix size divides the extension
degree. -/
theorem matrix_size_dvd_extension_degree {F E D D' ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [DivisionRing D] [DivisionRing D'] [Algebra F D] [Algebra E D']
    [FiniteDimensional F D] [FiniteDimensional E D']
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : (E ⊗[F] D) ≃ₐ[E] Matrix ι ι D') :
    Fintype.card ι ∣ Module.finrank F E := by
  let _ : Algebra F D' := Algebra.compHom D' (algebraMap F E)
  let _ : IsScalarTower F E D' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : FiniteDimensional F D' := Module.Finite.trans E D'
  let f : D →ₐ[F] Matrix ι ι D' :=
    (e.restrictScalars F).toAlgHom.comp Algebra.TensorProduct.includeRight
  have h := finrank_dvd_of_matrix_representation f
  have hD' := Module.finrank_mul_finrank F E D'
  rw [← hD'] at h
  have hd := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_matrix] at hd
  rw [finrank_scalar_extension] at hd
  rw [hd] at h
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hdim : 0 < Module.finrank E D' := Module.finrank_pos
  have hcancel : (Fintype.card ι * Module.finrank E D') * Fintype.card ι ∣
      (Fintype.card ι * Module.finrank E D') * Module.finrank F E := by
    convert h using 1 <;> ac_rfl
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hcard hdim) hcancel

/-- A central division algebra remains simple after finite scalar extension.
Choose a nonzero element of a two-sided ideal with the fewest nonzero
coefficients in a basis of the extension field. Normalize a coefficient to
one. Commutators with the original algebra then have strictly smaller support
and must vanish, forcing every coefficient to be central. -/
theorem simple_tensor_of_central_division {F E D : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] :
    IsSimpleRing (E ⊗[F] D) := by
  classical
  let ι := Module.Free.ChooseBasisIndex F E
  let b : Module.Basis ι F E := Module.Free.chooseBasis F E
  let _ : Fintype ι := Fintype.ofFinite ι
  let c (i : ι) : E ⊗[F] D →ₗ[F] D :=
    (TensorProduct.lid F D).toLinearMap.comp (TensorProduct.map (b.coord i) LinearMap.id)
  have ct (i : ι) (x : E) (d : D) : c i (x ⊗ₜ[F] d) = b.repr x i • d := by
    simp [c, Module.Basis.coord_apply]
  have expand (z : E ⊗[F] D) : (∑ i, b i ⊗ₜ[F] c i z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x d =>
      simp only [ct, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
  have cr (i : ι) (z : E ⊗[F] D) (d : D) :
      c i (z * (1 ⊗ₜ[F] d)) = c i z * d := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x d' =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, ct]
    | add x y hx hy => simp [add_mul, hx, hy]
  have cl (i : ι) (z : E ⊗[F] D) (d : D) :
      c i ((1 ⊗ₜ[F] d) * z) = d * c i z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x d' =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, ct]
    | add x y hx hy => simp [mul_add, hx, hy]
  let support (z : E ⊗[F] D) := Finset.univ.filter fun i => c i z ≠ 0
  have member_iff (z : E ⊗[F] D) (i : ι) : i ∈ support z ↔ c i z ≠ 0 := by
    simp [support]
  apply isSimpleRing_iff_isTwoSided_imp.mpr
  refine ⟨inferInstance, ?_⟩
  intro I hI
  let _ : I.IsTwoSided := hI
  by_cases hb : I = ⊥
  · exact Or.inl hb
  right
  obtain ⟨z, hz, hne⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra! h
    apply hb
    apply eq_bot_iff.mpr
    intro x hx
    rw [h x hx]
    exact Ideal.zero_mem _
  let P (n : ℕ) : Prop := ∃ z ∈ I, z ≠ 0 ∧ (support z).card = n
  have hex : ∃ n, P n := ⟨_, z, hz, hne, rfl⟩
  obtain ⟨z, hz, hne, hmin⟩ := Nat.find_spec hex
  obtain ⟨j, hj⟩ : ∃ j, c j z ≠ 0 := by
    by_contra! h
    exact hne (by simpa only [h, TensorProduct.tmul_zero, Finset.sum_const_zero] using (expand z).symm)
  let w := z * (1 ⊗ₜ[F] (c j z)⁻¹)
  have hw : w ∈ I := I.mul_mem_right _ hz
  have hcj : c j w = 1 := by
    change c j (z * (1 ⊗ₜ[F] (c j z)⁻¹)) = 1
    rw [cr, mul_inv_cancel₀ hj]
  have hsw : support w = support z := by
    ext i
    rw [member_iff, member_iff]
    change c i (z * (1 ⊗ₜ[F] (c j z)⁻¹)) ≠ 0 ↔ c i z ≠ 0
    rw [cr]
    simp [hj]
  have hcomm (d : D) : (1 ⊗ₜ[F] d) * w - w * (1 ⊗ₜ[F] d) = 0 := by
    let v := (1 ⊗ₜ[F] d) * w - w * (1 ⊗ₜ[F] d)
    by_contra hzero
    have hv : v ∈ I := I.sub_mem (I.mul_mem_left _ hw) (I.mul_mem_right _ hw)
    have hsubset : support v ⊆ support w := by
      intro i hi
      rw [member_iff] at hi
      change c i ((1 ⊗ₜ[F] d) * w - w * (1 ⊗ₜ[F] d)) ≠ 0 at hi
      rw [map_sub, cl i w d, cr i w d] at hi
      rw [member_iff]
      intro h
      apply hi
      rw [h, mul_zero, zero_mul, sub_self]
    have hstrict : support v ⊂ support w := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsubset, fun he => ?_⟩
      have hjw : j ∈ support w := (member_iff _ _).2 (by simp [hcj])
      have hjv := (member_iff v j).1 (he.symm ▸ hjw)
      exact hjv (by simp [v, cl, cr, hcj])
    have hlt := Finset.card_lt_card hstrict
    rw [hsw, hmin] at hlt
    exact Nat.find_min hex hlt ⟨v, hv, hzero, rfl⟩
  have hcentral (i : ι) : c i w ∈ Subalgebra.center F D := by
    rw [Subalgebra.mem_center_iff]
    intro d
    have h := congrArg (c i) (hcomm d)
    simpa only [map_sub, cl, cr, map_zero, sub_eq_zero] using h
  have hlift (i : ι) : ∃ a : F, algebraMap F D a = c i w :=
    (Algebra.IsCentral.out (K := F) (D := D) (hcentral i))
  choose a ha using hlift
  have hscalar : w = algebraMap E (E ⊗[F] D) (∑ i, a i • b i) := by
    rw [← expand w, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ha i, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    rfl
  have hscalar0 : (∑ i, a i • b i) ≠ 0 := by
    intro he
    have hw0 : w = 0 := by simp [hscalar, he]
    exact one_ne_zero (hcj.symm.trans (by simp [hw0]))
  apply Ideal.eq_top_of_isUnit_mem I hw
  rw [hscalar]
  exact (isUnit_iff_ne_zero.mpr hscalar0).map (algebraMap E (E ⊗[F] D))

/-- A finite scalar extension of degree coprime to the dimension of a
central division algebra leaves it a division algebra. -/
theorem isUnit_tensor_of_coprime_degree {F E D : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    (hcop : Nat.Coprime (Module.finrank F E) (Module.finrank F D)) :
    ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  classical
  let A := E ⊗[F] D
  let _ : IsSimpleRing A := simple_tensor_of_central_division
  let _ : FiniteDimensional E A := Module.Finite.of_basis
    ((Module.Free.chooseBasis F D).baseChange E)
  let _ : IsArtinianRing A := IsArtinianRing.of_finite E A
  obtain ⟨n, hn, B, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite E A
  let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hd : n ∣ Module.finrank F E := by
    simpa only [Fintype.card_fin] using matrix_size_dvd_extension_degree e
  have hnD : n ∣ Module.finrank F D := by
    have he := e.toLinearEquiv.finrank_eq
    change Module.finrank E (E ⊗[F] D) = _ at he
    rw [finrank_scalar_extension, Module.finrank_matrix, Fintype.card_fin] at he
    exact ⟨n * Module.finrank E B, by rw [he, mul_assoc]⟩
  have hone := Nat.eq_one_of_dvd_coprimes hcop hd hnD
  subst n
  intro x hx
  have he : e x ≠ 0 := by simpa only [map_zero] using e.injective.ne hx
  let scalar : B →+* Matrix (Fin 1) (Fin 1) B := Matrix.scalar (Fin 1)
  have hscalar : scalar (e x 0 0) = e x := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simp [scalar, Matrix.scalar_apply]
  have hnz : e x 0 0 ≠ 0 := by
    intro hz
    exact he (hscalar.symm.trans (by rw [hz, map_zero]))
  have hu : IsUnit (e x) := hscalar ▸ (isUnit_iff_ne_zero.mpr hnz).map scalar
  simpa only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using hu.map e.symm.toAlgHom


/-- Scalar extension of a matrix algebra over the base field acts on its
coefficient algebra. -/
noncomputable def tensorMatrixEquiv {F E D ι : Type*}
    [Field F] [Field E] [Algebra F E] [Ring D] [Algebra F D]
    [Fintype ι] [DecidableEq ι] :
    (E ⊗[F] Matrix ι ι D) ≃ₐ[E] Matrix ι ι (E ⊗[F] D) := by
  let B := E ⊗[F] D
  let i : (E ⊗[F] Matrix ι ι D) ≃ₐ[E] E ⊗[F] (D ⊗[F] Matrix ι ι F) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) (matrixEquivTensor ι F D)
  let j : (E ⊗[F] (D ⊗[F] Matrix ι ι F)) ≃ₐ[E] B ⊗[F] Matrix ι ι F :=
    (Algebra.TensorProduct.assoc F F E E D (Matrix ι ι F)).symm
  let k : B ⊗[F] Matrix ι ι F ≃ₐ[F] Matrix ι ι B := (matrixEquivTensor ι F B).symm
  let kE : B ⊗[F] Matrix ι ι F ≃ₐ[E] Matrix ι ι B := AlgEquiv.ofRingEquiv
    (f := k.toRingEquiv) (fun a => by
      change k (algebraMap E B a ⊗ₜ[F] (1 : Matrix ι ι F)) = algebraMap E (Matrix ι ι B) a
      rw [matrixEquivTensor_apply_symm]
      ext x y
      by_cases h : x = y
      · subst y
        simp [Matrix.algebraMap_matrix_apply]
      · simp [Matrix.algebraMap_matrix_apply, h])
  exact i.trans (j.trans kE)

/-- If a matrix presentation has a central division coefficient algebra of
two-power dimension, an odd-degree extension keeps the same matrix size and
the scalar-extended coefficient algebra is still division. -/
theorem matrix_presentation_preserved_of_odd_degree {F E A D ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Ring A] [Algebra F A] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] [Fintype ι] [DecidableEq ι]
    (e : A ≃ₐ[F] Matrix ι ι D) (k : ℕ) (hk : Module.finrank F D = 2 ^ k)
    (hodd : Odd (Module.finrank F E)) :
    Nonempty ((E ⊗[F] A) ≃ₐ[E] Matrix ι ι (E ⊗[F] D)) ∧
      ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  constructor
  · exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e).trans tensorMatrixEquiv⟩
  · apply isUnit_tensor_of_coprime_degree
    rw [hk]
    apply Nat.prime_two.coprime_pow_of_not_dvd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff.mp hodd]
    decide

/-- Over an infinite field, a polynomial tensor product with a division
algebra has no zero divisors. Nonzero coordinates from two factors can be
kept simultaneously nonzero by evaluating at a suitable base-field point. -/
theorem noZeroDivisors_polynomialTensor {F D J : Type*}
    [Field F] [Infinite F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D] :
    NoZeroDivisors (MvPolynomial J F ⊗[F] D) := by
  classical
  let R := MvPolynomial J F
  let ι := Module.Free.ChooseBasisIndex F D
  let b : Module.Basis ι F D := Module.Free.chooseBasis F D
  let _ : Fintype ι := Fintype.ofFinite ι
  let c := b.baseChange R
  let specialize (p : J → F) : R ⊗[F] D →ₐ[F] D :=
    (Algebra.TensorProduct.lid F D).toAlgHom.comp
      (Algebra.TensorProduct.map (MvPolynomial.aeval p) (AlgHom.id F D))
  have eval_coeff (p : J → F) (z : R ⊗[F] D) (i : ι) :
      b.repr (specialize p z) i = MvPolynomial.eval p (c.repr z i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r d =>
      change b.repr (MvPolynomial.eval p r • d) i =
        MvPolynomial.eval p ((b.baseChange R).repr (r ⊗ₜ[F] d) i)
      rw [Module.Basis.baseChange_repr_tmul, MvPolynomial.smul_eval, map_smul,
        Finsupp.smul_apply, smul_eq_mul, mul_comm]
    | add x y hx hy => simp [map_add, hx, hy]
  have coord (z : R ⊗[F] D) (hz : z ≠ 0) : ∃ i, c.repr z i ≠ 0 := by
    by_contra! h
    apply hz
    apply c.repr.injective
    ext i
    simp [h]
  constructor
  intro x y hxy
  by_contra! hn
  obtain ⟨i, hi⟩ := coord x hn.1
  obtain ⟨j, hj⟩ := coord y hn.2
  let r := c.repr x i * c.repr y j
  obtain ⟨p, hp⟩ : ∃ p : J → F, MvPolynomial.eval p r ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hi hj) (MvPolynomial.funext fun p => by rw [map_zero]; exact h p)
  have hpx : specialize p x ≠ 0 := by
    intro hz
    have he := eval_coeff p x i
    rw [hz, map_zero, Finsupp.zero_apply] at he
    exact hp (by simp [r, ← he])
  have hpy : specialize p y ≠ 0 := by
    intro hz
    have he := eval_coeff p y j
    rw [hz, map_zero, Finsupp.zero_apply] at he
    exact hp (by simp [r, ← he])
  exact (mul_ne_zero hpx hpy) (by simpa only [map_mul, map_zero] using congrArg (specialize p) hxy)

/-- A division algebra stays division over a multivariate rational function
field over an infinite base field. -/
theorem isUnit_rationalFunction_tensor {F E D J : Type*}
    [Field F] [Infinite F] [Field E] [Algebra F E]
    [Algebra (MvPolynomial J F) E] [IsScalarTower F (MvPolynomial J F) E]
    [IsFractionRing (MvPolynomial J F) E]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] :
    ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  classical
  let R := MvPolynomial J F
  let T := R ⊗[F] D
  let A := E ⊗[F] D
  let _ : NoZeroDivisors T := noZeroDivisors_polynomialTensor
  let ι := Module.Free.ChooseBasisIndex F D
  let b : Module.Basis ι F D := Module.Free.chooseBasis F D
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : FiniteDimensional E A := Module.Finite.of_basis (b.baseChange E)
  let f : T →ₐ[F] A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom F R E) (AlgHom.id F D)
  have hf : Function.Injective f := by
    have hmap : f.toLinearMap = ((IsScalarTower.toAlgHom F R E).toLinearMap).rTensor D := by
      ext r d
      rfl
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := D)
      (IsScalarTower.toAlgHom F R E).toLinearMap (IsFractionRing.injective R E)
    rw [← hmap] at hinj
    exact hinj
  have clear (x : A) : ∃ d : E, d ≠ 0 ∧ ∃ z : T, f z = d • x := by
    let v (i : ι) := (b.baseChange E).repr x i
    let S := nonZeroDivisors R
    let d := IsLocalization.commonDenom S Finset.univ v
    let r (i : ι) := IsLocalization.integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
    have hr (i : ι) : algebraMap R E (r i) = algebraMap R E (d : R) * v i := by
      simpa only [r, d, S, Submonoid.smul_def, Algebra.smul_def] using
        IsLocalization.map_integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
    refine ⟨algebraMap R E (d : R),
      (map_ne_zero_iff _ (IsFractionRing.injective R E)).2 (nonZeroDivisors.ne_zero d.2),
      ∑ i, r i ⊗ₜ[F] b i, ?_⟩
    have hterm (i : ι) : f (r i ⊗ₜ[F] b i) =
        algebraMap R E (d : R) • (v i • (b.baseChange E) i) := by
      change algebraMap R E (r i) ⊗ₜ[F] b i = _
      rw [hr, Module.Basis.baseChange_apply, smul_tmul', smul_tmul']
      simp
    simp only [map_sum, hterm, ← Finset.smul_sum, v, (b.baseChange E).sum_repr]
  let _ : NoZeroDivisors A := ⟨by
    intro x y hxy
    obtain ⟨d, hd, z, hz⟩ := clear x
    obtain ⟨e, he, w, hw⟩ := clear y
    have hp : z * w = 0 := by
      apply hf
      rw [map_mul, hz, hw, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hxy, smul_zero,
        smul_zero, map_zero]
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl ((smul_eq_zero.mp (hz.symm.trans (h ▸ map_zero f))).resolve_left hd)
    · exact Or.inr ((smul_eq_zero.mp (hw.symm.trans (h ▸ map_zero f))).resolve_left he)⟩
  let _ : IsDomain A := NoZeroDivisors.to_isDomain A
  let _ : DivisionRing A := divisionRingOfFiniteDimensional E A
  intro x hx
  exact isUnit_iff_ne_zero.mpr hx

/-- A division algebra stays division under a unirational extension, meaning
a field extension embedded in a purely transcendental extension. -/
theorem isUnit_unirational_tensor {F E G D J : Type*}
    [Field F] [Infinite F] [Field E] [Algebra F E] [Field G] [Algebra F G]
    [Algebra (MvPolynomial J F) G] [IsScalarTower F (MvPolynomial J F) G]
    [IsFractionRing (MvPolynomial J F) G]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] (emb : E →ₐ[F] G) :
    ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  let A := E ⊗[F] D
  let f : A →ₐ[F] G ⊗[F] D := Algebra.TensorProduct.map emb (AlgHom.id F D)
  have hf : Function.Injective f := by
    have hmap : f.toLinearMap = emb.toLinearMap.rTensor D := by
      ext r d
      rfl
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := D)
      emb.toLinearMap emb.injective
    rw [← hmap] at hinj
    exact hinj
  let _ : NoZeroDivisors A := ⟨by
    intro x y hxy
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have hfx : f x ≠ 0 := by simpa only [map_zero] using hf.ne hx
      obtain ⟨u, hu⟩ := isUnit_rationalFunction_tensor (J := J) (f x) hfx
      have hp : (↑u : G ⊗[F] D) * f y = 0 := by
        rw [hu, ← map_mul, hxy, map_zero]
      have hz : f y = 0 := by
        have h := congrArg (fun t => (↑u⁻¹ : G ⊗[F] D) * t) hp
        simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using h
      exact hf (hz.trans (map_zero f).symm)⟩
  let _ : IsDomain A := NoZeroDivisors.to_isDomain A
  let _ : FiniteDimensional E A :=
    Module.Finite.of_basis ((Module.Free.chooseBasis F D).baseChange E)
  let _ : DivisionRing A := divisionRingOfFiniteDimensional E A
  intro x hx
  exact isUnit_iff_ne_zero.mpr hx

/-- For a central finite-dimensional division algebra, the matrix
presentation persists under a unirational scalar extension. The finite
base-field case follows from Wedderburn's little theorem. -/
theorem matrix_presentation_preserved_of_unirational {F E G A D J ι : Type*}
    [Field F] [Field E] [Algebra F E] [Field G] [Algebra F G]
    [Algebra (MvPolynomial J F) G] [IsScalarTower F (MvPolynomial J F) G]
    [IsFractionRing (MvPolynomial J F) G]
    [Ring A] [Algebra F A] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] [Fintype ι] [DecidableEq ι]
    (e : A ≃ₐ[F] Matrix ι ι D) (emb : E →ₐ[F] G) :
    Nonempty ((E ⊗[F] A) ≃ₐ[E] Matrix ι ι (E ⊗[F] D)) ∧
      ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  refine ⟨⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e).trans tensorMatrixEquiv⟩, ?_⟩
  rcases finite_or_infinite F with hF | hF
  · let b := Module.Free.chooseBasis F D
    let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex F D)
    let _ : Finite D := Finite.of_injective b.equivFun b.equivFun.injective
    let _ : Field D := littleWedderburn D
    have hs : Function.Surjective (algebraMap F D) := fun d =>
      Algebra.IsCentral.out (K := F) (D := D) (by
        rw [Subalgebra.mem_center_iff]
        exact fun x => mul_comm x d)
    let f : F ≃ₐ[F] D := AlgEquiv.ofBijective (Algebra.ofId F D)
      ⟨(algebraMap F D).injective, hs⟩
    let g : E ⊗[F] D ≃ₐ[E] E :=
      (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) f.symm).trans
        (Algebra.TensorProduct.rid F E E)
    intro x hx
    have hg : g x ≠ 0 := by simpa only [map_zero] using g.injective.ne hx
    simpa only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
      (isUnit_iff_ne_zero.mpr hg).map g.symm.toAlgHom
  · exact isUnit_unirational_tensor (J := J) emb

end KaplanskyNineCliffordIndex

/- Scalar extension commutes with the even Clifford algebra in characteristic
different from two. -/

namespace KaplanskyNineEvenCliffordBaseChange

open CliffordAlgebra TensorProduct
open scoped TensorProduct

variable {F V : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]

private theorem eq_of_add_self_eq_add_self {K M : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] {x y : M} (h : x + x = y + y) : x = y := by
  rw [← two_smul K, ← two_smul K] at h
  exact (smul_right_injective _ (Invertible.ne_zero (2 : K))) h

private noncomputable def evenProjection (q : QuadraticForm F V) :
    CliffordAlgebra q →ₗ[F] CliffordAlgebra.even q :=
  (LinearMap.fst F (evenOdd q 0) (evenOdd q 1)).comp
    (Submodule.prodEquivOfIsCompl (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q)).symm.toLinearMap

omit [Invertible (2 : F)] in
private theorem evenProjection_left (q : QuadraticForm F V) (x : even q) :
    evenProjection q (x : CliffordAlgebra q) = x := by
  let y : evenOdd q 0 := ⟨x.val, x.2⟩
  exact congrArg Prod.fst (Submodule.prodEquivOfIsCompl_symm_apply_left
    (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q) y)

omit [Invertible (2 : F)] in
private theorem evenProjection_double (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    (↑(evenProjection q x) : CliffordAlgebra q) + ↑(evenProjection q x) = x + involute x := by
  let e := Submodule.prodEquivOfIsCompl (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q)
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
  have h : evenProjection q (e (u, v)) = u := by
    change (e.symm (e (u, v))).1 = u
    rw [e.symm_apply_apply]
  rw [h, Submodule.coe_prodEquivOfIsCompl', map_add,
    involute_eq_of_mem_even u.2, involute_eq_of_mem_odd v.2]
  abel

/-- In characteristic different from two, the even algebra is the fixed
subalgebra of the grading involution. -/
theorem mem_even_iff_involute_eq (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    x ∈ even q ↔ involute x = x := by
  constructor
  · exact fun h => involute_eq_of_mem_even h
  · intro h
    have hd := evenProjection_double q x
    rw [h] at hd
    have he : (↑(evenProjection q x) : CliffordAlgebra q) = x :=
      eq_of_add_self_eq_add_self (K := F) hd
    exact he ▸ (evenProjection q x).2

omit [Invertible (2 : F)] in
private theorem isometry_involute {W : Type*} [AddCommGroup W] [Module F W]
    {q : QuadraticForm F V} {r : QuadraticForm F W} (e : q.IsometryEquiv r)
    (x : CliffordAlgebra q) :
    equivOfIsometry e (involute x) = involute (equivOfIsometry e x) := by
  let f := (equivOfIsometry e).toAlgHom
  have h : f.comp involute = involute.comp f := by
    apply CliffordAlgebra.hom_ext
    ext v
    change equivOfIsometry e (involute (ι q v)) = involute (equivOfIsometry e (ι q v))
    simp [equivOfIsometry_apply, map_apply_ι]
  exact AlgHom.congr_fun h x

/-- An isometry of forms induces an algebra equivalence of their even
Clifford algebras. -/
noncomputable def evenEquivOfIsometry {W : Type*} [AddCommGroup W] [Module F W]
    {q : QuadraticForm F V} {r : QuadraticForm F W} (e : q.IsometryEquiv r) :
    even q ≃ₐ[F] even r := by
  let f := equivOfIsometry e
  have hf (x : even q) : f x.val ∈ even r := by
    apply (mem_even_iff_involute_eq _ _).2
    rw [← isometry_involute e, involute_eq_of_mem_even x.2]
  let g := (f.toAlgHom.comp (even q).val).codRestrict (even r) hf
  apply AlgEquiv.ofBijective g
  constructor
  · intro x y h
    apply Subtype.ext
    apply f.injective
    exact congrArg Subtype.val h
  · intro y
    have hy : f.symm y.val ∈ even q := by
      apply (mem_even_iff_involute_eq _ _).2
      rw [show f.symm = equivOfIsometry e.symm from equivOfIsometry_symm e,
        ← isometry_involute e.symm, involute_eq_of_mem_even y.2]
    exact ⟨⟨f.symm y.val, hy⟩, Subtype.ext (f.apply_symm_apply _)⟩

private def evenHomScale (q r : QuadraticForm F V) (u : F) (hu : u ≠ 0)
    (hr : r = u • q) : even q →ₐ[F] even r :=
  even.lift q
    { bilin := u⁻¹ • (even.ι r).bilin
      contract := fun x => by
        change u⁻¹ • (even.ι r).bilin x x = _
        rw [(even.ι r).contract, hr]
        change u⁻¹ • algebraMap F (even (u • q)) (u * q x) =
          algebraMap F (even (u • q)) (q x)
        rw [Algebra.smul_def, ← map_mul, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
      contract_mid := fun x y z => by
        change (u⁻¹ • (even.ι r).bilin x y) * (u⁻¹ • (even.ι r).bilin y z) =
          q y • (u⁻¹ • (even.ι r).bilin x z)
        rw [smul_mul_smul_comm, (even.ι r).contract_mid, hr]
        change (u⁻¹ * u⁻¹) • ((u * q y) • (even.ι (u • q)).bilin x z) =
          q y • (u⁻¹ • (even.ι (u • q)).bilin x z)
        rw [smul_smul, smul_smul]
        congr 1
        field_simp }

omit [Invertible (2 : F)] in
private theorem evenHomScale_ι (q r : QuadraticForm F V) (u : F) (hu : u ≠ 0)
    (hr : r = u • q) (x y : V) :
    evenHomScale q r u hu hr ((even.ι q).bilin x y) = u⁻¹ • (even.ι r).bilin x y :=
  even.lift_ι _ _ _ _

omit [Invertible (2 : F)] in
private theorem evenHomScale_inverse (q r : QuadraticForm F V) (u v : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hr : r = u • q) (hq : q = v • r)
    (huv : u * v = 1) :
    (evenHomScale r q v hv hq).comp (evenHomScale q r u hu hr) = AlgHom.id F _ := by
  apply even.algHom_ext
  apply EvenHom.ext
  ext x y : 2
  change evenHomScale r q v hv hq (evenHomScale q r u hu hr ((even.ι q).bilin x y)) =
    (even.ι q).bilin x y
  rw [evenHomScale_ι, map_smul, evenHomScale_ι, smul_smul, ← mul_inv, huv, inv_one, one_smul]

/-- Multiplying a quadratic form by a nonzero scalar preserves its even
Clifford algebra. -/
noncomputable def evenEquivOfScale (q : QuadraticForm F V) (u : F) (hu : u ≠ 0) :
    even q ≃ₐ[F] even (u • q) := by
  have hq : q = u⁻¹ • (u • q) := by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
  let h := evenHomScale q (u • q) u hu rfl
  let g := evenHomScale (u • q) q u⁻¹ (inv_ne_zero hu) hq
  exact AlgEquiv.ofAlgHom h g
    (evenHomScale_inverse _ _ _ _ (inv_ne_zero hu) hu hq rfl (inv_mul_cancel₀ hu))
    (evenHomScale_inverse _ _ _ _ hu (inv_ne_zero hu) rfl hq (mul_inv_cancel₀ hu))

variable {E : Type*} [Field E] [Algebra F E] [Invertible (2 : E)]

/-- The even Clifford algebra of a scalar-extended form is the scalar
extension of its even Clifford algebra. -/
noncomputable def evenEquivBaseChange (q : QuadraticForm F V) :
    (E ⊗[F] even q) ≃ₐ[E] even (q.baseChange E) := by
  let f : E ⊗[F] even q →ₐ[E] E ⊗[F] CliffordAlgebra q :=
    Algebra.TensorProduct.map (AlgHom.id E E) (even q).val
  let σ : E ⊗[F] CliffordAlgebra q →ₗ[E] E ⊗[F] CliffordAlgebra q :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : E →ₗ[E] E) involute.toLinearMap
  let p : E ⊗[F] CliffordAlgebra q →ₗ[E] E ⊗[F] even q :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : E →ₗ[E] E) (evenProjection q)
  have hleft (z : E ⊗[F] even q) : p (f z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [f, p, evenProjection_left]
    | add x y hx hy => simp [map_add, hx, hy]
  have hfixed (z : E ⊗[F] even q) : σ (f z) = f z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      have hx : involute (x : CliffordAlgebra q) = x := involute_eq_of_mem_even x.2
      simp [f, σ, hx]
    | add x y hx hy => simp [map_add, hx, hy]
  have hdouble (z : E ⊗[F] CliffordAlgebra q) : f (p z) + f (p z) = z + σ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      simp only [f, p, σ, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.val_apply,
        AlgHom.toLinearMap_apply, ← TensorProduct.tmul_add, evenProjection_double]
    | add x y hx hy =>
      simp only [map_add] at *
      calc
        _ = (f (p x) + f (p x)) + (f (p y) + f (p y)) := by abel
        _ = _ := by rw [hx, hy]; abel
  have hcommute (x : CliffordAlgebra (q.baseChange E)) :
      toBaseChange E q (involute x) = σ (toBaseChange E q x) := by
    exact toBaseChange_involute E q x
  let g := (ofBaseChange E q).comp f
  have hg (z : E ⊗[F] even q) : g z ∈ even (q.baseChange E) := by
    apply (mem_even_iff_involute_eq _ _).2
    apply (equivBaseChange E q).injective
    change toBaseChange E q (involute (ofBaseChange E q (f z))) =
      toBaseChange E q (ofBaseChange E q (f z))
    rw [hcommute, toBaseChange_ofBaseChange, hfixed]
  let g' := g.codRestrict (even (q.baseChange E)) hg
  apply AlgEquiv.ofBijective g'
  constructor
  · intro x y h
    have he := congrArg (fun z : even (q.baseChange E) => toBaseChange E q z.val) h
    change toBaseChange E q (ofBaseChange E q (f x)) =
      toBaseChange E q (ofBaseChange E q (f y)) at he
    rw [toBaseChange_ofBaseChange, toBaseChange_ofBaseChange] at he
    simpa only [hleft] using congrArg p he
  · intro x
    let z := toBaseChange E q (x : CliffordAlgebra (q.baseChange E))
    have hz : σ z = z := by
      rw [← hcommute, involute_eq_of_mem_even x.2]
    have hd := hdouble z
    rw [hz] at hd
    have he := eq_of_add_self_eq_add_self (K := E) hd
    refine ⟨p z, Subtype.ext ?_⟩
    change ofBaseChange E q (f (p z)) = x.val
    rw [he]
    exact ofBaseChange_toBaseChange E q x.val

/-- Base change for the diagonal forms used by the reductions. -/
noncomputable def evenDiagonalEquivBaseChange {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → F) :
    (E ⊗[F] even (QuadraticMap.weightedSumSquares F a)) ≃ₐ[E]
      even (QuadraticMap.weightedSumSquares E (fun i => algebraMap F E (a i))) :=
  (evenEquivBaseChange (E := E) (QuadraticMap.weightedSumSquares F a)).trans
    (evenEquivOfIsometry (KaplanskyNineWittBaseChange.baseChangeDiagonal (E := E) a))

/-- Under an odd-degree scalar extension, an even Clifford algebra with a
central division coefficient algebra of two-power dimension retains its
matrix size and its division coefficient property. -/
theorem evenDiagonal_presentation_of_odd_degree {I D ι : Type*}
    [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    [FiniteDimensional F E]
    (a : I → F) (e : even (QuadraticMap.weightedSumSquares F a) ≃ₐ[F] Matrix ι ι D)
    (k : ℕ) (hk : Module.finrank F D = 2 ^ k) (hodd : Odd (Module.finrank F E)) :
    Nonempty (even (QuadraticMap.weightedSumSquares E (fun i => algebraMap F E (a i))) ≃ₐ[E]
      Matrix ι ι (E ⊗[F] D)) ∧
      ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  obtain ⟨⟨m⟩, h⟩ := KaplanskyNineCliffordIndex.matrix_presentation_preserved_of_odd_degree
    (E := E) e k hk hodd
  exact ⟨⟨(evenDiagonalEquivBaseChange (E := E) a).symm.trans m⟩, h⟩

/-- Under a unirational scalar extension, an even Clifford algebra presented
over a central division coefficient algebra retains the matrix size and
division coefficient property. -/
theorem evenDiagonal_presentation_of_unirational {I D ι G J : Type*}
    [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    [Field G] [Algebra F G] [Algebra (MvPolynomial J F) G]
    [IsScalarTower F (MvPolynomial J F) G] [IsFractionRing (MvPolynomial J F) G]
    (a : I → F) (e : even (QuadraticMap.weightedSumSquares F a) ≃ₐ[F] Matrix ι ι D)
    (emb : E →ₐ[F] G) :
    Nonempty (even (QuadraticMap.weightedSumSquares E (fun i => algebraMap F E (a i))) ≃ₐ[E]
      Matrix ι ι (E ⊗[F] D)) ∧
      ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  obtain ⟨⟨m⟩, h⟩ := KaplanskyNineCliffordIndex.matrix_presentation_preserved_of_unirational
    (J := J) e emb
  exact ⟨⟨(evenDiagonalEquivBaseChange (E := E) a).symm.trans m⟩, h⟩

/-- Normalize the first diagonal coefficient to minus one and remove it.
This identifies the even Clifford algebra in dimension nine with an ordinary
Clifford algebra in dimension eight. -/
noncomputable def evenNineEquivCliffordEight (a : Fin 9 → F) (ha : a 0 ≠ 0) :
    even (QuadraticMap.weightedSumSquares F a) ≃ₐ[F]
      CliffordAlgebra (QuadraticMap.weightedSumSquares F
        (fun i : Fin 8 => -((a 0)⁻¹) * a i.succ)) := by
  let u := -((a 0)⁻¹)
  have hu : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
  have hu0 : u * a 0 = -1 := by rw [show u = -((a 0)⁻¹) from rfl, neg_mul, inv_mul_cancel₀ ha]
  let q := QuadraticMap.weightedSumSquares F (fun i : Fin 8 => u * a i.succ)
  let r := QuadraticMap.weightedSumSquares F a
  let l := (LinearEquiv.prodComm F (Fin 8 → F) F).trans
    (Fin.consLinearEquiv F fun _ : Fin 9 => F)
  have hmap (t : (Fin 8 → F) × F) :
      (u • r) (l t) = CliffordAlgebra.EquivEven.Q' q t := by
    rw [CliffordAlgebra.EquivEven.Q'_apply]
    have hl : l t = Fin.cons (α := fun _ : Fin 9 => F) t.2 t.1 := rfl
    rw [hl]
    simp only [r, q, smul_apply, QuadraticMap.weightedSumSquares_apply,
      smul_eq_mul, Fin.sum_univ_succ (n := 8), Fin.cons_zero, Fin.cons_succ]
    rw [mul_add, ← mul_assoc, hu0, neg_one_mul, Finset.mul_sum]
    have hsum :
        ∑ i : Fin 8, u * (a i.succ * (t.1 i * t.1 i)) =
          ∑ i : Fin 8, u * a i.succ * (t.1 i * t.1 i) :=
      Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  let iso : (CliffordAlgebra.EquivEven.Q' q).IsometryEquiv (u • r) := ⟨l, hmap⟩
  exact (evenEquivOfScale r u hu).trans
    ((evenEquivOfIsometry iso).symm.trans (CliffordAlgebra.equivEven q).symm)

end KaplanskyNineEvenCliffordBaseChange

/- Matrix model of a Clifford algebra after adjoining a hyperbolic plane. -/

namespace KaplanskyNineHyperbolicClifford

open CliffordAlgebra QuadraticMap KaplanskyNineWittSplitting
open scoped Matrix

universe uF

variable {F : Type uF} {V : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]

private def generator (q : QuadraticForm F V) :
    V × (F × F) →ₗ[F] Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) where
  toFun x := !![ι q x.1, algebraMap F (CliffordAlgebra q) x.2.1;
    algebraMap F (CliffordAlgebra q) x.2.2, -(ι q x.1)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [neg_add_rev, add_comm]
  map_smul' a x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def, map_mul]

omit [Invertible (2 : F)] in
private theorem generator_square (q : QuadraticForm F V) (x : V × (F × F)) :
    generator q x * generator q x =
      algebraMap F (Matrix (Fin 2) (Fin 2) (CliffordAlgebra q)) ((q.prod (hyperbolicPlane F)) x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply,
      ι_sq_scalar, hyperbolicPlane_apply, map_add, map_mul, mul_comm x.2.1 x.2.2]
  · exact Algebra.commutes _ _
  · rw [Algebra.commutes x.2.1 (ι q x.1)]
    simp
  · rw [Algebra.commutes x.2.2 (ι q x.1)]
    simp
  · exact add_comm _ _

private def matrixRep (q : QuadraticForm F V) :
    CliffordAlgebra (q.prod (hyperbolicPlane F)) →ₐ[F]
      Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) :=
  CliffordAlgebra.lift _ ⟨generator q, generator_square q⟩

omit [Invertible (2 : F)] in
private theorem matrixRep_ι (q : QuadraticForm F V) (x : V × (F × F)) :
    matrixRep q (ι (q.prod (hyperbolicPlane F)) x) = generator q x :=
  CliffordAlgebra.lift_ι_apply _ _ x

private def gradedDiagonal (q : QuadraticForm F V) :
    CliffordAlgebra q →ₐ[F] Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) :=
  (Matrix.diagonalAlgHom F).comp (AlgHom.pi
    (fun i : Fin 2 => if i = 0 then AlgHom.id F _ else involute))

omit [Invertible (2 : F)] in
private theorem gradedDiagonal_in_range (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    gradedDiagonal q x ∈ (matrixRep q).range := by
  let f := CliffordAlgebra.map (QuadraticMap.Isometry.inl q (hyperbolicPlane F))
  have h : (matrixRep q).comp f = gradedDiagonal q := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change matrixRep q (f (ι q v)) = gradedDiagonal q (ι q v)
    rw [show f (ι q v) = ι (q.prod (hyperbolicPlane F)) (v, 0) from map_apply_ι _ _,
      matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, gradedDiagonal]
  exact ⟨f x, AlgHom.congr_fun h x⟩

omit [Invertible (2 : F)] in
private theorem offDiagonal_in_range (q : QuadraticForm F V) :
    Matrix.single (0 : Fin 2) 1 1 ∈ (matrixRep q).range ∧
      Matrix.single (1 : Fin 2) 0 (1 : CliffordAlgebra q) ∈ (matrixRep q).range := by
  constructor
  · refine ⟨ι (q.prod (hyperbolicPlane F)) (0, (1, 0)), ?_⟩
    change matrixRep q (ι (q.prod (hyperbolicPlane F)) _) = _
    rw [matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, Matrix.single]
  · refine ⟨ι (q.prod (hyperbolicPlane F)) (0, (0, 1)), ?_⟩
    change matrixRep q (ι (q.prod (hyperbolicPlane F)) _) = _
    rw [matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, Matrix.single]

omit [Invertible (2 : F)] in
private theorem matrixRep_surjective (q : QuadraticForm F V) :
    Function.Surjective (matrixRep q) := by
  let S := (matrixRep q).range
  obtain ⟨h01, h10⟩ := offDiagonal_in_range q
  have h00 : Matrix.single (0 : Fin 2) 0 (1 : CliffordAlgebra q) ∈ S := by
    have h := S.mul_mem h01 h10
    simpa only [Matrix.single_mul_single_same, one_mul] using h
  have hsingle (i j : Fin 2) (x : CliffordAlgebra q) : Matrix.single i j x ∈ S := by
    have hx : Matrix.single (0 : Fin 2) 0 x ∈ S := by
      have h := S.mul_mem (gradedDiagonal_in_range q x) h00
      convert h using 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gradedDiagonal, Matrix.single, Matrix.diagonal_apply, Matrix.mul_apply]
    have h01x : Matrix.single (0 : Fin 2) 1 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, mul_one] using S.mul_mem hx h01
    have h10x : Matrix.single (1 : Fin 2) 0 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, one_mul] using S.mul_mem h10 hx
    have h11x : Matrix.single (1 : Fin 2) 1 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, one_mul] using S.mul_mem h10 h01x
    fin_cases i <;> fin_cases j
    · exact hx
    · exact h01x
    · exact h10x
    · exact h11x
  intro A
  show A ∈ S
  rw [Matrix.matrix_eq_sum_single A]
  exact sum_mem fun i _ => sum_mem fun j _ => hsingle i j (A i j)

private noncomputable def cliffordBasis (q : QuadraticForm F V) [FiniteDimensional F V] :
    Module.Basis (Finset (Fin (Module.finrank F V))) F (CliffordAlgebra q) :=
  (Module.finBasis F V).ExteriorAlgebra.map (CliffordAlgebra.equivExterior q).symm

theorem finrank_clifford (q : QuadraticForm F V) [FiniteDimensional F V] :
    Module.finrank F (CliffordAlgebra q) = 2 ^ Module.finrank F V := by
  rw [Module.finrank_eq_card_basis (cliffordBasis q), Fintype.card_finset, Fintype.card_fin]

/-- Adjoining a hyperbolic plane gives two-by-two matrices over the original Clifford algebra. -/
noncomputable def hyperbolicPlaneEquiv (q : QuadraticForm F V) [FiniteDimensional F V] :
    CliffordAlgebra (q.prod (hyperbolicPlane F)) ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) := by
  letI : FiniteDimensional F (CliffordAlgebra q) := Module.Finite.of_basis (cliffordBasis q)
  letI : FiniteDimensional F (CliffordAlgebra (q.prod (hyperbolicPlane F))) :=
    Module.Finite.of_basis (cliffordBasis (q.prod (hyperbolicPlane F)))
  have hrank : Module.finrank F (CliffordAlgebra (q.prod (hyperbolicPlane F))) =
      Module.finrank F (Matrix (Fin 2) (Fin 2) (CliffordAlgebra q)) := by
    rw [finrank_clifford, Module.finrank_matrix, finrank_clifford, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self, Fintype.card_fin, pow_add]
    ring
  have hsurj := matrixRep_surjective q
  exact AlgEquiv.ofBijective (matrixRep q)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (matrixRep q).toLinearMap) hrank).mpr hsurj, hsurj⟩

private noncomputable def emptyHyperbolicEquiv :
    (hyperbolicSum F 0).IsometryEquiv (0 : QuadraticForm F Unit) where
  toLinearEquiv :=
    { toFun := fun _ => ()
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_smul' := fun _ _ => Subsingleton.elim _ _ }
  map_app' t := by simp [hyperbolicSum, QuadraticMap.pi_apply]

private noncomputable def appendHyperbolic (n : ℕ) :
    ((hyperbolicSum F n).prod (hyperbolicPlane F)).IsometryEquiv (hyperbolicSum F (n + 1)) where
  toLinearEquiv := (LinearEquiv.prodComm F _ _).trans
    (Fin.consLinearEquiv F fun _ : Fin (n + 1) => F × F)
  map_app' t := by
    simp [hyperbolicSum, QuadraticMap.pi_apply, Fin.sum_univ_succ, add_comm]

/-- The Clifford algebra of a split form of dimension `2 * n` is a matrix
algebra of degree `2 ^ n` over the ground field. -/
noncomputable def hyperbolicSumEquiv (n : ℕ) :
    CliffordAlgebra (hyperbolicSum F n) ≃ₐ[F] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) F := by
  induction n with
  | zero =>
    let f := Algebra.ofId F (Matrix (Fin 1) (Fin 1) F)
    have hf : Function.Bijective f := by
      refine ⟨fun a b h => ?_, fun M => ⟨M 0 0, ?_⟩⟩
      · have h' := congrArg (fun M : Matrix (Fin 1) (Fin 1) F => M 0 0) h
        simpa [f, Matrix.algebraMap_matrix_apply] using h'
      · ext i j
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain rfl : j = 0 := Subsingleton.elim _ _
        simp [f, Matrix.algebraMap_matrix_apply]
    exact (CliffordAlgebra.equivOfIsometry emptyHyperbolicEquiv).trans
      (CliffordAlgebraRing.equiv.trans (AlgEquiv.ofBijective f hf))
  | succ n ih =>
    let e : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
      finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))
    exact (CliffordAlgebra.equivOfIsometry (appendHyperbolic n).symm).trans
      ((hyperbolicPlaneEquiv (hyperbolicSum F n)).trans
        (ih.mapMatrix.trans ((Matrix.compAlgEquiv _ _ _ _).trans
          (Matrix.reindexAlgEquiv F F e))))

theorem hyperbolicSum_nondegenerate (n : ℕ) : (hyperbolicSum F n).Nondegenerate := by
  apply nondegenerate_polar_iff.mp
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (fun x y => (polar_comm (hyperbolicSum F n) y x).trans)).mpr
  intro x hx
  funext i
  have hfirst := hx (Pi.single i (0, 1))
  have hsecond := hx (Pi.single i (1, 0))
  have hp (y : F × F) : polar (hyperbolicSum F n) x (Pi.single i y) =
      polar (hyperbolicPlane F) (x i) y := by
    rw [hyperbolicSum, QuadraticMap.Ring.polar_pi, Finset.sum_eq_single i, Pi.single_eq_same]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rw [polarBilin_apply_apply, hp] at hfirst hsecond
  have h₁ : (x i).1 = 0 := by
    simpa [polar, hyperbolicPlane_apply, mul_add] using hfirst
  have h₂ : (x i).2 = 0 := by
    simpa [polar, hyperbolicPlane_apply, add_mul] using hsecond
  exact Prod.ext h₁ h₂

universe v

theorem clifford_split_of_isAlgClosed {K W : Type v} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (q : QuadraticForm K W) (hq : q.Nondegenerate) (n : ℕ)
    (hd : Module.finrank K W = 2 * n) :
    Nonempty (CliffordAlgebra q ≃ₐ[K] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K) := by
  have hs : Module.finrank K (Fin n → K × K) = 2 * n := by
    rw [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self]
    simp [Nat.mul_comm]
  obtain ⟨e⟩ := q.equivalent_weightedSumSquares_of_isAlgClosed
    (nondegenerate_associated_iff.mpr hq).1
  obtain ⟨f⟩ := (hyperbolicSum K n).equivalent_weightedSumSquares_of_isAlgClosed
    (nondegenerate_associated_iff.mpr (hyperbolicSum_nondegenerate n)).1
  rw [hd] at e
  rw [hs] at f
  exact ⟨(CliffordAlgebra.equivOfIsometry (e.trans f.symm)).trans (hyperbolicSumEquiv n)⟩

section Descent

open scoped TensorProduct
open TensorProduct

universe u

variable {K E : Type*} {A : Type u} [Field K] [Field E] [Ring A] [Algebra K E] [Algebra K A]

private theorem isSimpleRing_of_baseChange [Nontrivial A] [IsSimpleRing (E ⊗[K] A)] :
    IsSimpleRing A := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_right.mpr fun hI => ?_
  have inj (B : Type u) [Ring B] [Algebra K B] :
      Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[K] E ⊗[K] B) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K E).injective
  let f : A →ₐ[K] I.ringCon.Quotient := I.ringCon.mkₐ (α := K)
  let g := Algebra.TensorProduct.map (AlgHom.id E E) f
  have : Nontrivial I.ringCon.Quotient := by
    refine ⟨⟨f 1, f 0, fun h => hI (I.one_mem_iff.mp ?_)⟩⟩
    let _ := I.ringCon.toSetoid
    change Quotient.mk' (1 : A) = Quotient.mk' 0 at h
    exact (I.mem_iff 1).mpr (Quotient.eq'.mp h)
  have := (inj I.ringCon.Quotient).nontrivial
  have hg : Function.Injective g := g.toRingHom.injective
  rw [← I.ker_ringCon_mk']
  apply (TwoSidedIdeal.ker_eq_bot f.toRingHom).mpr
  intro x y h
  change f x = f y at h
  apply inj A
  apply hg
  change g (1 ⊗ₜ[K] x) = g (1 ⊗ₜ[K] y)
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, h]

private theorem isCentral_of_baseChange [Algebra.IsCentral E (E ⊗[K] A)] :
    Algebra.IsCentral K A := by
  constructor
  intro x hx
  let i : A →ₐ[K] E ⊗[K] A := Algebra.TensorProduct.includeRight
  have hi : i x ∈ Subalgebra.center K (E ⊗[K] A) :=
    Algebra.TensorProduct.includeRight_map_center_le K E A
      (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩)
  have hi' : i x ∈ Subalgebra.center E (E ⊗[K] A) := by
    simpa only [Subalgebra.mem_center_iff] using hi
  obtain ⟨e, he⟩ := Algebra.IsCentral.out (K := E) (D := E ⊗[K] A) hi'
  obtain ⟨r, hr⟩ := ((Algebra.ofId K E).toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K E).injective)
  have hr1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  let s := (TensorProduct.lid K A).toLinearMap.comp (TensorProduct.map r (LinearMap.id (R := K)))
  have h := congrArg s he
  change s (e ⊗ₜ[K] (1 : A)) = s ((1 : E) ⊗ₜ[K] x) at h
  have h' : r e • (1 : A) = x := by
    simpa [s, TensorProduct.map_tmul, hr1] using h
  exact ⟨r e, (Algebra.algebraMap_eq_smul_one _).trans h'⟩

end Descent

section Diagonal

open scoped TensorProduct

private theorem diagonal_nondegenerate {I : Type*} [Fintype I] (a : I → F)
    (ha : ∀ i, a i ≠ 0) : (weightedSumSquares F a).Nondegenerate := by
  classical
  apply nondegenerate_polar_iff.mp
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (fun x y => (polar_comm (weightedSumSquares F a) y x).trans)).mpr
  intro x hx
  funext i
  have h := hx (Pi.single i 1)
  rw [polarBilin_apply_apply] at h
  have he : polar (weightedSumSquares F a) x (Pi.single i 1) = 2 * a i * x i := by
    simp only [polar, weightedSumSquares_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (Invertible.ne_zero _) (ha i))

/-- A nondegenerate diagonal form of even dimension has a central simple
Clifford algebra. -/
theorem diagonal_clifford_central_simple (n : ℕ) (a : Fin (2 * n) → F)
    (ha : ∀ i, a i ≠ 0) :
    Algebra.IsCentral F (CliffordAlgebra (weightedSumSquares F a)) ∧
      IsSimpleRing (CliffordAlgebra (weightedSumSquares F a)) := by
  let E := AlgebraicClosure F
  have htwo : (2 : E) ≠ 0 := by
    intro h
    have h' : algebraMap F E (2 : F) = algebraMap F E 0 := by
      simpa only [map_ofNat, map_zero] using h
    exact Invertible.ne_zero (2 : F) ((algebraMap F E).injective h')
  let _ := invertibleOfNonzero htwo
  let q := weightedSumSquares F a
  let b := fun i => algebraMap F E (a i)
  let qE := weightedSumSquares E b
  have hb : ∀ i, b i ≠ 0 := by
    intro i h
    apply ha i
    apply (algebraMap F E).injective
    simpa only [b, map_zero] using h
  have hd : Module.finrank E (Fin (2 * n) → E) = 2 * n := by simp
  obtain ⟨e⟩ := clifford_split_of_isAlgClosed qE (diagonal_nondegenerate b hb) n hd
  let e' := (CliffordAlgebra.equivBaseChange E q).symm.trans
    ((CliffordAlgebra.equivOfIsometry
      (KaplanskyNineWittBaseChange.baseChangeDiagonal (E := E) a)).trans e)
  have : Nonempty (Fin (2 ^ n)) := ⟨⟨0, pow_pos (by decide) n⟩⟩
  have : IsSimpleRing (E ⊗[F] CliffordAlgebra q) :=
    IsSimpleRing.of_ringEquiv e'.symm.toRingEquiv inferInstance
  have : Algebra.IsCentral E (E ⊗[F] CliffordAlgebra q) :=
    Algebra.IsCentral.of_algEquiv E _ _ e'.symm
  exact ⟨isCentral_of_baseChange (E := E), isSimpleRing_of_baseChange (K := F) (E := E)⟩

end Diagonal

/-- The even Clifford algebra of a nondegenerate diagonal nine-dimensional
form is central simple. -/
theorem even_nine_central_simple (a : Fin 9 → F) (ha : ∀ i, a i ≠ 0) :
    Algebra.IsCentral F (even (weightedSumSquares F a)) ∧
      IsSimpleRing (even (weightedSumSquares F a)) := by
  let b : Fin 8 → F := fun i => -((a 0)⁻¹) * a i.succ
  have hb (i : Fin 8) : b i ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (ha 0))) (ha i.succ)
  obtain ⟨hc, hs⟩ := diagonal_clifford_central_simple 4 b hb
  let e := KaplanskyNineEvenCliffordBaseChange.evenNineEquivCliffordEight a (ha 0)
  exact ⟨Algebra.IsCentral.of_algEquiv F _ _ e.symm,
    IsSimpleRing.of_ringEquiv e.symm.toRingEquiv hs⟩

theorem even_nine_finrank (a : Fin 9 → F) (ha : a 0 ≠ 0) :
    Module.finrank F (even (weightedSumSquares F a)) = 256 := by
  let e := KaplanskyNineEvenCliffordBaseChange.evenNineEquivCliffordEight a ha
  rw [e.toLinearEquiv.finrank_eq, finrank_clifford]
  norm_num [Module.finrank_pi_fintype]

theorem even_nine_division_presentation (a : Fin 9 → F) (ha : ∀ i, a i ≠ 0) :
    ∃ (m : ℕ) (_ : NeZero m) (D : Type uF) (_ : DivisionRing D) (_ : Algebra F D)
      (_ : FiniteDimensional F D), Algebra.IsCentral F D ∧
        Nonempty (even (weightedSumSquares F a) ≃ₐ[F] Matrix (Fin m) (Fin m) D) ∧
        m * m * Module.finrank F D = 256 := by
  let A := even (weightedSumSquares F a)
  let e₈ := KaplanskyNineEvenCliffordBaseChange.evenNineEquivCliffordEight a (ha 0)
  have : FiniteDimensional F A := .of_basis ((cliffordBasis _).map e₈.symm.toLinearEquiv)
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  obtain ⟨hc, hs⟩ := even_nine_central_simple a ha
  obtain ⟨m, hm, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  refine ⟨m, hm, D, inferInstance, inferInstance, inferInstance, ?_, ⟨e⟩, ?_⟩
  · have hc' : Algebra.IsCentral F (Matrix (Fin m) (Fin m) D) :=
      Algebra.IsCentral.of_algEquiv F _ _ e
    constructor
    intro d hd
    have hmem : Matrix.scalarAlgHom (Fin m) F d ∈ Subalgebra.center F (Matrix (Fin m) (Fin m) D) := by
      rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
      exact Subalgebra.mem_map.mpr ⟨d, hd, rfl⟩
    obtain ⟨c, h⟩ := hc'.out hmem
    have hh := congrArg (fun M : Matrix (Fin m) (Fin m) D => M 0 0) h
    exact ⟨c, by simpa [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply] using hh⟩
  · have h := e.toLinearEquiv.finrank_eq
    rw [even_nine_finrank a (ha 0), Module.finrank_matrix, Fintype.card_fin] at h
    exact h.symm

end KaplanskyNineHyperbolicClifford

/- The connection between the degree-two division-algebra obstruction and
the explicit quaternion matrix obstruction in the (u=9) reduction. -/

namespace KaplanskyNineQuaternionObstruction

open CliffordAlgebra QuadraticMap KaplanskyNineHyperbolicClifford
open scoped Matrix

variable {F A : Type*} [Field F] [Invertible (2 : F)] [Ring A] [Algebra F A]

private def binaryForm (p q : F) : QuadraticForm F (Fin 2 → F) :=
  weightedSumSquares F ![p, q]

private def binaryRep (p q : F) (x y : A)
    (hx : x * x = algebraMap F A p) (hy : y * y = algebraMap F A q)
    (hxy : y * x = -(x * y)) : CliffordAlgebra (binaryForm p q) →ₐ[F] A := by
  let f : (Fin 2 → F) →ₗ[F] A :=
    (LinearMap.toSpanSingleton F A x).comp (LinearMap.proj 0) +
      (LinearMap.toSpanSingleton F A y).comp (LinearMap.proj 1)
  refine CliffordAlgebra.lift _ ⟨f, fun v => ?_⟩
  change (v 0 • x + v 1 • y) * (v 0 • x + v 1 • y) = _
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_smul_comm, hx, hy, hxy, smul_neg]
  simp only [mul_comm (v 1) (v 0), add_assoc, add_neg_cancel_left]
  unfold binaryForm
  simp only [weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, map_add, Algebra.smul_def]
  simp only [← map_mul, mul_comm p, mul_comm q]

private noncomputable def binaryEquiv [Nontrivial A] [FiniteDimensional F A]
    (p q : F) (hp : p ≠ 0) (hq : q ≠ 0)
    (x y : A) (hx : x * x = algebraMap F A p) (hy : y * y = algebraMap F A q)
    (hxy : y * x = -(x * y)) (hrank : Module.finrank F A = 4) :
    CliffordAlgebra (binaryForm p q) ≃ₐ[F] A := by
  have hweights : ∀ i : Fin 2, (![p, q] : Fin 2 → F) i ≠ 0 := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
  have hSimple : IsSimpleRing (CliffordAlgebra (binaryForm p q)) :=
    (diagonal_clifford_central_simple 1 ![p, q] hweights).2
  let f := binaryRep p q x y hx hy hxy
  have hinj : Function.Injective f := f.toRingHom.injective
  have hdim : Module.finrank F (CliffordAlgebra (binaryForm p q)) = 4 := by
    rw [finrank_clifford]
    norm_num [Module.finrank_pi_fintype]
  have : FiniteDimensional F (CliffordAlgebra (binaryForm p q)) :=
    FiniteDimensional.of_finrank_pos (by omega)
  exact AlgEquiv.ofBijective f ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) (hdim.trans hrank.symm)).mp hinj⟩

/-- The binary Clifford algebra is the quaternion algebra with the same
two generator squares. -/
private noncomputable def binaryEquivQuaternion (p q : F) (hp : p ≠ 0) (hq : q ≠ 0) :
    CliffordAlgebra (binaryForm p q) ≃ₐ[F] QuaternionAlgebra F p 0 q := by
  let x : QuaternionAlgebra F p 0 q := ⟨0, 1, 0, 0⟩
  let y : QuaternionAlgebra F p 0 q := ⟨0, 0, 1, 0⟩
  refine binaryEquiv p q hp hq x y ?_ ?_ ?_ (QuaternionAlgebra.finrank_eq_four _ _ _)
  · ext <;> simp [x]
  · ext <;> simp [y]
  · ext <;> simp [x, y]

/-- A quaternion algebra with parameters (1,1) is split. -/
noncomputable def splitQuaternion :
    QuaternionAlgebra F 1 0 1 ≃ₐ[F] Matrix (Fin 2) (Fin 2) F := by
  let x : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, -1]
  let y : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]
  have hrank : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
    simp [Module.finrank_matrix]
  refine (binaryEquivQuaternion 1 1 one_ne_zero one_ne_zero).symm.trans
    (binaryEquiv 1 1 one_ne_zero one_ne_zero x y ?_ ?_ ?_ hrank)
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x, y, Matrix.mul_apply, Matrix.algebraMap_matrix_apply, Fin.sum_univ_two]

section Division

variable {D : Type*} [DivisionRing D] [Algebra F D] [FiniteDimensional F D]

omit [Invertible (2 : F)] in
/-- The field generated by a noncentral element of a four-dimensional
division algebra is quadratic. In particular, the element satisfies a
monic quadratic equation over the ground field. -/
private theorem quadratic_relation (hD : Module.finrank F D = 4) (x : D)
    (hx : x ∉ Subalgebra.center F D) :
    ∃ a b : F, x * x = algebraMap F D a + b • x := by
  classical
  let B := Algebra.adjoin F ({x} : Set D)
  let xB : B := ⟨x, Algebra.self_mem_adjoin_singleton F x⟩
  have hBtop : B.toSubmodule ≠ ⊤ := by
    intro h
    apply hx
    rw [Subalgebra.mem_center_iff]
    intro y
    have hy : y ∈ B := by
      change y ∈ B.toSubmodule
      simp [h]
    exact congrArg Subtype.val (mul_comm (⟨y, hy⟩ : B) xB)
  have hlt : Module.finrank F B < 4 := hD ▸ Submodule.finrank_lt hBtop
  have hBneq : Module.finrank F B ≠ 1 := by
    intro h
    have he := (Subalgebra.finrank_eq_one_iff.mp h : B = ⊥)
    have hx' : x ∈ (⊥ : Subalgebra F D) := he ▸ xB.property
    change x ∈ Set.range (algebraMap F D) at hx'
    obtain ⟨a, rfl⟩ := hx'
    exact hx (Subalgebra.algebraMap_mem _ a)
  let _ : DivisionRing B := (fieldOfFiniteDimensional F B).toDivisionRing
  let _ : Module B D := Module.compHom D B.val.toRingHom
  have hTower : IsScalarTower F B D := IsScalarTower.of_algebraMap_smul fun a d => by
    change algebraMap F D a * d = a • d
    exact (Algebra.smul_def a d).symm
  have hdvd := @Module.finrank_dvd_finrank_right F B D _ _ _ _ _ _ hTower _ _ _ _
  rw [hD] at hdvd
  have h2 : Module.finrank F B = 2 := by
    have hpos : 0 < Module.finrank F B := Module.finrank_pos
    interval_cases (Module.finrank F B) <;> simp_all
  let v : Fin 2 → B := ![xB, 1]
  have hv : LinearIndependent F v := by
    rw [linearIndependent_fin2]
    refine ⟨one_ne_zero, fun a h => ?_⟩
    have he : algebraMap F D a = x := by
      simpa [v, xB, Algebra.smul_def] using congrArg Subtype.val h
    exact hx (he ▸ Subalgebra.algebraMap_mem _ a)
  have hrange : Set.range v = {xB, 1} := by
    ext z
    simp [v, or_comm]
  have hspan := hv.span_eq_top_of_card_eq_finrank (Fintype.card_fin 2 |>.trans h2.symm)
  rw [hrange] at hspan
  have hmem : xB * xB ∈ Submodule.span F ({xB, 1} : Set B) := by simp [hspan]
  obtain ⟨b, a, h⟩ := Submodule.mem_span_pair.mp hmem
  refine ⟨a, b, ?_⟩
  have h' := congrArg Subtype.val h
  simpa [xB, Algebra.smul_def, add_comm] using h'.symm

theorem quaternion_of_finrank_four [Algebra.IsCentral F D] (hD : Module.finrank F D = 4) :
    ∃ p q : F, p ≠ 0 ∧ q ≠ 0 ∧ Nonempty (D ≃ₐ[F] QuaternionAlgebra F p 0 q) := by
  classical
  have hex : ∃ u z : D, u * z ≠ z * u := by
    by_contra! hc
    have hs : Function.Surjective (algebraMap F D) := fun d =>
      Algebra.IsCentral.out (K := F) (D := D) (Subalgebra.mem_center_iff.mpr (hc · d))
    have hd := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap F D).injective, hs⟩
    omega
  obtain ⟨u, z, huz⟩ := hex
  have hu : u ∉ Subalgebra.center F D := fun h => huz ((Subalgebra.mem_center_iff.mp h z).symm)
  obtain ⟨a, b, hab⟩ := quadratic_relation hD u hu
  let r := b / 2
  let s := algebraMap F D r
  let x := u - s
  let p := a + r * r
  have hb : r + r = b := by
    dsimp [r]
    rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ (Invertible.ne_zero (2 : F))]
  have hs (d : D) : s * d = d * s := Algebra.commutes r d
  have hxp : x * x = algebraMap F D p := by
    have hbs : (s + s) * u = b • u := by
      rw [← map_add (algebraMap F D), hb, Algebra.smul_def]
    calc
      x * x = u * u - (s + s) * u + s * s := by
        dsimp [x]
        rw [sub_mul, mul_sub, mul_sub, ← hs u, add_mul]
        abel
      _ = algebraMap F D p := by rw [hab, hbs, add_sub_cancel_right]; simp [p, s]
  have hxz : x * z ≠ z * x := by
    intro h
    apply huz
    simpa [x, sub_mul, mul_sub, hs z] using h
  have hx0 : x ≠ 0 := fun h => hxz (by simp [h])
  have hp : p ≠ 0 := fun h => mul_ne_zero hx0 hx0 (by simpa [h] using hxp)
  let y := x * z - z * x
  have hy0 : y ≠ 0 := sub_ne_zero.mpr hxz
  have hxy : y * x = -(x * y) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      y * x + x * y = (x * x) * z - z * (x * x) := by dsimp [y]; noncomm_ring
      _ = 0 := by rw [hxp, Algebra.commutes, sub_self]
  have hy : y ∉ Subalgebra.center F D := by
    intro h
    have hz : x * y = -(x * y) := (Subalgebra.mem_center_iff.mp h x).trans hxy
    have hz' : (2 : F) • (x * y) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hz
    exact mul_ne_zero hx0 hy0 ((smul_eq_zero.mp hz').resolve_left (Invertible.ne_zero _))
  obtain ⟨c, d, hcd⟩ := quadratic_relation hD y hy
  have hcomm : (y * y) * x = x * (y * y) := by
    calc
      (y * y) * x = y * (y * x) := mul_assoc _ _ _
      _ = -(y * x) * y := by
        conv_lhs => rw [hxy, mul_neg, ← mul_assoc]
        rw [neg_mul]
      _ = x * (y * y) := by rw [hxy, neg_neg, mul_assoc]
  have hd : d = 0 := by
    rw [hcd, add_mul, mul_add, Algebra.commutes c x, add_right_inj,
      smul_mul_assoc, mul_smul_comm, hxy, smul_neg] at hcomm
    have hz : (2 : F) • (d • (x * y)) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hcomm.symm
    have hzero := (smul_eq_zero.mp hz).resolve_left (Invertible.ne_zero _)
    exact (smul_eq_zero.mp hzero).resolve_right (mul_ne_zero hx0 hy0)
  have hyc : y * y = algebraMap F D c := by simpa [hd] using hcd
  have hc : c ≠ 0 := fun h => mul_ne_zero hy0 hy0 (by simpa [h] using hyc)
  exact ⟨p, c, hp, hc, ⟨(binaryEquiv p c hp hc x y hxp hyc hxy hD).symm.trans
    (binaryEquivQuaternion p c hp hc)⟩⟩

end Division

/-- In dimension 256, a division-algebra presentation with matrix size at
least eight yields a quaternion matrix presentation, including the split case. -/
theorem quaternion_presentation_of_large_matrix {D : Type*} [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] {m : ℕ}
    (e : A ≃ₐ[F] Matrix (Fin m) (Fin m) D)
    (h : m * m * Module.finrank F D = 256) (hm : 8 ≤ m) :
    ∃ p q : F, p ≠ 0 ∧ q ≠ 0 ∧
      Nonempty (A ≃ₐ[F] Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q)) := by
  have hsq : m * m ≤ 256 := Nat.le_of_dvd (by decide) ⟨_, h.symm⟩
  have hle : m ≤ 16 := by nlinarith
  have hdiv : m ∣ 256 := ⟨m * Module.finrank F D, by rw [← mul_assoc, h]⟩
  have hsize : m = 8 ∨ m = 16 := by
    interval_cases m <;> norm_num at hdiv <;> omega
  rcases hsize with rfl | rfl
  · have hdim : Module.finrank F D = 4 := by omega
    obtain ⟨p, q, hp, hq, ⟨f⟩⟩ := quaternion_of_finrank_four hdim
    exact ⟨p, q, hp, hq, ⟨e.trans f.mapMatrix⟩⟩
  · have hdim : Module.finrank F D = 1 := by omega
    let f := AlgEquiv.ofBijective (Algebra.ofId F D)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdim)
    let g : Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F 1 0 1) ≃ₐ[F]
        Matrix (Fin 16) (Fin 16) F :=
      splitQuaternion.mapMatrix.trans ((Matrix.compAlgEquiv _ _ _ _).trans
        (Matrix.reindexAlgEquiv F F finProdFinEquiv))
    exact ⟨1, 1, one_ne_zero, one_ne_zero, ⟨e.trans (f.symm.mapMatrix.trans g.symm)⟩⟩

/-- The explicit quaternion obstruction implies that the division algebra in
any Wedderburn presentation of the even Clifford algebra has dimension at least 16. -/
theorem even_nine_division_finrank_ge_sixteen (a : Fin 9 → F) (ha : a 0 ≠ 0)
    (hcl : ∀ p q : F, p ≠ 0 → q ≠ 0 →
      IsEmpty (even (weightedSumSquares F a) ≃ₐ[F]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q)))
    {D : Type*} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    {m : ℕ} (e : even (weightedSumSquares F a) ≃ₐ[F] Matrix (Fin m) (Fin m) D) :
    16 ≤ Module.finrank F D := by
  have he := e.toLinearEquiv.finrank_eq
  rw [even_nine_finrank a ha, Module.finrank_matrix, Fintype.card_fin] at he
  have hlt : m < 8 := by
    by_contra! hm
    obtain ⟨p, q, hp, hq, ⟨f⟩⟩ := quaternion_presentation_of_large_matrix e he.symm hm
    exact (hcl p q hp hq).false f
  have hdiv : m ∣ 256 := ⟨m * Module.finrank F D, by rw [← mul_assoc, ← he]⟩
  interval_cases m <;> norm_num at hdiv <;> norm_num at he <;> omega

section MatrixSize

variable {D I J : Type*} [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]

private def columnMatrix (k : I) : (I → D) →ₗ[F] Matrix I I D where
  toFun v := Matrix.of (fun i j => if j = k then v i else 0)
  map_add' x y := by ext i j; by_cases h : j = k <;> simp [h]
  map_smul' r x := by ext i j; by_cases h : j = k <;> simp [h]

omit [Invertible (2 : F)] [FiniteDimensional F D] in
/-- A faithful matrix representation contains a copy of the natural
column module over the source division algebra. -/
private theorem exists_column_intertwiner
    (f : Matrix I I D →ₐ[F] Matrix J J A) (hf : Function.Injective f) :
    ∃ g : (I → D) →ₗ[F] (J → A), Function.Injective g ∧
      ∀ M v, g (M *ᵥ v) = f M *ᵥ g v := by
  classical
  let k : I := Classical.choice inferInstance
  let P := Matrix.single k k (1 : D)
  have hp : f P ≠ 0 := by
    intro h
    have h' : P = 0 := hf (h.trans f.map_zero.symm)
    have := congrArg (fun M : Matrix I I D => M k k) h'
    simp [P] at this
  obtain ⟨j, hj⟩ : ∃ j : J, f P *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra! h
    apply hp
    ext i j
    have he := congrFun (h j) i
    simpa [Matrix.col] using he
  let w : J → A := Pi.single j 1
  let col := columnMatrix (F := F) (D := D) k
  let g := ((Matrix.mulVecBilin F F).flip w).comp (f.toLinearMap.comp col)
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change f (col v) *ᵥ w = 0 at hv
    funext i
    by_contra hi
    change v i ≠ 0 at hi
    let M := Matrix.single k i (v i)⁻¹
    have hm : M * col v = P := by
      ext a b
      by_cases ha : a = k
      · subst a
        rw [Matrix.single_mul_apply_same]
        by_cases hb : b = k
        · simp [col, columnMatrix, P, hb, Matrix.single, hi]
        · simp [col, columnMatrix, P, hb, Matrix.single, Ne.symm hb]
      · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha]
        simp [P, Matrix.single, Ne.symm ha]
    have hz := congrArg (fun v => f M *ᵥ v) hv
    rw [Matrix.mulVec_mulVec, ← map_mul, hm, Matrix.mulVec_zero] at hz
    exact hj hz
  refine ⟨g, hg, fun M v => ?_⟩
  change f (col (M *ᵥ v)) *ᵥ w = f M *ᵥ (f (col v) *ᵥ w)
  rw [Matrix.mulVec_mulVec, ← map_mul]
  congr 2
  ext i j
  by_cases hj : j = k
  · simp [col, columnMatrix, hj, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [col, columnMatrix, hj, Matrix.mul_apply]

omit [Invertible (2 : F)] in
/-- The natural column module of a faithful representation gives a
lower bound on the target column dimension. -/
theorem columns_finrank_le_of_matrix_embedding [FiniteDimensional F A]
    (f : Matrix I I D →ₐ[F] Matrix J J A) (hf : Function.Injective f) :
    Fintype.card I * Module.finrank F D ≤ Fintype.card J * Module.finrank F A := by
  obtain ⟨g, hg, _⟩ := exists_column_intertwiner f hf
  have h := LinearMap.finrank_le_finrank_of_injective hg
  simpa [Module.finrank_pi_fintype] using h

omit [Invertible (2 : F)] in
/-- For a faithful matrix representation of equal column dimensions, a square
root of a ground-field scalar in the target coefficient ring gives a square
root of the same scalar in the source division algebra. -/
theorem square_root_of_matrix_embedding_equal_dim [FiniteDimensional F A]
    (f : Matrix I I D →ₐ[F] Matrix J J A) (hf : Function.Injective f)
    (hd : Fintype.card I * Module.finrank F D = Fintype.card J * Module.finrank F A)
    (δ : F) (r : A) (hr : r * r = algebraMap F A δ) :
    ∃ s : D, s * s = algebraMap F D δ := by
  classical
  obtain ⟨g, hg, hcomm⟩ := exists_column_intertwiner f hf
  have hdim : Module.finrank F (I → D) = Module.finrank F (J → A) := by
    simpa [Module.finrank_pi_fintype] using hd
  let e := LinearEquiv.ofBijective g
    ⟨hg, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g) hdim).mp hg⟩
  let T (v : I → D) : I → D := e.symm (fun j => e v j * r)
  have hT (v : I → D) (j : J) : e (T v) j = e v j * r :=
    congrFun (e.apply_symm_apply _) j
  have hTcomm (M : Matrix I I D) (v : I → D) : T (M *ᵥ v) = M *ᵥ T v := by
    apply e.injective
    change e (T (M *ᵥ v)) = g (M *ᵥ T v)
    rw [hcomm]
    funext j
    rw [hT]
    change g (M *ᵥ v) j * r = (f M *ᵥ e (T v)) j
    rw [hcomm]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, hT, mul_assoc]
    rfl
  have hT2 (v : I → D) : T (T v) = δ • v := by
    apply e.injective
    funext j
    rw [hT, hT, mul_assoc, hr, map_smul, Pi.smul_apply, Algebra.smul_def, Algebra.commutes]
  let k : I := Classical.choice inferInstance
  let u : I → D := Pi.single k 1
  let s := T u k
  have hTs (v : I → D) (i : I) : T v i = v i * s := by
    have hu : columnMatrix (F := F) k v *ᵥ u = v := by
      funext j
      simp [u, Matrix.col, columnMatrix]
    rw [← hu, hTcomm]
    conv_rhs => rw [hu]
    change (∑ j, (columnMatrix (F := F) k v) i j * T u j) = v i * s
    rw [Finset.sum_eq_single k]
    · simp [columnMatrix, s]
    · intro j _ hj
      simp [columnMatrix, hj]
    · simp
  refine ⟨s, ?_⟩
  have h := congrFun (hT2 u) k
  rw [hTs] at h
  simpa [s, u, Algebra.smul_def] using h

end MatrixSize

/-- The quaternion exclusion appearing in the Kaplansky reduction is
equivalent to a Clifford index of at least four, measured by the dimension
of the division algebra in the Wedderburn presentation. -/
theorem even_nine_quaternion_obstruction_iff (a : Fin 9 → F) (ha : a 0 ≠ 0)
    {D : Type*} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    {m : ℕ} [NeZero m]
    (e : even (weightedSumSquares F a) ≃ₐ[F] Matrix (Fin m) (Fin m) D) :
    (∀ p q : F, p ≠ 0 → q ≠ 0 →
      IsEmpty (even (weightedSumSquares F a) ≃ₐ[F]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q))) ↔
      16 ≤ Module.finrank F D := by
  refine ⟨fun h => even_nine_division_finrank_ge_sixteen a ha h e, ?_⟩
  intro hdim p q _ _
  constructor
  intro g
  let f := e.symm.trans g
  let _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  have hb : m * Module.finrank F D ≤ 32 := by
    simpa [QuaternionAlgebra.finrank_eq_four] using
      columns_finrank_le_of_matrix_embedding f.toAlgHom f.injective
  have he := e.toLinearEquiv.finrank_eq
  rw [even_nine_finrank a ha, Module.finrank_matrix, Fintype.card_fin] at he
  have hm : 8 ≤ m := by
    have h := Nat.mul_le_mul_left m hb
    rw [← mul_assoc, ← he] at h
    omega
  have h := (Nat.mul_le_mul_right (Module.finrank F D) hm).trans hb
  omega

end KaplanskyNineQuaternionObstruction

/- Polynomial descent for a square-central element over a rational function field. -/

namespace KaplanskyNineSkewPolynomial

open Polynomial
open scoped Polynomial

variable {D B I : Type*} [DivisionRing D] [Ring B]

/-- Over a division ring, two polynomials in a central variable generate a
principal right ideal. -/
private theorem right_span_generator (d n : D[X]) (hd : d ≠ 0) :
    ∃ p a b : D[X], p ≠ 0 ∧ p = d * a + n * b ∧
      ∀ x y : D[X], ∃ z : D[X], d * x + n * y = p * z := by
  classical
  let S : Set D[X] := {p | p ≠ 0 ∧ ∃ a b, p = d * a + n * b}
  have hS : S.Nonempty := ⟨d, hd, 1, 0, by simp⟩
  obtain ⟨q, hq, hmin⟩ := (measure (fun p : D[X] => p.natDegree)).wf.has_min S hS
  obtain ⟨hq0, a, b, hab⟩ := hq
  let c := C q.leadingCoeff⁻¹
  let p := q * c
  have hlead : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hc : q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlead
  have hp : p.Monic := by
    change (q * c).leadingCoeff = 1
    rw [leadingCoeff_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr hc), mul_inv_cancel₀ hlead]
  have hpdeg : p.natDegree = q.natDegree := natDegree_mul_C hc
  have hrep : p = d * (a * c) + n * (b * c) := by
    change q * c = _
    rw [hab, add_mul, mul_assoc, mul_assoc]
  refine ⟨p, a * c, b * c, hp.ne_zero, hrep, fun x y => ?_⟩
  let r := d * x + n * y
  let z := r /ₘ p
  have hdiv : r %ₘ p + p * z = r := modByMonic_add_div r p
  have hvanish : r %ₘ p = 0 := by
    by_contra hrem
    have hremdeg := degree_modByMonic_lt r hp
    rw [degree_eq_natDegree hrem, degree_eq_natDegree hp.ne_zero,
      Nat.cast_lt, hpdeg] at hremdeg
    apply hmin _ (show r %ₘ p ∈ S from ⟨hrem, x - (a * c) * z, y - (b * c) * z, ?_⟩)
    · exact hremdeg
    · calc
        r %ₘ p = r - p * z := eq_sub_of_add_eq hdiv
        _ = d * (x - (a * c) * z) + n * (y - (b * c) * z) := by
          rw [hrep]
          dsimp [r]
          noncomm_ring
  exact ⟨z, by simpa only [hvanish, zero_add] using hdiv.symm⟩

/-- A central denominator for a square-central rational element can be removed
by a common conjugation, preserving integrality of constant anticommuting
elements. The two generators are the denominator and its product with the
rational element. -/
theorem conjugate_into_polynomials
    (f : D[X] →+* B) (w : B) (k : D[X]) (hw : w * w = f k)
    (d n : D[X]) (hd : d ≠ 0) (hdc : ∀ z : B, Commute (f d) z)
    (hn : w * f d = f n) (y : I → D[X])
    (hy : ∀ i, f (y i) * w = -(w * f (y i))) :
    ∃ (p u : D[X]) (v : I → D[X]), p ≠ 0 ∧
      w * f p = f p * f u ∧ ∀ i, f (y i) * f p = f p * f (v i) := by
  classical
  obtain ⟨p, a, b, hp, hrep, hdiv⟩ := right_span_generator d n hd
  have hright : ∀ g x y' : D[X], g = d * x + n * y' → ∃ z, f g = f p * f z := by
    intro g x y' hg
    obtain ⟨z, hz⟩ := hdiv x y'
    exact ⟨z, by rw [hg, hz, map_mul]⟩
  have hwN : w * f n = f d * f k := by
    rw [← hn, ← mul_assoc, hw, (hdc (f k)).eq]
  have hW : w * f p = f (d * (k * b) + n * a) := by
    rw [hrep]
    simp only [map_add, map_mul, mul_add, ← mul_assoc, hn, hwN]
    abel
  obtain ⟨u, hu⟩ := hright _ (k * b) a rfl
  have hY (i : I) : ∃ v, f (y i) * f p = f p * f v := by
    let c := y i
    have hN : f c * f n = -(f n * f c) := by
      rw [← hn, ← mul_assoc, hy i, neg_mul, mul_assoc, ← (hdc (f c)).eq, ← mul_assoc]
    have h : f c * f p = f (d * (c * a) + n * (-(c * b))) := by
      rw [hrep]
      simp only [map_add, map_mul, map_neg, mul_add, ← mul_assoc, ← (hdc (f c)).eq, hN,
        neg_mul, mul_neg]
    obtain ⟨v, hv⟩ := hright _ (c * a) (-(c * b)) rfl
    exact ⟨v, h.trans hv⟩
  choose v hv using hY
  exact ⟨p, u, v, hp, hW.trans hu, hv⟩

private theorem coefficients_of_polynomial_roots (a b : D) (c : I → D)
    (U : D[X]) (V : I → D[X])
    (hUs : U * U = C b * X ^ 2 + C a)
    (hVs : ∀ i, V i * V i = C (c i))
    (hVU : ∀ i, V i * U = -(U * V i))
    (hVV : ∀ i j, i ≠ j → V i * V j = -(V j * V i)) :
    ∃ (u v : D) (y' : I → D),
      u * u = a ∧ v * v = b ∧ u * v = -(v * u) ∧
      (∀ i, y' i * y' i = c i) ∧
      (∀ i, y' i * u = -(u * y' i) ∧ y' i * v = -(v * y' i)) ∧
      ∀ i j, i ≠ j → y' i * y' j = -(y' j * y' i) := by
  have hUdeg : U.natDegree ≤ 1 := by
    by_cases h : U = 0
    · simp [h]
    have hd := natDegree_add_le (C b * X ^ 2) (C a)
    have hbdeg := natDegree_C_mul_X_pow_le b 2
    rw [← hUs, natDegree_mul (by exact h) (by exact h)] at hd
    simp only [natDegree_C, Nat.max_zero] at hd
    omega
  have hVconst (i : I) : V i = C ((V i).coeff 0) := by
    by_cases h : V i = 0
    · simp [h]
    apply eq_C_of_natDegree_eq_zero
    have hd := congrArg natDegree (hVs i)
    rw [natDegree_mul h h, natDegree_C] at hd
    omega
  let u := U.coeff 0
  let v := U.coeff 1
  let y' (i : I) := (V i).coeff 0
  have hUs0 := congrArg (fun P : D[X] => P.coeff 0) hUs
  have hUs1 := congrArg (fun P : D[X] => P.coeff 1) hUs
  have hUs2 := congrArg (fun P : D[X] => P.coeff 2) hUs
  have hU2 : U.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨u, v, y', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [u, coeff_mul, Finset.Nat.antidiagonal_zero] using hUs0
  · simpa [v, coeff_mul, Finset.Nat.antidiagonal_succ, hU2] using hUs2
  · apply eq_neg_of_add_eq_zero_left
    simpa [u, v, coeff_mul, Finset.Nat.antidiagonal_succ, add_comm (U.coeff 1 * U.coeff 0)]
      using hUs1
  · intro i
    have h := congrArg (fun P : D[X] => P.coeff 0) (hVs i)
    rw [hVconst i] at h
    simpa [y'] using h
  · intro i
    have h₀ := congrArg (fun P : D[X] => P.coeff 0) (hVU i)
    have h₁ := congrArg (fun P : D[X] => P.coeff 1) (hVU i)
    rw [hVconst i] at h₀ h₁
    exact ⟨by simpa [u, y', coeff_C_mul, coeff_mul_C] using h₀,
      by simpa [v, y', coeff_C_mul, coeff_mul_C] using h₁⟩
  · intro i j hij
    have h := congrArg (fun P : D[X] => P.coeff 0) (hVV i j hij)
    rw [hVconst i, hVconst j] at h
    simpa [y'] using h

/-- Descend across a single rational variable. The coefficient of its square
becomes a new anticommuting generator, and the remaining central part stays
represented by a square. Existing generators are carried along. -/
theorem peel_variable [NoZeroDivisors B]
    (f : D[X] →+* B) (hf : Function.Injective f) (w : B) (a b : D)
    (hw : w * w = f (C b * X ^ 2 + C a))
    (hwc : ∀ z : B, Commute (f (C b * X ^ 2 + C a)) z)
    (d n : D[X]) (hd : d ≠ 0) (hdc : ∀ z : B, Commute (f d) z)
    (hn : w * f d = f n)
    (y : I → D) (c : I → D)
    (hys : ∀ i, y i * y i = c i)
    (hyc : ∀ i (z : B), Commute (f (C (c i))) z)
    (hyw : ∀ i, f (C (y i)) * w = -(w * f (C (y i))))
    (hyy : ∀ i j, i ≠ j → y i * y j = -(y j * y i)) :
    ∃ (u v : D) (y' : I → D),
      u * u = a ∧ v * v = b ∧ u * v = -(v * u) ∧
      (∀ i, y' i * y' i = c i) ∧
      (∀ i, y' i * u = -(u * y' i) ∧ y' i * v = -(v * y' i)) ∧
      ∀ i j, i ≠ j → y' i * y' j = -(y' j * y' i) := by
  obtain ⟨p, U, V, hp, hU, hV⟩ := conjugate_into_polynomials f w _ hw d n hd hdc hn (fun i => C (y i)) hyw
  have hP : f p ≠ 0 := (map_ne_zero_iff f hf).2 hp
  have cancel {x y : B} (h : f p * x = f p * y) : x = y := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show f p * (x - y) = 0 by rw [mul_sub, h, sub_self])).resolve_left hP
  have transport_square (x : B) (Y k : D[X])
      (hx : x * f p = f p * f Y) (hs : x * x = f k)
      (hc : Commute (f k) (f p)) : Y * Y = k := by
    apply hf
    apply cancel
    rw [map_mul, ← mul_assoc, ← hx, mul_assoc, ← hx, ← mul_assoc, hs, hc.eq]
  have transport_anti (x y₀ : B) (Y Z : D[X])
      (hx : x * f p = f p * f Y) (hy : y₀ * f p = f p * f Z)
      (ha : x * y₀ = -(y₀ * x)) : Y * Z = -(Z * Y) := by
    apply hf
    apply cancel
    rw [map_neg, map_mul, map_mul, mul_neg, ← mul_assoc, ← mul_assoc, ← hx, ← hy,
      mul_assoc, mul_assoc, ← hy, ← hx, ← mul_assoc, ← mul_assoc, ← neg_mul, ← ha]
  have hUs := transport_square w U _ hU hw (hwc _)
  have hVs (i : I) : V i * V i = C (c i) := by
    apply transport_square _ _ _ (hV i) _ (hyc i _)
    rw [← map_mul, ← map_mul, hys]
  have hVU (i : I) : V i * U = -(U * V i) :=
    transport_anti _ _ _ _ (hV i) hU (hyw i)
  have hVV (i j : I) (hij : i ≠ j) : V i * V j = -(V j * V i) := by
    apply transport_anti _ _ _ _ (hV i) (hV j)
    rw [← map_mul, ← map_mul, ← map_mul, ← map_neg, hyy i j hij, map_neg, map_mul]
  exact coefficients_of_polynomial_roots a b c U V hUs hVs hVU hVV

/-- A finite anticommuting family of elements with central polynomial
squares can be conjugated into the coefficient-polynomial ring. -/
theorem simultaneous_polynomial_roots [Fintype I]
    (f : D[X] →+* B) (hf : Function.Injective f)
    (units : ∀ z : B, z ≠ 0 → IsUnit z)
    (denom : ∀ w : B, ∃ d n : D[X], d ≠ 0 ∧
      (∀ z : B, Commute (f d) z) ∧ w * f d = f n)
    (x : I → B) (P : I → D[X])
    (hs : ∀ i, x i * x i = f (P i))
    (hc : ∀ i z, Commute (f (P i)) z)
    (ha : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) :
    ∃ (y : I → D[X]), (∀ i, y i * y i = P i) ∧
      ∀ i j, i ≠ j → y i * y j = -(y j * y i) := by
  classical
  have integrate (s : Finset I) : ∃ x' : I → B,
      (∀ i, x' i * x' i = f (P i)) ∧
      (∀ i j, i ≠ j → x' i * x' j = -(x' j * x' i)) ∧
      ∀ j ∈ s, ∃ Q : D[X], f Q = x' j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hs, ha, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x', hs', ha', hx'⟩ := ih
      obtain ⟨d, n, hd, hdc, hn⟩ := denom (x' i)
      have hpol (j : s) : ∃ Q : D[X], f Q = x' j := hx' j j.property
      choose y hy using hpol
      have hanti (j : s) : f (y j) * x' i = -(x' i * f (y j)) := by
        rw [hy j]
        exact ha' j i (fun h => hi (h ▸ j.property))
      obtain ⟨p, u, v, hp, hu, hv⟩ :=
        conjugate_into_polynomials f _ _ (hs' i) d n hd hdc hn y hanti
      have hp' : f p ≠ 0 := (map_ne_zero_iff f hf).mpr hp
      obtain ⟨t, ht⟩ := units (f p) hp'
      let transform (w : B) : B := (↑t⁻¹ : B) * w * (↑t : B)
      have hmul (a b : B) : transform a * transform b = transform (a * b) := by
        simp only [transform, mul_assoc]
        rw [← mul_assoc (↑t : B) (↑t⁻¹ : B), Units.mul_inv, one_mul]
      have hcentral (i : I) : transform (f (P i)) = f (P i) := by
        dsimp [transform]
        rw [mul_assoc, (hc i _).eq, ← mul_assoc, Units.inv_mul, one_mul]
      have hneg (w : B) : transform (-w) = -(transform w) := by
        simp [transform]
      have hnorm (w : B) (Q : D[X]) (h : w * f p = f p * f Q) : f Q = transform w := by
        dsimp [transform]
        rw [← ht] at h
        rw [mul_assoc, h, ← mul_assoc, Units.inv_mul, one_mul]
      refine ⟨transform ∘ x', ?_, ?_, ?_⟩
      · intro j
        change transform (x' j) * transform (x' j) = _
        rw [hmul, hs' j, hcentral]
      · intro j k hjk
        change transform (x' j) * transform (x' k) = -(transform (x' k) * transform (x' j))
        rw [hmul, hmul, ha' j k hjk, hneg]
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact ⟨u, hnorm _ _ hu⟩
        · have ht := hv ⟨j, hjs⟩
          rw [hy ⟨j, hjs⟩] at ht
          exact ⟨v ⟨j, hjs⟩, hnorm _ _ ht⟩
  obtain ⟨x', hs', ha', hx'⟩ := integrate Finset.univ
  choose y hy using fun i => hx' i (Finset.mem_univ i)
  refine ⟨y, ?_, ?_⟩
  · intro i
    apply hf
    rw [map_mul, hy, hs']
  · intro i j hij
    apply hf
    rw [map_mul, map_neg, map_mul, hy, hy, ha' i j hij]

/-- Descend across one variable while carrying a finite family of
anticommuting rational elements whose squares are constant in that variable. -/
theorem peel_rational_family [Fintype I]
    (f : D[X] →+* B) (hf : Function.Injective f)
    (units : ∀ z : B, z ≠ 0 → IsUnit z)
    (denom : ∀ w : B, ∃ d n : D[X], d ≠ 0 ∧
      (∀ z : B, Commute (f d) z) ∧ w * f d = f n)
    (w : B) (a b : D)
    (hw : w * w = f (C b * X ^ 2 + C a))
    (hwc : ∀ z : B, Commute (f (C b * X ^ 2 + C a)) z)
    (y : I → B) (c : I → D)
    (hys : ∀ i, y i * y i = f (C (c i)))
    (hyc : ∀ i (z : B), Commute (f (C (c i))) z)
    (hyw : ∀ i, y i * w = -(w * y i))
    (hyy : ∀ i j, i ≠ j → y i * y j = -(y j * y i)) :
    ∃ (u v : D) (y' : I → D),
      u * u = a ∧ v * v = b ∧ u * v = -(v * u) ∧
      (∀ i, y' i * y' i = c i) ∧
      (∀ i, y' i * u = -(u * y' i) ∧ y' i * v = -(v * y' i)) ∧
      ∀ i j, i ≠ j → y' i * y' j = -(y' j * y' i) := by
  let x : Option I → B := fun i => i.elim w y
  let P : Option I → D[X] := fun i => i.elim (C b * X ^ 2 + C a) (fun j => C (c j))
  have hs : ∀ i, x i * x i = f (P i) := by
    rintro (_ | i)
    · exact hw
    · exact hys i
  have hc : ∀ i z, Commute (f (P i)) z := by
    rintro (_ | i)
    · exact hwc
    · exact hyc i
  have ha : ∀ i j, i ≠ j → x i * x j = -(x j * x i) := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · change w * y j = -(y j * w)
      rw [hyw j, neg_neg]
    · exact hyw i
    · exact hyy i j (fun hij => h (congrArg some hij))
  obtain ⟨Q, hQsq, hQanti⟩ := simultaneous_polynomial_roots f hf units denom x P hs hc ha
  exact coefficients_of_polynomial_roots a b c (Q none) (fun i => Q (some i))
    (hQsq none) (fun i => hQsq (some i)) (fun i => hQanti (some i) none (by simp))
    (fun i j h => hQanti (some i) (some j) (by simpa using h))

end KaplanskyNineSkewPolynomial

/- A rational function with division-algebra coefficients has a central
denominator and a polynomial numerator. -/

namespace KaplanskyNineDivisionRational

open Polynomial TensorProduct
open scoped Polynomial TensorProduct

variable {F E D : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra F[X] E] [IsScalarTower F F[X] E] [IsFractionRing F[X] E]
    [DivisionRing D] [Algebra F D]

/-- Evaluate the central variable at the image of the base polynomial variable. -/
noncomputable def polynomialInTensor : D[X] →ₐ[F] E ⊗[F] D :=
  Polynomial.eval₂AlgHom Algebra.TensorProduct.includeRight
    (algebraMap E (E ⊗[F] D) (algebraMap F[X] E X))
    (fun d => (Algebra.commutes _ (Algebra.TensorProduct.includeRight d)).symm)

omit [IsScalarTower F F[X] E] [IsFractionRing F[X] E] in
@[simp]
theorem polynomialInTensor_C (d : D) :
    polynomialInTensor (F := F) (E := E) (C d) = (1 : E) ⊗ₜ[F] d := by
  simp [polynomialInTensor, Algebra.TensorProduct.includeRight_apply]

omit [IsFractionRing F[X] E] in
theorem polynomialInTensor_map (p : F[X]) :
    polynomialInTensor (F := F) (E := E) (p.map (algebraMap F D)) =
      algebraMap E (E ⊗[F] D) (algebraMap F[X] E p) := by
  let f := polynomialInTensor (F := F) (E := E) (D := D)
  let g := Polynomial.mapAlgHom (Algebra.ofId F D)
  let h : F[X] →ₐ[F] E ⊗[F] D :=
    (IsScalarTower.toAlgHom F E (E ⊗[F] D)).comp (IsScalarTower.toAlgHom F F[X] E)
  have he : f.comp g = h := by
    apply Polynomial.algHom_ext
    simp [f, g, h, polynomialInTensor]
  exact AlgHom.congr_fun he p

private noncomputable def coordinatePolynomial {I : Type*} (b : Module.Basis I F D) (i : I) (p : D[X]) :
    F[X] :=
  ofFinsupp (AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange (fun d => b.repr d i) (by simp) p.toFinsupp.coeff))

private theorem coordinatePolynomial_coeff {I : Type*} (b : Module.Basis I F D) (i : I)
    (p : D[X]) (n : ℕ) : (coordinatePolynomial b i p).coeff n = b.repr (p.coeff n) i := by
  simp [coordinatePolynomial, Polynomial.coeff]

omit [IsFractionRing F[X] E] in
private theorem tensor_polynomial_coordinate {I : Type*} (b : Module.Basis I F D)
    (i : I) (p : D[X]) :
    (b.baseChange E).repr (polynomialInTensor p) i =
      algebraMap F[X] E (coordinatePolynomial b i p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : coordinatePolynomial b i (p + q) =
        coordinatePolynomial b i p + coordinatePolynomial b i q := by
      ext n
      simp [coordinatePolynomial_coeff]
    simp [h, hp, hq]
  | monomial n d =>
    have h : coordinatePolynomial b i (monomial n d) = monomial n (b.repr d i) := by
      classical
      ext m
      simp only [coordinatePolynomial_coeff, coeff_monomial]
      split_ifs <;> simp
    have he : polynomialInTensor (F := F) (E := E) (monomial n d) =
        ((algebraMap F[X] E X) ^ n) ⊗ₜ[F] d := by
      simp [polynomialInTensor, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, eval₂_monomial]
    rw [he, h, Module.Basis.baseChange_repr_tmul, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp [IsScalarTower.algebraMap_apply F F[X] E, Algebra.smul_def]

theorem polynomialInTensor_injective :
    Function.Injective (polynomialInTensor (F := F) (E := E) (D := D)) := by
  intro p q hpq
  let b := Module.Free.chooseBasis F D
  ext n
  apply b.repr.injective
  ext i
  have h := congrArg (fun z => (b.baseChange E).repr z i) hpq
  rw [tensor_polynomial_coordinate b i p, tensor_polynomial_coordinate b i q] at h
  have h' := congrArg (fun r : F[X] => r.coeff n) ((IsFractionRing.injective _ _ ) h)
  simpa [coordinatePolynomial_coeff] using h'

theorem exists_polynomial_denominator [FiniteDimensional F D] (w : E ⊗[F] D) :
    ∃ d : F[X], d ≠ 0 ∧ ∃ n : D[X],
      w * polynomialInTensor (d.map (algebraMap F D)) = polynomialInTensor n := by
  classical
  let I := Module.Free.ChooseBasisIndex F D
  let b : Module.Basis I F D := Module.Free.chooseBasis F D
  let _ := Fintype.ofFinite I
  let v (i : I) := (b.baseChange E).repr w i
  let S := nonZeroDivisors F[X]
  let d := IsLocalization.commonDenom S Finset.univ v
  let r (i : I) := IsLocalization.integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
  have hr (i : I) : algebraMap F[X] E (r i) = algebraMap F[X] E (d : F[X]) * v i := by
    simpa only [r, d, S, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
  refine ⟨d, nonZeroDivisors.ne_zero d.2,
    ∑ i, ((r i).map (algebraMap F D)) * C (b i), ?_⟩
  rw [polynomialInTensor_map, ← Algebra.commutes, ← Algebra.smul_def, map_sum]
  have hterm (i : I) :
      polynomialInTensor (F := F) (E := E) (((r i).map (algebraMap F D)) * C (b i)) =
        (algebraMap F[X] E (d : F[X]) * v i) • (b.baseChange E) i := by
    rw [map_mul, polynomialInTensor_map, polynomialInTensor_C, hr, ← Algebra.smul_def]
    rw [Module.Basis.baseChange_apply]
  simp only [hterm, mul_smul, ← Finset.smul_sum, v, (b.baseChange E).sum_repr]

/-- The rational-function form of one-variable polynomial descent. -/
theorem peel_variable_tensor {I : Type*} [Fintype I] [FiniteDimensional F D]
    (units : ∀ z : E ⊗[F] D, z ≠ 0 → IsUnit z)
    (w : E ⊗[F] D) (a b : F)
    (hw : w * w = algebraMap E (E ⊗[F] D)
      ((algebraMap F E b) * (algebraMap F[X] E X) ^ 2 + algebraMap F E a))
    (y : I → E ⊗[F] D) (c : I → F)
    (hys : ∀ i, y i * y i = algebraMap E (E ⊗[F] D) (algebraMap F E (c i)))
    (hyw : ∀ i, y i * w = -(w * y i))
    (hyy : ∀ i j, i ≠ j → y i * y j = -(y j * y i)) :
    ∃ (u v : D) (y' : I → D),
      u * u = algebraMap F D a ∧ v * v = algebraMap F D b ∧ u * v = -(v * u) ∧
      (∀ i, y' i * y' i = algebraMap F D (c i)) ∧
      (∀ i, y' i * u = -(u * y' i) ∧ y' i * v = -(v * y' i)) ∧
      ∀ i j, i ≠ j → y' i * y' j = -(y' j * y' i) := by
  let f := polynomialInTensor (F := F) (E := E) (D := D)
  have hcoeff (p : F[X]) : f (p.map (algebraMap F D)) =
      algebraMap E (E ⊗[F] D) (algebraMap F[X] E p) := polynomialInTensor_map p
  have hcentral (p : F[X]) (z : E ⊗[F] D) :
      Commute (f (p.map (algebraMap F D))) z := by
    rw [hcoeff]
    exact Algebra.commutes _ _
  let P : F[X] := C b * X ^ 2 + C a
  have hP : P.map (algebraMap F D) = C (algebraMap F D b) * X ^ 2 + C (algebraMap F D a) := by
    simp [P]
  have hwP : w * w = f (P.map (algebraMap F D)) := by
    rw [hcoeff, hw]
    simp [P, IsScalarTower.algebraMap_apply F F[X] E]
  have denom (w' : E ⊗[F] D) : ∃ d n : D[X], d ≠ 0 ∧
      (∀ z : E ⊗[F] D, Commute (f d) z) ∧ w' * f d = f n := by
    obtain ⟨d, hd, n, hn⟩ := exists_polynomial_denominator w'
    refine ⟨d.map (algebraMap F D), n, ?_, hcentral d, hn⟩
    intro h
    apply hd
    exact (Polynomial.map_injective (algebraMap F D) (algebraMap F D).injective)
      (h.trans (Polynomial.map_zero _).symm)
  refine KaplanskyNineSkewPolynomial.peel_rational_family f.toRingHom
    polynomialInTensor_injective units denom w _ _ (by rwa [← hP]) (by
      intro z
      change Commute (f (C (algebraMap F D b) * X ^ 2 + C (algebraMap F D a))) z
      rw [← hP]
      exact hcentral P z) y (fun i => algebraMap F D (c i)) ?_ ?_ hyw hyy
  · intro i
    change y i * y i = f (C (algebraMap F D (c i)))
    rw [← Polynomial.map_C, hcoeff]
    change y i * y i = algebraMap E (E ⊗[F] D) (algebraMap F[X] E (algebraMap F F[X] (c i)))
    rw [← IsScalarTower.algebraMap_apply F F[X] E]
    exact hys i
  · intro i z
    change Commute (f (C (algebraMap F D (c i)))) z
    simpa using hcentral (C (c i)) z

end KaplanskyNineDivisionRational

/- Iterated descent of anticommuting square roots from a rational function field. -/

namespace KaplanskyNineRationalDescent

open Polynomial IntermediateField TensorProduct
open scoped Polynomial TensorProduct

private theorem fraction_of_transcendental_generator
    {E L : Type*} [Field E] [Field L] [Algebra E L]
    (x : L) (hx : Transcendental E x) (hxgen : IntermediateField.adjoin E {x} = ⊤)
    [Algebra E[X] L] (hmap : ∀ p : E[X], algebraMap E[X] L p = Polynomial.aeval x p) :
    IsFractionRing E[X] L := by
  let g := (RatFunc.algEquivOfTranscendental x hx).trans
    ((IntermediateField.equivOfEq hxgen).trans IntermediateField.topEquiv)
  let e : RatFunc E ≃ₐ[E[X]] L :=
    { g.toRingEquiv with
      commutes' := fun p => by
        change g (algebraMap E[X] (RatFunc E) p) = _
        rw [hmap p]
        change (↑(RatFunc.algEquivOfTranscendental x hx (algebraMap E[X] (RatFunc E) p)) : L) = _
        rw [RatFunc.algEquivOfTranscendental_algebraMap]
        have hh : (IntermediateField.adjoin E {x}).val.comp
            (Polynomial.aeval (IntermediateField.AdjoinSimple.gen E x)) = Polynomial.aeval x := by
          apply Polynomial.algHom_ext
          simp [IntermediateField.AdjoinSimple.gen]
        exact AlgHom.congr_fun hh p }
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors E[X]) e

private noncomputable def cancelBaseChange
    (F E L D : Type*) [Field F] [Field E] [Field L] [Ring D]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L] [Algebra F D] :
    (L ⊗[F] D) ≃ₐ[L] L ⊗[E] (E ⊗[F] D) :=
  AlgEquiv.ofLinearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange F E L L D).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by simp))

theorem generators_adjoin_top {F L J : Type*} [Field F] [Field L] [Algebra F L]
    (t : J → L) :
    let E := IntermediateField.adjoin F (Set.range t)
    let t' : J → E := fun i => ⟨t i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
    IntermediateField.adjoin F (Set.range t') = ⊤ := by
  dsimp only
  let E := IntermediateField.adjoin F (Set.range t)
  apply IntermediateField.map_injective E.val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map]
  rw [← Set.range_comp, IntermediateField.fieldRange_val]
  rfl

private theorem units_of_generators
    {F L D : Type*} [Field F] [Infinite F] [Field L] [Algebra F L]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    {J : Type*} (t : J → L) (ht : AlgebraicIndependent F t)
    (hgen : IntermediateField.adjoin F (Set.range t) = ⊤) :
    ∀ w : L ⊗[F] D, w ≠ 0 → IsUnit w := by
  let e := (IntermediateField.equivOfEq hgen).trans
    (IntermediateField.topEquiv (F := F) (E := L))
  exact KaplanskyNineCliffordIndex.isUnit_unirational_tensor (J := J)
    (e.symm.trans ht.aevalEquivField.symm).toAlgHom

set_option maxHeartbeats 1600000 in
/-- If a diagonal quadratic polynomial has a square root in the rational
extension of a division algebra, its nonconstant diagonal coefficients have
pairwise anticommuting square roots in the original division algebra. The
auxiliary family is preserved through the descent. -/
theorem roots_of_diagonal_square
    {F D L I : Type*} [Field F] [Infinite F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Field L] [Algebra F L] [Fintype I]
    (n : ℕ) (t : Fin n → L) (ht : AlgebraicIndependent F t)
    (hgen : IntermediateField.adjoin F (Set.range t) = ⊤)
    (a : F) (b : Fin n → F) (c : I → F)
    (w : L ⊗[F] D) (y : I → L ⊗[F] D)
    (hw : w * w = algebraMap L (L ⊗[F] D)
      (∑ i, algebraMap F L (b i) * t i ^ 2 + algebraMap F L a))
    (hys : ∀ i, y i * y i = algebraMap F (L ⊗[F] D) (c i))
    (hyw : ∀ i, y i * w = -(w * y i))
    (hyy : ∀ i j, i ≠ j → y i * y j = -(y j * y i)) :
    ∃ r : Fin n ⊕ I → D,
      (∀ i, r i * r i = algebraMap F D (i.elim b c)) ∧
      ∀ i j, i ≠ j → r i * r j = -(r j * r i) := by
  classical
  induction n generalizing L I with
  | zero =>
    have he : (⊥ : IntermediateField F L) = ⊤ := by simpa using hgen
    let e := (IntermediateField.topEquiv (F := F) (E := L)).symm.trans
      ((IntermediateField.equivOfEq he.symm).trans (IntermediateField.botEquiv F L))
    let f := (Algebra.TensorProduct.congr e (AlgEquiv.refl : D ≃ₐ[F] D)).trans
      (Algebra.TensorProduct.lid F D)
    refine ⟨fun i => i.elim (fun j => Fin.elim0 j) (fun j => f (y j)), ?_, ?_⟩
    · rintro (i | i)
      · exact Fin.elim0 i
      · simpa only [Sum.elim_inr, map_mul, AlgEquiv.commutes] using congrArg f (hys i)
    · rintro (i | i) (j | j) h
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 j
      · simpa only [Sum.elim_inr, map_mul, map_neg] using
          congrArg f (hyy i j (fun hij => h (congrArg Sum.inr hij)))
  | succ n ih =>
    let E := IntermediateField.adjoin F (Set.range (Fin.tail t))
    let t' (i : Fin n) : E := ⟨t i.succ,
      IntermediateField.subset_adjoin F (Set.range (Fin.tail t)) ⟨i, rfl⟩⟩
    have ht' : AlgebraicIndependent F t' := by
      apply AlgebraicIndependent.of_comp E.val
      exact ht.comp Fin.succ (Fin.succ_injective n)
    have hgen' : IntermediateField.adjoin F (Set.range t') = ⊤ :=
      generators_adjoin_top (Fin.tail t)
    have htrans : Transcendental E (t 0) := by
      have h := ht.transcendental_adjoin (i := 0) (s := ({0} : Set (Fin (n + 1)))ᶜ) (by simp)
      have he : Set.range (Fin.tail t) = t '' ({0} : Set (Fin (n + 1)))ᶜ := by
        change Set.range (t ∘ Fin.succ) = _
        rw [Set.range_comp, Fin.range_succ]
      dsimp only [E]
      apply (IntermediateField.transcendental_adjoin_iff (F := F)).mpr
      exact Eq.mpr (congrArg (fun s : Set L => Transcendental (Algebra.adjoin F s) (t 0)) he) h
    have htgen : IntermediateField.adjoin E {t 0} = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.restrictScalars_top]
      rw [Fin.range_fin_succ, ← Set.singleton_union, IntermediateField.adjoin_union, sup_comm] at hgen
      exact hgen
    let _ : Algebra E[X] L := (Polynomial.aeval (t 0) : E[X] →ₐ[E] L).toRingHom.toAlgebra
    let _ : IsScalarTower E E[X] L := IsScalarTower.of_algebraMap_eq fun x => by
      change _ = Polynomial.aeval (t 0) (Polynomial.C x)
      simp
    have hmap (p : E[X]) : algebraMap E[X] L p = Polynomial.aeval (t 0) p := rfl
    have hf : IsFractionRing E[X] L :=
      fraction_of_transcendental_generator (t 0) htrans htgen hmap
    let D' := E ⊗[F] D
    let _ : Algebra E D' := inferInstanceAs (Algebra E (E ⊗[F] D))
    let _ : Algebra F D' := inferInstanceAs (Algebra F (E ⊗[F] D))
    let _ : IsScalarTower F E D' := inferInstanceAs (IsScalarTower F E (E ⊗[F] D))
    have hunit' := KaplanskyNineCliffordIndex.isUnit_unirational_tensor (J := Fin n)
      (ht.comp Fin.succ (Fin.succ_injective n)).aevalEquivField.symm.toAlgHom (D := D)
    let _ : FiniteDimensional E D' :=
      Module.Finite.of_basis ((Module.Free.chooseBasis F D).baseChange E)
    let _ : NoZeroDivisors D' := ⟨by
      intro x y h
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr ((hunit' x hx).mul_left_cancel (h.trans (mul_zero x).symm))⟩
    let _ : IsDomain D' := NoZeroDivisors.to_isDomain D'
    let _ : DivisionRing D' := divisionRingOfFiniteDimensional E D'
    let e := cancelBaseChange F E L D
    have hunit : ∀ z : L ⊗[E] D', z ≠ 0 → IsUnit z := by
      intro z hz
      have hz' : e.symm z ≠ 0 := fun h => hz (by simpa using congrArg e h)
      simpa using (units_of_generators t ht hgen (e.symm z) hz').map e.toAlgHom
    let a' : E := ∑ i, algebraMap F E (b i.succ) * t' i ^ 2 + algebraMap F E a
    have hws : e w * e w = algebraMap L (L ⊗[E] D')
        (algebraMap E L (algebraMap F E (b 0)) * (algebraMap E[X] L X) ^ 2 + algebraMap E L a') := by
      rw [← map_mul, hw, e.commutes]
      congr 1
      simp only [Fin.sum_univ_succ, a', map_add, map_sum, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply F E L]
      rw [hmap, Polynomial.aeval_X, add_assoc]
      rfl
    have hys' (i : I) : e (y i) * e (y i) = algebraMap L (L ⊗[E] D')
        (algebraMap E L (algebraMap F E (c i))) := by
      rw [← map_mul, hys i, ← IsScalarTower.algebraMap_apply F E L,
        IsScalarTower.algebraMap_apply F L (L ⊗[F] D), e.commutes]
    have hyw' (i : I) : e (y i) * e w = -(e w * e (y i)) := by
      simpa only [map_mul, map_neg] using congrArg e (hyw i)
    have hyy' (i j : I) (hij : i ≠ j) : e (y i) * e (y j) = -(e (y j) * e (y i)) := by
      simpa only [map_mul, map_neg] using congrArg e (hyy i j hij)
    obtain ⟨u, v, y', hu, hv, huv, hy', hyuv, hyy⟩ :=
      KaplanskyNineDivisionRational.peel_variable_tensor hunit (e w) a'
        (algebraMap F E (b 0)) hws (fun i => e (y i)) (fun i => algebraMap F E (c i))
        hys' hyw' hyy'
    let c' : Option I → F := fun i => i.elim (b 0) c
    let z' : Option I → D' := fun i => i.elim v y'
    have hzsq : ∀ i, z' i * z' i = algebraMap F D' (c' i) := by
      rintro (_ | i)
      · rw [IsScalarTower.algebraMap_apply F E D']
        exact hv
      · rw [IsScalarTower.algebraMap_apply F E D']
        exact hy' i
    have hzu : ∀ i, z' i * u = -(u * z' i) := by
      rintro (_ | i)
      · change v * u = -(u * v)
        rw [huv, neg_neg]
      · exact (hyuv i).1
    have hzz : ∀ i j, i ≠ j → z' i * z' j = -(z' j * z' i) := by
      rintro (_ | i) (_ | j) h
      · exact (h rfl).elim
      · change v * y' j = -(y' j * v)
        rw [(hyuv j).2, neg_neg]
      · exact (hyuv i).2
      · exact hyy i j (fun hij => h (congrArg some hij))
    obtain ⟨r, hrs, hra⟩ := ih t' ht' hgen' (Fin.tail b) c' u z' hu hzsq hzu hzz
    let idx : Fin (n + 1) ⊕ I → Fin n ⊕ Option I :=
      fun i => i.elim (Fin.cases (.inr none) (fun j => .inl j)) (fun j => .inr (some j))
    have hinj : Function.Injective idx := by
      rintro (i | i) (j | j) h
      · cases i using Fin.cases <;> cases j using Fin.cases <;> simp [idx] at h ⊢ <;> assumption
      · cases i using Fin.cases <;> simp [idx] at h
      · cases j using Fin.cases <;> simp [idx] at h
      · simpa [idx] using h
    refine ⟨r ∘ idx, ?_, fun i j hij => hra (idx i) (idx j) (hinj.ne hij)⟩
    rintro (i | i)
    · exact Fin.cases (hrs (.inr none)) (fun j => hrs (.inl j)) i
    · exact hrs (.inr (some i))

end KaplanskyNineRationalDescent

/- A family of anticommuting roots represents a diagonal Clifford algebra. -/

namespace KaplanskyNineCliffordGenerators

open CliffordAlgebra QuadraticMap

variable {F D : Type*} [Field F] [Ring D] [Algebra F D]

private theorem sum_mul_self (n : ℕ) (a : Fin n → F) (x : Fin n → D)
    (hx : ∀ i, x i * x i = algebraMap F D (a i))
    (ha : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) (v : Fin n → F) :
    (∑ i, v i • x i) * (∑ i, v i • x i) =
      algebraMap F D (∑ i, a i * (v i * v i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    let h := v 0 • x 0
    let t := ∑ i : Fin n, v i.succ • x i.succ
    have hsq : h * h = algebraMap F D (a 0 * (v 0 * v 0)) := by
      dsimp [h]
      rw [smul_mul_smul_comm, hx 0, Algebra.smul_def, ← map_mul, mul_comm]
    have htsq : t * t = algebraMap F D (∑ i : Fin n, a i.succ * (v i.succ * v i.succ)) :=
      ih (fun i => a i.succ) (fun i => x i.succ) (fun i => hx i.succ)
        (fun i j h => ha i.succ j.succ (fun e => h (Fin.succ_inj.mp e))) (fun i => v i.succ)
    have hanti : h * t = -(t * h) := by
      dsimp only [h, t]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_mul_smul_comm, smul_mul_smul_comm, ha 0 i.succ (Fin.succ_ne_zero i).symm,
        smul_neg, mul_comm (v 0) (v i.succ)]
    change (h + t) * (h + t) = _
    rw [add_mul, mul_add, mul_add, hsq, htsq, hanti, map_add]
    abel

private def homOfGenerators (n : ℕ) (a : Fin n → F) (x : Fin n → D)
    (hx : ∀ i, x i * x i = algebraMap F D (a i))
    (ha : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) :
    CliffordAlgebra (weightedSumSquares F a) →ₐ[F] D := by
  let f : (Fin n → F) →ₗ[F] D :=
    ∑ i, (LinearMap.toSpanSingleton F D (x i)).comp (LinearMap.proj i)
  refine CliffordAlgebra.lift _ ⟨f, fun v => ?_⟩
  rw [show f v = ∑ i, v i • x i by simp [f], sum_mul_self n a x hx ha]
  simp [weightedSumSquares_apply, smul_eq_mul]

/-- A division algebra of dimension 16 cannot contain six anticommuting
elements whose squares are nonzero ground-field scalars. -/
theorem no_six_anticommuting_squares [Invertible (2 : F)] [Nontrivial D]
    [FiniteDimensional F D] (hD : Module.finrank F D = 16)
    (a : Fin 6 → F) (ha : ∀ i, a i ≠ 0) (x : Fin 6 → D)
    (hx : ∀ i, x i * x i = algebraMap F D (a i))
    (hanti : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) : False := by
  have hc := (KaplanskyNineHyperbolicClifford.diagonal_clifford_central_simple 3 a ha).2
  let f := homOfGenerators 6 a x hx hanti
  have hi : Function.Injective f := f.toRingHom.injective
  have hd := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hi
  rw [KaplanskyNineHyperbolicClifford.finrank_clifford, hD] at hd
  norm_num [Module.finrank_pi_fintype] at hd

end KaplanskyNineCliffordGenerators

/- A high-index part of the Clifford obstruction over quadric function fields. -/

namespace KaplanskyNineQuadricClifford

open CliffordAlgebra QuadraticMap TensorProduct
open KaplanskyNineEvenCliffordBaseChange KaplanskyNineHyperbolicClifford
open KaplanskyNineQuaternionObstruction
open scoped TensorProduct Polynomial

private theorem matrix_embedding_after_rational_baseChange
    {F E L D G J : Type*} [Field F] [Field E] [Field L] [Field G]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [Invertible (2 : F)] [Invertible (2 : E)] [Invertible (2 : L)]
    [Algebra F G] [Algebra (MvPolynomial J F) G] [IsScalarTower F (MvPolynomial J F) G]
    [IsFractionRing (MvPolynomial J F) G]
    (emb : E →ₐ[F] G)
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    (a : Fin 9 → F) {m : ℕ}
    (e : even (weightedSumSquares F a) ≃ₐ[F] Matrix (Fin m) (Fin m) D)
    (p q : L)
    (g : even (weightedSumSquares L (fun i => algebraMap F L (a i))) ≃ₐ[L]
      Matrix (Fin 8) (Fin 8) (QuaternionAlgebra L p 0 q)) :
    (∃ k : Matrix (Fin m) (Fin m) (E ⊗[F] D) →ₐ[E]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra L p 0 q),
      Function.Injective k) ∧
      ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  obtain ⟨⟨u⟩, hu⟩ := evenDiagonal_presentation_of_unirational (J := J) a e emb
  let aE := fun i => algebraMap F E (a i)
  let AE := even (weightedSumSquares E aE)
  let AL := even (weightedSumSquares L (fun i => algebraMap F L (a i)))
  let v : (L ⊗[E] AE) ≃ₐ[L] AL :=
    (evenDiagonalEquivBaseChange (E := L) aE).trans
      (evenEquivOfIsometry (QuadraticForm.weightedSumSquaresCongr (by
        funext i
        exact (IsScalarTower.algebraMap_apply F E L (a i)).symm)))
  let f : AE →ₐ[E] AL :=
    (v.restrictScalars E).toAlgHom.comp Algebra.TensorProduct.includeRight
  have hf : Function.Injective f :=
    v.injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap E L).injective)
  let k := (g.restrictScalars E).toAlgHom.comp (f.comp u.symm.toAlgHom)
  have hk : Function.Injective k := g.injective.comp (hf.comp u.symm.injective)
  exact ⟨⟨k, hk⟩, hu⟩

/-- If the base Clifford index is at least eight, a quadratic extension of a
purely transcendental extension cannot lower it to two. The target algebra
in the reduction would admit a column representation of insufficient dimension. -/
theorem high_index_quaternion_exclusion
    {F E L D G J : Type*} [Field F] [Field E] [Field L] [Field G]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [Invertible (2 : F)] [Invertible (2 : E)] [Invertible (2 : L)]
    [Algebra F G] [Algebra (MvPolynomial J F) G] [IsScalarTower F (MvPolynomial J F) G]
    [IsFractionRing (MvPolynomial J F) G]
    (emb : E →ₐ[F] G) [FiniteDimensional E L] (hEL : Module.finrank E L ≤ 2)
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    (a : Fin 9 → F) (ha : a 0 ≠ 0) {m : ℕ} [NeZero m]
    (e : even (weightedSumSquares F a) ≃ₐ[F] Matrix (Fin m) (Fin m) D)
    (hD : 64 ≤ Module.finrank F D) (p q : L) :
    IsEmpty (even (weightedSumSquares L (fun i => algebraMap F L (a i))) ≃ₐ[L]
      Matrix (Fin 8) (Fin 8) (QuaternionAlgebra L p 0 q)) := by
  constructor
  intro g
  obtain ⟨⟨k, hk⟩, hu⟩ := matrix_embedding_after_rational_baseChange (J := J) emb a e p q g
  let B := E ⊗[F] D
  let _ : FiniteDimensional E B := Module.Finite.of_basis ((Module.Free.chooseBasis F D).baseChange E)
  let _ : NoZeroDivisors B := ⟨by
    intro x y h
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ((hu x hx).mul_left_cancel (h.trans (mul_zero x).symm))⟩
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  let _ : DivisionRing B := divisionRingOfFiniteDimensional E B
  let _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  let Q := QuaternionAlgebra L p 0 q
  let _ : FiniteDimensional E Q := Module.Finite.trans L Q
  have hQ : Module.finrank E Q = Module.finrank E L * 4 := by
    rw [← Module.finrank_mul_finrank E L Q, QuaternionAlgebra.finrank_eq_four]
  have hc := columns_finrank_le_of_matrix_embedding k hk
  rw [Fintype.card_fin, Fintype.card_fin, Module.finrank_baseChange, hQ] at hc
  have hr : m * m * Module.finrank F D = 256 := by
    have h := e.toLinearEquiv.finrank_eq
    rw [even_nine_finrank a ha, Module.finrank_matrix, Fintype.card_fin] at h
    exact h.symm
  have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hle : m * Module.finrank F D ≤ 64 := by omega
  have hm : m ≤ 1 := by nlinarith
  have hm1 : m = 1 := by omega
  simp [hm1] at hr hle
  omega

/-- In the index-four case, the alleged quaternion matrix presentation forces
the chart radicand to have a square root in the rationally extended division algebra. -/
theorem index_four_radicand_square
    {F E L D G J : Type*} [Field F] [Field E] [Field L] [Field G]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [Invertible (2 : F)] [Invertible (2 : E)] [Invertible (2 : L)]
    [Algebra F G] [Algebra (MvPolynomial J F) G] [IsScalarTower F (MvPolynomial J F) G]
    [IsFractionRing (MvPolynomial J F) G]
    (emb : E →ₐ[F] G) [FiniteDimensional E L] (hEL : Module.finrank E L ≤ 2)
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    (a : Fin 9 → F)
    (e : even (weightedSumSquares F a) ≃ₐ[F] Matrix (Fin 4) (Fin 4) D)
    (hD : Module.finrank F D = 16) (p q : L)
    (g : even (weightedSumSquares L (fun i => algebraMap F L (a i))) ≃ₐ[L]
      Matrix (Fin 8) (Fin 8) (QuaternionAlgebra L p 0 q))
    (δ : E) (z : L) (hz : z ^ 2 = algebraMap E L δ) :
    ∃ w : E ⊗[F] D, w * w = algebraMap E (E ⊗[F] D) δ := by
  obtain ⟨⟨k, hk⟩, hu⟩ := matrix_embedding_after_rational_baseChange (J := J) emb a e p q g
  let B := E ⊗[F] D
  let _ : FiniteDimensional E B :=
    Module.Finite.of_basis ((Module.Free.chooseBasis F D).baseChange E)
  let _ : NoZeroDivisors B := ⟨by
    intro x y h
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ((hu x hx).mul_left_cancel (h.trans (mul_zero x).symm))⟩
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  let _ : DivisionRing B := divisionRingOfFiniteDimensional E B
  let Q := QuaternionAlgebra L p 0 q
  let _ : FiniteDimensional E Q := Module.Finite.trans L Q
  have hQ : Module.finrank E Q = Module.finrank E L * 4 := by
    rw [← Module.finrank_mul_finrank E L Q, QuaternionAlgebra.finrank_eq_four]
  have hB : Module.finrank E B = 16 := (Module.finrank_baseChange ..).trans hD
  have hle := columns_finrank_le_of_matrix_embedding k hk
  have hrank : Fintype.card (Fin 4) * Module.finrank E B =
      Fintype.card (Fin 8) * Module.finrank E Q := by
    rw [Fintype.card_fin, Fintype.card_fin, hB, hQ]
    rw [Fintype.card_fin, Fintype.card_fin, hB, hQ] at hle
    omega
  let r : Q := algebraMap L Q z
  have hr : r * r = algebraMap E Q δ := by
    rw [IsScalarTower.algebraMap_apply E L Q, ← hz, pow_two, map_mul]
  exact square_root_of_matrix_embedding_equal_dim k hk hrank δ r hr

/-- A field generated by algebraically independent chart coordinates and a
square root of an element of their rational function field has degree at most
two over that rational function field. -/
private theorem chart_finrank_le_two {F L J : Type*} [Field F] [Field L] [Algebra F L]
    (t : J → L) (z : L)
    (δ : IntermediateField.adjoin F (Set.range t))
    (hz : z ^ 2 = algebraMap (IntermediateField.adjoin F (Set.range t)) L δ)
    (hgen : IntermediateField.adjoin F (Set.range t ∪ {z}) = ⊤) :
    FiniteDimensional (IntermediateField.adjoin F (Set.range t)) L ∧
      Module.finrank (IntermediateField.adjoin F (Set.range t)) L ≤ 2 := by
  let E := IntermediateField.adjoin F (Set.range t)
  let P : E[X] := Polynomial.X ^ 2 - Polynomial.C δ
  have hpm : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hpz : Polynomial.aeval z P = 0 := by simp [P, hz]
  have hi : IsIntegral E z := ⟨P, hpm, hpz⟩
  have ht : IntermediateField.adjoin E ({z} : Set L) = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.restrictScalars_top]
    rw [IntermediateField.adjoin_union] at hgen
    exact hgen
  let e := (IntermediateField.equivOfEq ht).trans (IntermediateField.topEquiv (F := E) (E := L))
  have hf := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective, ?_⟩
  rw [← e.toLinearEquiv.finrank_eq, IntermediateField.adjoin.finrank hi]
  simpa [P] using Polynomial.natDegree_le_of_dvd (minpoly.dvd E z hpz) hpm.ne_zero

/-- The high-index case of the quaternion obstruction in the ten-dimensional
quadric chart, with the chart coordinates used in the reduction. -/
theorem high_index_quaternion_exclusion_chart
    {F L D : Type*} [Field F] [Field L] [Algebra F L] [Invertible (2 : F)]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    (a : Fin 9 → F) (ha : a 0 ≠ 0) {m : ℕ} [NeZero m]
    (e : even (weightedSumSquares F a) ≃ₐ[F] Matrix (Fin m) (Fin m) D)
    (hD : 64 ≤ Module.finrank F D) (b : Fin 10 → F) (hb : b 9 ≠ 0)
    (t : Fin 8 → L) (z : L) (ht : AlgebraicIndependent F t)
    (hz : (∑ i : Fin 8, algebraMap F L (b i.castSucc.castSucc) * t i ^ 2) +
      algebraMap F L (b 8) + algebraMap F L (b 9) * z ^ 2 = 0)
    (hgen : IntermediateField.adjoin F (Set.range t ∪ {z}) = ⊤) (p q : L) :
    IsEmpty (even (weightedSumSquares L (fun i => algebraMap F L (a i))) ≃ₐ[L]
      Matrix (Fin 8) (Fin 8) (QuaternionAlgebra L p 0 q)) := by
  let E := IntermediateField.adjoin F (Set.range t)
  let t' (i : Fin 8) : E := ⟨t i, IntermediateField.subset_adjoin F (Set.range t) ⟨i, rfl⟩⟩
  let δ : E := -((algebraMap F E (b 9))⁻¹) *
    ((∑ i : Fin 8, algebraMap F E (b i.castSucc.castSucc) * t' i ^ 2) + algebraMap F E (b 8))
  have hδ : z ^ 2 = algebraMap E L δ := by
    have hbnz : algebraMap F L (b 9) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap F L).injective).mpr hb
    apply mul_left_cancel₀ hbnz
    simp only [δ, map_mul, map_neg, map_inv₀, map_add, map_sum, map_pow,
      ← IsScalarTower.algebraMap_apply]
    change _ = algebraMap F L (b 9) * (-(algebraMap F L (b 9))⁻¹ * _)
    simp only [← mul_assoc, mul_neg, mul_inv_cancel₀ hbnz, neg_one_mul]
    simpa [t', add_eq_zero_iff_eq_neg, add_comm] using hz
  obtain ⟨hfinite, hf⟩ := chart_finrank_le_two t z δ hδ hgen
  have htwoE : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap F E).injective).mpr
      (Invertible.ne_zero (2 : F))
  have htwoL : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap F L).injective).mpr
      (Invertible.ne_zero (2 : F))
  let _ := invertibleOfNonzero htwoE
  let _ := invertibleOfNonzero htwoL
  exact high_index_quaternion_exclusion (J := Fin 8) ht.aevalEquivField.symm.toAlgHom hf a ha e hD p q

/-- The remaining index-four case retains the essentiality and chart
hypotheses of the original Clifford preservation statement. -/
def IndexFourCase : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (D : Type) [DivisionRing D] [Algebra K D] [FiniteDimensional K D]
      [Algebra.IsCentral K D],
    Module.finrank K D = 16 →
    Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
      Matrix (Fin 4) (Fin 4) D) →
    ∀ (b : Fin 10 → K), (∀ j : Fin 10, b j ≠ 0) →
    ∀ (L : Type) [Field L] [Algebra K L] (t : Fin 8 → L) (z : L), AlgebraicIndependent K t →
      (∑ i : Fin 8, algebraMap K L (b i.castSucc.castSucc) * t i ^ 2) +
        algebraMap K L (b 8) + algebraMap K L (b 9) * z ^ 2 = 0 →
      IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤ →
      ∀ p q : L, p ≠ 0 → q ≠ 0 →
        IsEmpty (CliffordAlgebra.even
            (QuadraticMap.weightedSumSquares L (fun i => algebraMap K L (a i))) ≃ₐ[L]
          Matrix (Fin 8) (Fin 8) (QuaternionAlgebra L p 0 q))

theorem h3_of_index_four (hfour : IndexFourCase) :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1.H3 := by
  intro K _ _ _ a ha haniso hpf hquaternion b hb L _ _ t z ht hz hgen p q hp hq
  let _ := invertibleOfNonzero (NeZero.ne (2 : K))
  obtain ⟨m, hm, D, _, _, _, hcentral, ⟨e⟩, hr⟩ := even_nine_division_presentation a ha
  have hD := even_nine_division_finrank_ge_sixteen a (ha 0) hquaternion e
  by_cases hlarge : 64 ≤ Module.finrank K D
  · exact high_index_quaternion_exclusion_chart a (ha 0) e hlarge b (hb 9) t z ht hz hgen p q
  · have hm4 : m = 4 := by
      have hd : m ∣ 256 := ⟨m * Module.finrank K D, by rw [← mul_assoc, hr]⟩
      obtain ⟨j, hle, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show m ∣ 2 ^ 8 from hd)
      rw [hj] at hr ⊢
      interval_cases j <;> norm_num at hr ⊢ <;> omega
    subst m
    have hD16 : Module.finrank K D = 16 := by omega
    exact hfour K a ha haniso hpf hquaternion D hD16 ⟨e⟩ b hb L t z ht hz hgen p q hp hq

/-- The index-four case is excluded by descending the chart radicand's
square root. Six of the eight variable coefficients already give too many
anticommuting generators for the sixteen-dimensional division algebra. -/
theorem index_four_case : IndexFourCase := by
  intro K _ _ _ a ha haniso hpf hquaternion D _ _ _ _ hD he b hb L _ _ t z ht hz hgen p q hp hq
  constructor
  intro g
  obtain ⟨e⟩ := he
  let _ := invertibleOfNonzero (NeZero.ne (2 : K))
  have hK : Infinite K := by
    rcases finite_or_infinite K with hK | hK
    · exfalso
      let b := Module.Free.chooseBasis K D
      let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex K D)
      have : Finite D := Finite.of_injective b.equivFun b.equivFun.injective
      let _ : Field D := littleWedderburn D
      have hs : Function.Surjective (algebraMap K D) := fun d =>
        Algebra.IsCentral.out (K := K) (D := D) (Subalgebra.mem_center_iff.mpr (fun x => mul_comm x d))
      have hd := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
        ⟨(algebraMap K D).injective, hs⟩
      omega
    · exact hK
  let E := IntermediateField.adjoin K (Set.range t)
  let t' (i : Fin 8) : E := ⟨t i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  let c := -((b 9)⁻¹)
  let a₀ := c * b 8
  let β (i : Fin 8) := c * b i.castSucc.castSucc
  let δ : E := ∑ i, algebraMap K E (β i) * t' i ^ 2 + algebraMap K E a₀
  have hδ : z ^ 2 = algebraMap E L δ := by
    have hbnz : algebraMap K L (b 9) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K L).injective).mpr (hb 9)
    have hS : algebraMap E L δ = algebraMap K L c *
        ((∑ i : Fin 8, algebraMap K L (b i.castSucc.castSucc) * t i ^ 2) + algebraMap K L (b 8)) := by
      simp only [δ, β, a₀, map_add, map_sum, map_pow, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [mul_add, Finset.mul_sum]
      simp only [mul_assoc]
      rfl
    rw [hS]
    apply mul_left_cancel₀ hbnz
    simp only [c, map_neg, map_inv₀, ← mul_assoc, mul_neg, mul_inv_cancel₀ hbnz, neg_one_mul]
    simpa [add_eq_zero_iff_eq_neg, add_comm] using hz
  obtain ⟨hfinite, hf⟩ := chart_finrank_le_two t z δ hδ hgen
  have htwoE : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap K E).injective).mpr
      (Invertible.ne_zero (2 : K))
  have htwoL : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap K L).injective).mpr
      (Invertible.ne_zero (2 : K))
  let _ := invertibleOfNonzero htwoE
  let _ := invertibleOfNonzero htwoL
  obtain ⟨w, hw⟩ := index_four_radicand_square (J := Fin 8) ht.aevalEquivField.symm.toAlgHom
    hf a e hD p q g δ z hδ
  have ht' : AlgebraicIndependent K t' := AlgebraicIndependent.of_comp E.val ht
  obtain ⟨r, hrs, hra⟩ := KaplanskyNineRationalDescent.roots_of_diagonal_square
    8 t' ht' (KaplanskyNineRationalDescent.generators_adjoin_top t) a₀ β
    (fun i : Fin 0 => Fin.elim0 i) w (fun i : Fin 0 => Fin.elim0 i) hw
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  let f : Fin 6 → Fin 8 := Fin.castLE (by decide)
  have hinj : Function.Injective f := Fin.castLE_injective _
  exact KaplanskyNineCliffordGenerators.no_six_anticommuting_squares hD (β ∘ f)
    (fun i => mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 9))) (hb _))
    (fun i => r (.inl (f i))) (fun i => hrs (.inl (f i)))
    (fun i j hij => hra _ _ (fun h => hij (hinj (Sum.inl.inj h))))

/-- The exact Clifford preservation hypothesis of the Left to Solve reduction. -/
theorem clifford_preservation :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1.H3 :=
  h3_of_index_four index_four_case

end KaplanskyNineQuadricClifford

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1.H3 :=
  KaplanskyNineQuadricClifford.clifford_preservation
