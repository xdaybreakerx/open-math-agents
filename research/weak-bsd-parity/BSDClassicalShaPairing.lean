import BSDShaTorsion
import BSDLocalPointDensity
import BSDAlternatingPrimaryPairing

/-! Transport the classical Cassels–Tate pairing on Sha to the registered
two-primary group. Only the comparison on the dyadic layers is needed. -/

namespace BSDClassicalShaPairing

open CategoryTheory ContinuousCohomology
open WeierstrassCurve NumberField IsDedekindDomain
open BSDContinuousCohomology BSDClassicalSelmerComparison BSDLocalPointDensity
open BSDPersistentTateModule BSDPrimaryDivisibleDecomposition BSDReducedPrimary
open BSDAlternatingPrimaryPairing

/-- Global classes vanishing in cohomology of the geometric points at every place. -/
noncomputable def classicalSha {K : Type*} [Field K] [NumberField K] (W : Affine K) :
    AddSubgroup (continuousCohomology 1 W.galoisRepresentation) :=
  (⨅ v : InfinitePlace K,
    (ContinuousCohomology.map (BSDLocalMap (.inl v))
      (localCoefficientMap (algebraMap K v.Completion) W) 1).hom.toAddMonoidHom.ker) ⊓
  (⨅ v : HeightOneSpectrum (𝓞 K),
    (ContinuousCohomology.map (BSDLocalMap (.inr v))
      (localCoefficientMap (algebraMap K (v.adicCompletion K)) W) 1).hom.toAddMonoidHom.ker)

theorem mem_classicalSha {K : Type*} [Field K] [NumberField K] (W : Affine K)
    (x : continuousCohomology 1 W.galoisRepresentation) :
    x ∈ classicalSha W ↔ classicalShaCondition W x := by
  simp only [classicalSha, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  rfl

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private def twoPrimaryEquivOfMem (S T : AddSubgroup A)
    (h : ∀ (x : A) (n : ℕ), (2^n : ℕ) • x = 0 → (x ∈ S ↔ x ∈ T)) :
    twoPrimary S ≃+ twoPrimary T where
  toFun x := ⟨⟨x.val.val, by
    obtain ⟨n, hn⟩ := x.property
    exact (h x.val.val n (congrArg (fun y : S => y.val) hn)).mp x.val.property⟩, by
    obtain ⟨n, hn⟩ := x.property
    exact ⟨n, Subtype.ext (congrArg (fun y : S => y.val) hn)⟩⟩
  invFun x := ⟨⟨x.val.val, by
    obtain ⟨n, hn⟩ := x.property
    exact (h x.val.val n (congrArg (fun y : T => y.val) hn)).mpr x.val.property⟩, by
    obtain ⟨n, hn⟩ := x.property
    exact ⟨n, Subtype.ext (congrArg (fun y : T => y.val) hn)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The primary subgroups of the two definitions of Sha coincide in global cohomology. -/
noncomputable def primaryShaEquiv (W : Affine ℚ) [W.IsElliptic] :
    twoPrimary W.tateShafarevich ≃+ twoPrimary (classicalSha W) :=
  twoPrimaryEquivOfMem W.tateShafarevich (classicalSha W) (fun x n hx =>
    (rat_mem_sha_iff_classical W x n hx).trans (mem_classicalSha W x).symm)

private theorem mem_divisibleInside_iff (x : twoPrimary A) :
    x ∈ divisibleInside A ↔ ∀ n : ℕ, ∃ y : twoPrimary A, (2^n : ℕ) • y = x := by
  change x.val ∈ DivisiblePrimary A ↔ _
  constructor
  · intro hx n
    obtain ⟨y, hy⟩ := (mem_infinitelyDivisible A _).mp hx.1 n
    obtain ⟨k, hk⟩ := x.property
    have hyT : (2^(k+n) : ℕ) • y = 0 := by
      rw [pow_add, mul_smul, hy, hk]
    exact ⟨⟨y, k+n, hyT⟩, Subtype.ext hy⟩
  · intro hx
    refine ⟨(mem_infinitelyDivisible A _).mpr ?_, x.property⟩
    intro n
    obtain ⟨y, hy⟩ := hx n
    exact ⟨y.val, congrArg Subtype.val hy⟩

private theorem equiv_mem_divisibleInside (e : twoPrimary A ≃+ twoPrimary B) (x : twoPrimary A) :
    e x ∈ divisibleInside B ↔ x ∈ divisibleInside A := by
  rw [mem_divisibleInside_iff, mem_divisibleInside_iff]
  constructor
  · intro h n
    obtain ⟨y, hy⟩ := h n
    exact ⟨e.symm y, by rw [← map_nsmul, hy, e.symm_apply_apply]⟩
  · intro h n
    obtain ⟨y, hy⟩ := h n
    exact ⟨e y, by rw [← map_nsmul, hy]⟩

private def firstLayerEquiv (e : twoPrimary A ≃+ twoPrimary B) : layer A 1 ≃ layer B 1 :=
  (layerPrimaryEquiv A 1).symm.trans
    ((e.toEquiv.subtypeEquiv (fun x => by
      change ((2^1 : ℕ) • x = 0) ↔ ((2^1 : ℕ) • e x = 0)
      rw [← map_nsmul, ← map_zero e]
      exact e.injective.eq_iff.symm)).trans (layerPrimaryEquiv B 1))

/-- The Cassels–Tate theorem for the classical global-to-local group has
exactly the pairing consequence needed for the registered Selmer reduction. -/
theorem exists_registered_pairing_of_classical (W : Affine ℚ) [W.IsElliptic]
    (hfinite : {x : W.tateShafarevich | (2 : ℕ) • x = 0}.Finite)
    (b : Pairing (classicalSha W)) (ha : Alternating b) (D : AddSubgroup (classicalSha W))
    (hD : IsGreatest {S : AddSubgroup (classicalSha W) | DivisibleSubgroup S} D)
    (hrad : ∀ x, (∀ y, b x y = 0) ↔ x ∈ D) :
    ∃ c : Pairing (twoPrimary W.tateShafarevich), Alternating c ∧
      ∀ x, (∀ y, c x y = 0) ↔ x ∈ divisibleInside W.tateShafarevich := by
  let e := primaryShaEquiv W
  have hT (x : classicalSha W) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
    obtain ⟨n, hn, hx⟩ := BSDShaTorsion.ellipticCohomology_torsion W x.val
    exact ⟨n, hn, Subtype.ext hx⟩
  have : Finite (layer W.tateShafarevich 1) := Set.finite_coe_iff.mpr hfinite
  have : Finite (layer (classicalSha W) 1) := Finite.of_equiv _ (firstLayerEquiv e)
  have hf : {x : classicalSha W | (2 : ℕ) • x = 0}.Finite := Set.finite_coe_iff.mp
    (inferInstanceAs (Finite (layer (classicalSha W) 1)))
  obtain ⟨c, hc, hr⟩ := exists_primary_pairing_of_full_pairing hT hf b ha D hD hrad
  let f : Pairing (twoPrimary W.tateShafarevich) :=
    { toFun := fun x => (c (e x)).comp e.toAddMonoidHom
      map_zero' := by
        apply AddMonoidHom.ext
        intro y
        change c (e 0) (e y) = 0
        rw [map_zero, map_zero, AddMonoidHom.zero_apply]
      map_add' := by
        intro x y
        apply AddMonoidHom.ext
        intro z
        change c (e (x + y)) (e z) = c (e x) (e z) + c (e y) (e z)
        rw [map_add, map_add, AddMonoidHom.add_apply] }
  refine ⟨f, fun x => hc (e x), fun x => ?_⟩
  rw [← equiv_mem_divisibleInside e x, ← hr (e x)]
  constructor
  · intro hx y
    obtain ⟨z, rfl⟩ := e.surjective y
    exact hx z
  · intro hx y
    exact hx (e y)

end BSDClassicalShaPairing

#print axioms BSDClassicalShaPairing.primaryShaEquiv
#print axioms BSDClassicalShaPairing.exists_registered_pairing_of_classical
