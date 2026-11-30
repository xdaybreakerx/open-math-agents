import BSDGoodReductionPoints
import BSDResidueFieldNorm
import BSDResidueDiscriminant
import BSDRamifiedPadic
import BSDValuedReductionPoints

/-! The norm index for a good integral model when the quadratic extension
has the same residue field and conjugation is trivial on reduction. -/

namespace BSDRamifiedPointNorm

open WeierstrassCurve Affine BSDQuadraticNorm BSDGoodReductionPoints
open scoped Padic Classical

variable {p : ℕ} [Fact p.Prime]

local notation "I" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "res" => (PadicInt.toZMod : I →+* ZMod p)

private theorem residue_two_ne_zero (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
  exact hp (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left (Fact.out : p.Prime).ne_one)

/-- For a good integral model, compatible reduction to the same residue
curve identifies the norm quotient's size with the size of its two-torsion. -/
theorem card_pointNormQuotient_of_trivial_residue_action {L : Type*} [Field L] [Algebra K L]
    [IsGalois K L] (W : Affine I) [(W.map res).IsElliptic] (hp : p ≠ 2)
    (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1) (hgen : ∀ τ : L ≃ₐ[K] L, τ = 1 ∨ τ = σ)
    (reduce : ((W.map (algebraMap I K))⁄L).Point →+ (W.map res).Point)
    (hbase : ∀ P, reduce (Point.map (W' := W.map (algebraMap I K)) (Algebra.ofId K L) P) =
      reductionHom W P)
    (hσred : ∀ P, reduce (Point.map (W' := W.map (algebraMap I K)) σ.toAlgHom P) = reduce P) :
    Nat.card ((W.map (algebraMap I K)).Point ⧸
      (pointNorm (W.map (algebraMap I K)) σ hσ hgen).range) =
        Nat.card {P : (W.map res).Point // (2 : ℕ) • P = 0} := by
  have hhalf := (two_nsmul_bijective_on_reduction_kernel W hp).surjective
  have hsurj := reductionHom_surjective W
  rw [pointNorm_range_eq_doubles_of_trivial_residue_action _ σ hσ hgen (reductionHom W)
    reduce hbase hσred hsurj hhalf]
  exact (Nat.card_congr (quotientDoublesEquivOfReduction (reductionHom W) hsurj hhalf).toEquiv).trans
    card_quotientDoubles_eq_card_twoTorsion

/-- At odd primes a good integral model has positive norm-index sign
exactly when its residue discriminant is a square, under compatible reduction. -/
theorem isSquare_discriminant_iff_pointNormSign {L : Type*} [Field L] [Algebra K L]
    [IsGalois K L] (W : Affine I) [(W.map res).IsElliptic] (hp : p ≠ 2)
    (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1) (hgen : ∀ τ : L ≃ₐ[K] L, τ = 1 ∨ τ = σ)
    (reduce : ((W.map (algebraMap I K))⁄L).Point →+ (W.map res).Point)
    (hbase : ∀ P, reduce (Point.map (W' := W.map (algebraMap I K)) (Algebra.ofId K L) P) =
      reductionHom W P)
    (hσred : ∀ P, reduce (Point.map (W' := W.map (algebraMap I K)) σ.toAlgHom P) = reduce P) :
    IsSquare (res W.Δ) ↔ (-1 : ℤ) ^ Nat.log 2 (Nat.card ((W.map (algebraMap I K)).Point ⧸
      (pointNorm (W.map (algebraMap I K)) σ hσ hgen).range)) = 1 := by
  rw [card_pointNormQuotient_of_trivial_residue_action W hp σ hσ hgen reduce hbase hσred, ← map_Δ]
  exact BSDResidueDiscriminant.isSquare_ellipticDiscriminant_iff _ (residue_two_ne_zero hp)

private theorem sign_eq_of_one_iff {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (h : a = 1 ↔ b = 1) : a = b := by
  rcases ha with ha | ha
  · exact ha.trans (h.mp ha).symm
  · exact ha.trans ((hb.resolve_left (fun he => by have := h.mpr he; omega)).symm)

/-- The residue character of the discriminant is the ramified Hilbert
factor for the negative discriminant times the residue character of `-1`. -/
theorem ramified_hilbertFactor_eq_discriminantCharacter (W : Affine I) [(W.map res).IsElliptic] (hp : p ≠ 2)
    (a b : Kˣ) (ha : (a : K) = algebraMap I K (-W.Δ)) (u : Iˣ)
    (hb : (b : K) = (p : K) * algebraMap I K (u : I)) :
    quadraticChar (ZMod p) (-1) * ((BSDPadicHilbertNorm.oddSymbol a b : ℤˣ) : ℤ) =
      quadraticChar (ZMod p) (res W.Δ) := by
  have hΔ : res W.Δ ≠ 0 := by rw [← map_Δ]; exact (W.map res).isUnit_Δ.ne_zero
  have hneg : res (-W.Δ) ≠ 0 := by rwa [map_neg, neg_ne_zero]
  have hunit : IsUnit (-W.Δ) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
    exact hneg
  have hH : ((BSDPadicHilbertNorm.oddSymbol a b : ℤˣ) : ℤ) = quadraticChar (ZMod p) (res (-W.Δ)) := by
    refine sign_eq_of_one_iff ?_ (quadraticChar_dichotomy hneg) ?_
    · rcases Int.units_eq_one_or (BSDPadicHilbertNorm.oddSymbol a b) with h | h
      · exact Or.inl (congrArg Units.val h)
      · exact Or.inr (congrArg Units.val h)
    · calc
        _ ↔ BSDPadicHilbertNorm.oddSymbol a b = 1 := Units.ext_iff.symm
        _ ↔ _ := by
          rw [BSDPadicHilbertNorm.oddSymbol_one_iff hp, ha, hb, quadraticChar_one_iff_isSquare hneg]
          change BSDPadicHilbertNorm.RepresentsNorm ((-W.Δ : I) : K) ((p : K)*((u : I) : K)) ↔
            IsSquare (res (-W.Δ))
          simpa only [IsUnit.unit_spec] using BSDPadicHilbertNorm.unit_norm_uniformizer_iff hp hunit.unit u
  rw [hH, ← map_mul, map_neg, neg_mul_neg, one_mul]

/-- At a good odd prime and for a uniformizer times a unit, the norm
index sign equals the negative-discriminant Hilbert factor times the
quadratic character of `-1` in the residue field. -/
theorem pointNormSign_eq_ramified_hilbertFactor {L : Type*} [Field L] [Algebra K L]
    [IsGalois K L] (W : Affine I) [(W.map res).IsElliptic] (hp : p ≠ 2)
    (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1) (hgen : ∀ τ : L ≃ₐ[K] L, τ = 1 ∨ τ = σ)
    (reduce : ((W.map (algebraMap I K))⁄L).Point →+ (W.map res).Point)
    (hbase : ∀ P, reduce (Point.map (W' := W.map (algebraMap I K)) (Algebra.ofId K L) P) =
      reductionHom W P)
    (hσred : ∀ P, reduce (Point.map (W' := W.map (algebraMap I K)) σ.toAlgHom P) = reduce P)
    (a b : Kˣ) (ha : (a : K) = algebraMap I K (-W.Δ)) (u : Iˣ)
    (hb : (b : K) = (p : K) * algebraMap I K (u : I)) :
    (-1 : ℤ) ^ Nat.log 2 (Nat.card ((W.map (algebraMap I K)).Point ⧸
      (pointNorm (W.map (algebraMap I K)) σ hσ hgen).range)) =
        quadraticChar (ZMod p) (-1) * ((BSDPadicHilbertNorm.oddSymbol a b : ℤˣ) : ℤ) := by
  rw [card_pointNormQuotient_of_trivial_residue_action W hp σ hσ hgen reduce hbase hσred,
    ramified_hilbertFactor_eq_discriminantCharacter W hp a b ha u hb, ← map_Δ]
  exact (BSDResidueDiscriminant.ellipticDiscriminant_character_eq _ (residue_two_ne_zero hp)).symm

section RamifiedModel

open BSDRamifiedPadic BSDUnramifiedPadic

noncomputable local instance (priority := 2000) ramifiedDecidableEq (u : ℤ_[p]ˣ) :
    DecidableEq (Extension (radicand u)) := fun a b => Classical.propDecidable (a = b)

variable (u : ℤ_[p]ˣ)

local notation "R" => (valuationRing (p := p) u)
local notation "L" => (BSDUnramifiedPadic.Extension (radicand (p := p) u))

include u

private noncomputable def integralBase : I →+* R :=
  (integersEquivValuationRing u).toRingHom.comp (algebraMap I (Integers (radicand u)))

private theorem integralBase_embedding (a : I) :
    (integralBase u a : L) = algebraMap K L (algebraMap I K a) := rfl

private theorem integralBase_reduction (a : I) : valuationRingReduction u (integralBase u a) = res a := by
  change BSDRamifiedPadic.reduction u ((integersEquivValuationRing u).symm
    (integersEquivValuationRing u (algebraMap I (Integers (radicand u)) a))) = res a
  rw [RingEquiv.symm_apply_apply]
  rfl

private theorem integralModel_map_field (W : Affine I) :
    (W.map (integralBase u)).map (algebraMap R L) = (W.map (algebraMap I K))⁄L := by
  apply WeierstrassCurve.ext <;> exact integralBase_embedding u _

private theorem integralModel_map_residue (W : Affine I) :
    (W.map (integralBase u)).map (valuationRingReduction u) = W.map res := by
  apply WeierstrassCurve.ext <;> exact integralBase_reduction u _

/-- Reduce a ramified-extension point in affine coordinates, taking a
nonintegral point to the point at infinity. -/
noncomputable def reduceRamifiedPoint (W : Affine I) [(W.map res).IsElliptic] :
    ((W.map (algebraMap I K))⁄L).Point → (W.map res).Point
  | .zero => .zero
  | .some x y h => by
    by_cases hi : x ∈ R ∧ y ∈ R
    · let x' : R := ⟨x, hi.1⟩
      let y' : R := ⟨y, hi.2⟩
      let j : R →+* L := algebraMap R L
      let V := W.map (integralBase u)
      have he : (V.map j).Equation (j x') (j y') := (integralModel_map_field u W).symm ▸ h.1
      have hE := (V.map_equation (f := j) (fun _ _ he => Subtype.ext he) x' y').mp he
      exact Point.mk (integralModel_map_residue u W ▸ hE.map (valuationRingReduction u))
    · exact 0

/-- Reduction of ramified-extension points agrees with the verified
base-field reduction on every point defined over the base. -/
theorem reduceRamifiedPoint_baseChange (W : Affine I) [(W.map res).IsElliptic]
    (P : (W.map (algebraMap I K)).Point) :
    reduceRamifiedPoint u W (Point.map (W' := W.map (algebraMap I K)) (Algebra.ofId K L) P) =
      reducePoint W P := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hmem : (algebraMap K L x ∈ R ∧ algebraMap K L y ∈ R) ↔ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
      rw [algebraMap_mem_valuationRing_iff, algebraMap_mem_valuationRing_iff]
    by_cases hi : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1
    · have hr := hmem.mpr hi
      change reduceRamifiedPoint u W (.some (algebraMap K L x) (algebraMap K L y) _) = _
      simp only [reduceRamifiedPoint, reducePoint, dif_pos hi, dif_pos hr, Point.mk, Point.some.injEq]
      constructor <;> rw [valuationRingReduction_apply] <;> rfl
    · have hr : ¬(algebraMap K L x ∈ R ∧ algebraMap K L y ∈ R) := fun h => hi (hmem.mp h)
      change reduceRamifiedPoint u W (.some (algebraMap K L x) (algebraMap K L y) _) = _
      simp only [reduceRamifiedPoint, reducePoint, dif_neg hi, dif_neg hr]
      rfl

/-- Conjugation fixes the reduction of every point over the ramified field. -/
theorem reduceRamifiedPoint_conjugation (W : Affine I) [(W.map res).IsElliptic]
    (P : ((W.map (algebraMap I K))⁄L).Point) :
    reduceRamifiedPoint u W (Point.map (W' := W.map (algebraMap I K))
      (conjugation (algebraMap I K (radicand u))).toAlgHom P) = reduceRamifiedPoint u W P := by
  cases P with
  | zero => rfl
  | some x y h =>
    let σ := conjugation (algebraMap I K (radicand u))
    change reduceRamifiedPoint u W (.some (σ x) (σ y) _) = _
    have hmem : (σ x ∈ R ∧ σ y ∈ R) ↔ x ∈ R ∧ y ∈ R := by
      rw [show σ x ∈ R ↔ x ∈ R from conjugation_mem_valuationRing_iff u x,
        show σ y ∈ R ↔ y ∈ R from conjugation_mem_valuationRing_iff u y]
    by_cases hi : x ∈ R ∧ y ∈ R
    · have hr := hmem.mpr hi
      simp only [reduceRamifiedPoint, dif_pos hi, dif_pos hr, Point.mk, Point.some.injEq]
      constructor <;> rw [valuationRingReduction_apply, valuationRingReduction_apply] <;>
        apply congrArg res (Subtype.ext _)
      · change (star x).re = x.re
        simp [QuadraticAlgebra.re_star]
      · change (star y).re = y.re
        simp [QuadraticAlgebra.re_star]
    · have hr : ¬(σ x ∈ R ∧ σ y ∈ R) := fun h => hi (hmem.mp h)
      simp only [reduceRamifiedPoint, dif_neg hi, dif_neg hr]

set_option maxHeartbeats 800000 in
/-- Point reduction is additive over the ramified quadratic field. -/
theorem reduceRamifiedPoint_add (W : Affine I) [(W.map res).IsElliptic]
    (P Q : ((W.map (algebraMap I K))⁄L).Point) :
    reduceRamifiedPoint u W (P+Q) = reduceRamifiedPoint u W P + reduceRamifiedPoint u W Q := by
  let : NormedField L := spectralNorm.normedField K L
  have hn : IsNonarchimedean (spectralNorm K L) := isNonarchimedean_spectralNorm
  let : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hn
  have hO : BSDValuedReductionPoints.Integers L = R :=
    SetLike.ext (spectralNorm_le_one_iff u)
  have hf : Function.Surjective (valuationRingReduction u) :=
    (BSDRamifiedPadic.reduction_surjective u).comp (integersEquivValuationRing u).symm.surjective
  refine BSDValuedReductionPoints.add_of_coordinates _ hO _ hf (W.map (integralBase u)) _ _
    (integralModel_map_field u W) (integralModel_map_residue u W) (reduceRamifiedPoint u W) rfl ?_ ?_ P Q
  · intro a b h
    let V := W.map (integralBase u)
    have hV : (V.map (algebraMap R L)).Equation (algebraMap R L a) (algebraMap R L b) :=
      (integralModel_map_field u W).symm ▸ h.1
    have hE := (V.map_equation (FaithfulSMul.algebraMap_injective R L) a b).mp hV
    have hbar : (W.map res).Equation (valuationRingReduction u a) (valuationRingReduction u b) :=
      integralModel_map_residue u W ▸ hE.map (valuationRingReduction u)
    have hi : algebraMap R L a ∈ R ∧ algebraMap R L b ∈ R := ⟨a.property, b.property⟩
    simp only [reduceRamifiedPoint, dif_pos hi, Point.mk]
    exact ⟨equation_iff_nonsingular.mp hbar, rfl⟩
  · intro x y h hi
    simp only [reduceRamifiedPoint, dif_neg hi]

/-- The additive reduction homomorphism over the ramified quadratic field. -/
noncomputable def ramifiedReductionHom (W : Affine I) [(W.map res).IsElliptic] :
    ((W.map (algebraMap I K))⁄L).Point →+ (W.map res).Point where
  toFun := reduceRamifiedPoint u W
  map_zero' := rfl
  map_add' := reduceRamifiedPoint_add u W

set_option maxHeartbeats 800000 in
/-- Over a good model at an odd prime, the norm image from a ramified
quadratic extension is the subgroup of doubles. -/
theorem pointNorm_range_eq_doubles_of_squareRoot {M : Type*} [Field M] [Algebra K M]
    [Algebra.IsQuadraticExtension K M] [IsGalois K M] [DecidableEq M]
    (W : Affine I) [(W.map res).IsElliptic] (hp : p ≠ 2)
    (r : M) (hr : r^2 = algebraMap K M (algebraMap I K (radicand u)))
    (τ : M ≃ₐ[K] M) (hτ : τ*τ = 1) (hgen : ∀ ψ : M ≃ₐ[K] M, ψ = 1 ∨ ψ = τ)
    (hneg : τ r = -r) :
    let V := W.map (algebraMap I K)
    (pointNorm V τ hτ hgen).range = (nsmulAddMonoidHom (2 : ℕ) : V.Point →+ V.Point).range := by
  let d := algebraMap I K (radicand u)
  let σ := conjugation d
  let e := algEquivOfSquareRoot d r hr
  let V := W.map (algebraMap I K)
  change (pointNorm V τ hτ hgen).range = _
  rw [← pointNorm_range_eq_of_algEquiv V e σ (conjugation_sq d) (conjugation_generates d two_ne_zero)
    τ hτ hgen (algEquivOfSquareRoot_conjugation d r hr τ hneg)]
  have hbase : ∀ P, ramifiedReductionHom u W (Point.map (W' := V) (Algebra.ofId K L) P) =
      reductionHom W P := reduceRamifiedPoint_baseChange u W
  have hσ : ∀ P, ramifiedReductionHom u W (Point.map (W' := V) σ.toAlgHom P) =
      ramifiedReductionHom u W P := reduceRamifiedPoint_conjugation u W
  exact pointNorm_range_eq_doubles_of_trivial_residue_action V σ (conjugation_sq d)
    (conjugation_generates d two_ne_zero) (reductionHom W) (ramifiedReductionHom u W)
    hbase hσ (reductionHom_surjective W) (two_nsmul_bijective_on_reduction_kernel W hp).surjective

set_option maxHeartbeats 800000 in
/-- The local point norm sign formula for the actual ramified quadratic
extension generated by the square root of a uniformizer times a unit. -/
theorem pointNormSign_eq_ramified_hilbertFactor_of_unit (W : Affine I) [(W.map res).IsElliptic]
    (hp : p ≠ 2) (a b : Kˣ) (ha : (a : K) = algebraMap I K (-W.Δ))
    (hb : (b : K) = (p : K) * algebraMap I K u.val) :
    let d := algebraMap I K (radicand u)
    let n := pointNorm (W.map (algebraMap I K)) (conjugation d) (conjugation_sq d)
      (conjugation_generates d two_ne_zero)
    (-1 : ℤ) ^ Nat.log 2 (Nat.card ((W.map (algebraMap I K)).Point ⧸ n.range)) =
      quadraticChar (ZMod p) (-1) * ((BSDPadicHilbertNorm.oddSymbol a b : ℤˣ) : ℤ) := by
  let d := algebraMap I K (radicand u)
  let σ := conjugation d
  have hbase : ∀ P, ramifiedReductionHom u W (Point.map (W' := W.map (algebraMap I K))
      (Algebra.ofId K L) P) = reductionHom W P := reduceRamifiedPoint_baseChange u W
  have hσ : ∀ P, ramifiedReductionHom u W (Point.map (W' := W.map (algebraMap I K))
      σ.toAlgHom P) = ramifiedReductionHom u W P := reduceRamifiedPoint_conjugation u W
  exact pointNormSign_eq_ramified_hilbertFactor W hp σ (conjugation_sq d)
    (conjugation_generates d two_ne_zero) (ramifiedReductionHom u W) hbase hσ a b ha u hb

end RamifiedModel

end BSDRamifiedPointNorm

#print axioms BSDRamifiedPointNorm.card_pointNormQuotient_of_trivial_residue_action
#print axioms BSDRamifiedPointNorm.isSquare_discriminant_iff_pointNormSign
#print axioms BSDRamifiedPointNorm.pointNormSign_eq_ramified_hilbertFactor
#print axioms BSDRamifiedPointNorm.reduceRamifiedPoint_baseChange
#print axioms BSDRamifiedPointNorm.reduceRamifiedPoint_conjugation
#print axioms BSDRamifiedPointNorm.pointNorm_range_eq_doubles_of_squareRoot
#print axioms BSDRamifiedPointNorm.pointNormSign_eq_ramified_hilbertFactor_of_unit
