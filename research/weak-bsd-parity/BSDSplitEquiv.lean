import BSDHilbertForm

/-! At an odd finite place the two descent coordinates exhaust the product of square classes. -/
namespace BSDSplitEquiv
open BSDCharacterCount BSDHilbertForm BSDSplitAdditive
open scoped Padic
open BSDSplitCharacter BSDSplitKummerCoordinate
open BSDTwoKummer WeierstrassCurve Affine BSDSplitCubic
open BSDQuadraticCharacters BSDSplitConic BSDContinuousCohomology CategoryTheory TopRep
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] (W : Affine K) [W.IsElliptic]
local notation "Ω" => AlgebraicClosure K
local notation "i" => (algebraMap K Ω)
local notation "G" => (Ω ≃ₐ[K] Ω)
local notation "F" => ZMod 2
local notation "B" => Multiplicative F
variable {a b c : K} (hW : W = model a b c) (hab : a ≠ b)
local notation "V" => (model (i a) (i b) (i c))
local instance : TopologicalSpace B := ⊥
local instance : DiscreteTopology B := ⟨rfl⟩
local notation "D" => (Chars G × Chars G)

include hW in
theorem characters_inject : Nonempty (D ↪ H1 W) := by
  obtain ⟨e⟩ := BSDThreeCoordinates.model (BSDFourPoints.card W) (BSDOrbitCohomology.two W)
  let z (x : D) (g : G) := ((x.1.val g).toAdd, (x.2.val g).toAdd)
  let j (x : D) : cocycles W := by
    refine ⟨fun g => (e.symm (z x g)).val, ?_, fun g => (e.symm (z x g)).property, ?_⟩
    · have hz : Continuous (z x) :=
        ((continuous_of_discreteTopology (f := Multiplicative.toAdd)).comp x.1.property).prodMk
        ((continuous_of_discreteTopology (f := Multiplicative.toAdd)).comp x.2.property)
      exact (continuous_of_discreteTopology (f := fun v => (e.symm v).val)).comp hz
    · intro g h
      have he (s t : G) : z x (s*t) = z x s + z x t := by
        unfold z
        rw [map_mul x.1.val, map_mul x.2.val]
        rfl
      exact (congrArg (fun a : TwoPoints W => a.val)
        ((congrArg e.symm (he g h)).trans (map_add e.symm _ _))).trans
        (congrArg ((e.symm (z x g)).val + ·)
          (BSDSplitCharacter.fixed W hW g (e.symm (z x h))).symm)
  refine ⟨⟨fun x => classOf W (j x),?_⟩⟩
  intro x y h
  have he := class_injective W hW h
  have hz (g : G) : z x g = z y g := e.symm.injective (Subtype.ext
    (congrFun (congrArg Subtype.val he) g))
  apply Prod.ext
  · apply Subtype.ext
    ext g
    exact Multiplicative.toAdd.injective (congrArg Prod.fst (hz g))
  · apply Subtype.ext
    ext g
    exact Multiplicative.toAdd.injective (congrArg Prod.snd (hz g))

theorem bijective {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (e : K ≃+* ℚ_[p]) :
    Function.Bijective (pair W hW hab) := by
  obtain ⟨hf,hc⟩ := BSDSquareBound.padic hp e K
  let : Finite (Sq K) := hf
  let := Finite.of_injective _ (BSDSplitAdditive.injective W hW hab)
  obtain ⟨j⟩ := characters_inject W hW
  have h₁ := Nat.card_le_card_of_injective j j.injective
  have h₂ := Nat.card_le_card_of_injective _ (BSDSplitAdditive.injective W hW hab)
  have ht : 4 ≤ Nat.card (Chars G) := BSDFourCharacters.chars_lower hp e
  have hu : Nat.card (Sq K) ≤ 4 := hc
  let := Fintype.ofFinite (H1 W)
  let := Fintype.ofFinite (Sq K)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨BSDSplitAdditive.injective W hW hab,?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  apply le_antisymm h₂
  rw [Nat.card_prod] at h₁ ⊢
  exact le_trans (Nat.mul_le_mul (hu.trans ht) (hu.trans ht)) h₁

end BSDSplitEquiv
#print axioms BSDSplitEquiv.bijective
