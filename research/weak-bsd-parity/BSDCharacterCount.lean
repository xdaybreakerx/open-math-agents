import BSDSquareBound

/-! Continuous quadratic characters at odd finite places. -/
namespace BSDCharacterCount
open BSDQuadraticCharacters
open scoped Classical Padic

local notation "B" => Multiplicative (ZMod 2)
local instance : TopologicalSpace B := ⊥
local instance : DiscreteTopology B := ⟨rfl⟩

abbrev Chars (G : Type*) [Group G] [TopologicalSpace G] := {χ : G →* B // Continuous χ}

variable {K : Type*} [Field K] [CharZero K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => (Ω ≃ₐ[K] Ω)

theorem upper {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (e : K ≃+* ℚ_[p])
    (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    Finite (Chars H) ∧ Nat.card (Chars H) ≤ 4 := by
  let E := IntermediateField.fixedField H
  have he : E.fixingSubgroup = H := by
    let U : OpenSubgroup G := ⟨H,ho⟩
    let C : ClosedSubgroup G := ⟨U.toSubgroup,U.isClosed⟩
    exact InfiniteGalois.fixingSubgroup_fixedField C
  have : FiniteDimensional K E := (InfiniteGalois.isOpen_iff_finite E).mp (by rw [he]; exact ho)
  rw [← he]
  let j := E.fixingSubgroupEquiv.symm
  obtain ⟨hf,hc⟩ := BSDSquareBound.padic hp e E
  obtain ⟨i⟩ := continuous_characters_embed_in_square_classes (F := E) (L := Ω)
  let f : Chars E.fixingSubgroup → SquareClasses E := fun χ =>
    i ⟨χ.val.comp j.toMonoidHom, χ.property.comp (continuous_to_fixing_subgroup E)⟩
  have hi : Function.Injective f := by
    intro χ ψ h
    have heq := congrArg Subtype.val (i.injective h)
    apply Subtype.ext
    ext g
    obtain ⟨g,rfl⟩ := j.surjective g
    exact DFunLike.congr_fun heq g
  exact ⟨Finite.of_injective f hi, (Nat.card_le_card_of_injective f hi).trans hc⟩

theorem from_unit (a : Kˣ) : ∃ χ : Chars G, ∃ b : Ωˣ, Represents χ.val a b := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω a.val) (n := 2) (by decide)
  have hn : x ≠ 0 := by
    intro h
    exact (map_ne_zero (algebraMap K Ω)).mpr a.ne_zero (by rw [← hx,h]; norm_num)
  have alt (g : G) : g x = x ∨ g x = -x := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [← map_pow,hx,g.commutes])
  have ne : -x ≠ x := fun h => hn ((mul_eq_zero.mp
    (show (2 : Ω)*x = 0 by linear_combination -h)).resolve_left two_ne_zero)
  let m : B := Multiplicative.ofAdd 1
  let c (z : Ω) : B := if z = x then 1 else m
  let χ : G →* B := {
    toFun := fun g => c (g x)
    map_one' := if_pos rfl
    map_mul' := by
      intro g h
      rw [AlgEquiv.mul_apply]
      rcases alt h with hh|hh <;> rcases alt g with hg|hg <;>
        simp [hh, hg, c, ne, quadratic_mul_self] }
  have hc : Continuous χ := by
    let : TopologicalSpace Ω := ⊥
    let : DiscreteTopology Ω := ⟨rfl⟩
    let : ContinuousSMul G Ω := (continuousSMul_iff_stabilizer_isOpen (M := G)).2
      (fun z => stabilizer_isOpen_of_isIntegral (K := K) z)
    exact (continuous_of_discreteTopology (f := c)).comp
      (show Continuous (fun g : G => g • x) from continuous_id.smul continuous_const)
  refine ⟨⟨χ,hc⟩,Units.mk0 x hn,hx,?_⟩
  intro g
  change g x = sign (c (g x)) * x
  have hm : m ≠ 1 := by decide
  rcases alt g with h|h <;> simp [h, c, sign, hm, ne]

end BSDCharacterCount
#print axioms BSDCharacterCount.upper
#print axioms BSDCharacterCount.from_unit
