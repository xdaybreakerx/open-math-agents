import BSDOrbitCohomology

/-! Local cohomology is bounded by the square of the size of rational two-torsion. -/
namespace BSDOrbitDimension
open MulAction BSDTwoKummer BSDThreeCoordinates BSDOrbitCohomology WeierstrassCurve
open scoped Classical Padic

section
variable {G I : Type*} [Group G] [MulAction G I] [Finite I]
local notation "O" => orbitRel.Quotient G I

theorem orbit_bound (hi : Nat.card I = 3) (k : ℕ) (hk : 1 ≤ k)
    (h₂ : ∀ t : I, (∀ g : G, g • t = t) → 2 ≤ k)
    (h₄ : (∀ (t : I) (g : G), g • t = t) → 4 ≤ k) :
    4 ^ Nat.card O ≤ k^2 * 4 := by
  let π : I → O := Quotient.mk _
  let := Fintype.ofFinite I
  let := Fintype.ofFinite O
  have hs : Function.Surjective π := Quotient.mk_surjective
  have he : Nat.card O ≤ 3 := (Nat.card_le_card_of_surjective π hs).trans_eq hi
  by_cases h : Nat.card O = 3
  · have hj : Function.Injective π := by
      refine ((Fintype.bijective_iff_surjective_and_card π).mpr ?_).injective
      exact ⟨hs,by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hi, h]⟩
    have hm := h₄ (fun t g => hj orbitRel.Quotient.quotient_smul_eq)
    rw [h]
    exact (show 4^3 ≤ 4^2*4 by decide).trans (by gcongr)
  by_cases hf : ∃ t : I, ∀ g : G, g • t = t
  · obtain ⟨t,ht⟩ := hf
    have hm := h₂ t ht
    exact (show 4 ^ Nat.card O ≤ 4^2 by gcongr <;> omega).trans
      ((show 4^2 ≤ 2^2*4 by decide).trans (by gcongr))
  push Not at hf
  have hm : ∑ _ : O, 2 ≤ (Finset.univ : Finset I).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum (fun q _ => ?_)
    obtain ⟨t,rfl⟩ := hs q
    obtain ⟨g,hg⟩ := hf t
    have hq : π (g • t) = π t := orbitRel.Quotient.quotient_smul_eq
    exact (show 2 ≤ ({g • t,t} : Finset I).card by simp [hg]).trans
      (Finset.card_le_card (by simp [Finset.insert_subset_iff,hq]))
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at hm
  exact (show 4 ^ Nat.card O ≤ 4^1 by gcongr <;> omega).trans
    ((show 4^1 ≤ 1^2*4 by decide).trans (by gcongr))
end

variable {K : Type*} [Field K] [CharZero K] (W : Affine K) [W.IsElliptic]
local notation "G" => Field.absoluteGaloisGroup K
local notation "M" => (TwoPoints W)
local notation "I" => (Pts M)
local notation "T" => {P : W.Point // (2 : ℕ) • P = 0}
local notation "R" => {x : M // Subtype.val x ∈ Fixed W}

theorem upper {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (e : K ≃+* ℚ_[p]) :
    Nat.card (H1 W) ≤ (Nat.card T)^2 := by
  let : Finite M := Nat.finite_of_card_ne_zero (by rw [BSDFourPoints.card]; decide)
  let : Finite T := BSDContinuousCohomology.elliptic_two_torsion_finite W
  let j : R → T := fun x =>
    ⟨(pointEquivFixed W).symm ⟨x.val.val,x.property⟩, by
      rw [← map_nsmul, show (2 : ℕ) • (⟨x.val.val,x.property⟩ : Fixed W) = 0 from
        Subtype.ext x.val.property, map_zero]⟩
  have hj : Function.Injective j := by
    intro x y h
    have hh : (⟨x.val.val,x.property⟩ : Fixed W) = ⟨y.val.val,y.property⟩ :=
      (pointEquivFixed W).symm.injective (congrArg (fun a : T => a.val) h)
    exact Subtype.ext (Subtype.ext (congrArg (fun a : Fixed W => a.val) hh))
  have hle := Nat.card_le_card_of_injective j hj
  let z : R := ⟨0, (Fixed W).zero_mem⟩
  have hfix (t : I) (ht : ∀ g : G, g • t = t) : t.val.val ∈ Fixed W :=
    fun g => congrArg (fun x : I => x.val.val) (ht g)
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 4)
  refine (count W hp e).trans (@orbit_bound G I _ _ _ (three (BSDFourPoints.card W)) _ ?_ ?_ ?_)
  · let : Nonempty R := ⟨z⟩
    exact Nat.card_pos.trans_le hle
  · intro t ht
    let y : R := ⟨t.val,hfix t ht⟩
    have hn : y ≠ z := fun he => t.property (congrArg Subtype.val he)
    let : Nontrivial R := ⟨y,z,hn⟩
    let := Fintype.ofFinite R
    rw [Nat.card_eq_fintype_card] at hle
    exact (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance).trans_le hle
  · intro ht
    rw [← BSDFourPoints.card W]
    apply le_trans _ hle
    let f : M → R := fun x => ⟨x, by
      by_cases hx : x = 0
      · subst x; exact z.property
      exact hfix ⟨x,hx⟩ (ht _)⟩
    exact Nat.card_le_card_of_injective f (fun _ _ h => congrArg Subtype.val h)

end BSDOrbitDimension
#print axioms BSDOrbitDimension.upper
