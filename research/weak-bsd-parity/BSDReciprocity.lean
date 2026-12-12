import BSDSelmerBounds

/-! Recover the required dimension from the lifting of annihilators. -/
namespace BSDReciprocity
open Module
local notation "F" => ZMod 2

theorem rank_of_lifting {U V : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (a : U →ₗ[F] V) (b : U →ₗ[F] Dual F V)
    (hrec : ∀ u, b u (a u) = 0)
    (hlift : ∀ y : Dual F V, (∀ u, y (a u) = 0) → ∃ u, a u = 0 ∧ b u = y) :
    finrank F U = finrank F V + finrank F (a.ker ⊓ b.ker : Submodule F U) := by
  let g := b.domRestrict a.ker
  have hg : g.range = a.range.dualAnnihilator := by
    ext y
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · rintro ⟨x,rfl⟩ _ ⟨z,rfl⟩
      have he := hrec (x.val + z)
      rw [map_add, map_add, LinearMap.mem_ker.mp x.property, zero_add,
        LinearMap.add_apply, hrec, add_zero] at he
      exact he
    · intro hy
      obtain ⟨u,hu,hb⟩ := hlift y (fun u => hy _ ⟨u,rfl⟩)
      exact ⟨⟨u,hu⟩,hb⟩
  have hk : g.ker.map a.ker.subtype = a.ker ⊓ b.ker := by
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · rintro ⟨ha,hb⟩
      exact ⟨⟨u,ha⟩,hb,rfl⟩
  have h₁ := LinearMap.finrank_range_add_finrank_ker g
  rw [hg, ← Submodule.finrank_map_subtype_eq a.ker g.ker, hk] at h₁
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq a.range
  have h₃ := LinearMap.finrank_range_add_finrank_ker a
  omega

end BSDReciprocity
#print axioms BSDReciprocity.rank_of_lifting
