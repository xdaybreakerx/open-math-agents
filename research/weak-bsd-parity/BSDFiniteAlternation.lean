import BSDRemainingInput

/-! A finite test for parity of successive divisibility layers. -/
namespace BSDFiniteAlternation
open Module

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem parity (a : U →ₗ[F] V) (b : U →ₗ[F] Dual F V)
    (hrec : ∀ u, b u (a u) = 0)
    (hd : finrank F U = finrank F V)
    (hsep : ∀ u, a u = 0 → b u = 0 → u = 0) :
    finrank F a.range % 2 = finrank F (a.domRestrict b.ker).range % 2 := by
  have h : (a.ker ⊓ b.ker : Submodule F U) = ⊥ := by
    apply bot_unique
    rintro u ⟨ha,hb⟩
    exact (Submodule.mem_bot F).mpr (hsep u ha hb)
  have hi : Function.Injective (a.domRestrict b.ker) := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun u hu => Subtype.ext (hsep _ hu u.property)
  have he := BSDCrossPairing.even_mixed a b hrec (by rw [h,finrank_bot,add_zero,hd])
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq a.ker b.ker
  rw [h,finrank_bot,add_zero] at h₁
  have h₂ := Submodule.finrank_quotient_add_finrank (a.ker ⊔ b.ker : Submodule F U)
  have h₃ := LinearMap.finrank_range_add_finrank_ker a
  rw [LinearMap.finrank_range_of_inj hi]
  obtain ⟨k,hk⟩ := he
  omega

section
variable {G : Type*} [AddCommGroup G]

theorem parity_card (f : G →+ V) (g : G →+ Dual F V)
    (hrec : ∀ x, g x (f x) = 0)
    (hd : Nat.card (f.prod g).range = Nat.card V) :
    Nat.log 2 (Nat.card f.range) % 2 = Nat.log 2 (Nat.card (g.ker.map f)) % 2 := by
  let P := (f.prod g).range.toZModSubmodule 2
  let a := (LinearMap.fst F V (Dual F V)).comp P.subtype
  let b := (LinearMap.snd F V (Dual F V)).comp P.subtype
  have he : finrank F P = finrank F V := by
    change Nat.card P = Nat.card V at hd
    rw [Module.natCard_eq_pow_finrank (K := F),Module.natCard_eq_pow_finrank (K := F) (V := V),
      Nat.card_zmod] at hd
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hd
  have hp := parity a b (by
    rintro ⟨_,x,rfl⟩
    exact hrec x) he (fun u ha hb => Subtype.ext (Prod.ext ha hb))
  have ha : a.range.toAddSubgroup = f.range := by
    ext v
    constructor
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨(f.prod g) x,x,rfl⟩,rfl⟩
  have hb : (a.domRestrict b.ker).range.toAddSubgroup = g.ker.map f := by
    ext v
    constructor
    · rintro ⟨⟨⟨_,x,rfl⟩,hx⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨⟨(f.prod g) x,x,rfl⟩,hx⟩,rfl⟩
  rw [← ha,← hb]
  change Nat.log 2 (Nat.card a.range) % 2 = Nat.log 2 (Nat.card (a.domRestrict b.ker).range) % 2
  rw [Module.natCard_eq_pow_finrank (K := F),Module.natCard_eq_pow_finrank (K := F)
    (V := ↥(a.domRestrict b.ker).range),Nat.card_zmod,Nat.log_pow (by decide),Nat.log_pow (by decide)]
  exact hp
end
end BSDFiniteAlternation
#print axioms BSDFiniteAlternation.parity_card
