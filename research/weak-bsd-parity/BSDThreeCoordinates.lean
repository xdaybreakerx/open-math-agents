import BSDFourPoints

/-! Permutation coordinates on two-torsion plus a trivial summand. -/
namespace BSDThreeCoordinates
open scoped Classical
local notation "F" => ZMod 2
variable {M : Type*} [AddCommGroup M]
abbrev Pts (M : Type*) [Zero M] := {x : M // x ≠ 0}

def bit [DecidableEq M] (t x : M) : F := if x = 0 ∨ x = t then 0 else 1

variable [DecidableEq M]
theorem bit_map (e : M ≃+ M) (t x : M) : bit (e t) (e x) = bit t x := by
  simp [bit]

omit [DecidableEq M] in
theorem three (hc : Nat.card M = 4) : Nat.card (Pts M) = 3 := by
  let := Nat.finite_of_card_ne_zero (show Nat.card M ≠ 0 by omega)
  let := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card] at hc
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : M => x = 0)]
  simp [hc]

variable (hc : Nat.card M = 4) (ht : ∀ x : M, (2 : ℕ) • x = 0)

include hc ht in
omit [DecidableEq M] in
theorem model : Nonempty (M ≃+ (F × F)) := by
  let := Nat.finite_of_card_ne_zero (show Nat.card M ≠ 0 by omega)
  let : Module F M := AddCommGroup.zmodModule ht
  have hd : Module.finrank F M = 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod] at hc
    exact Nat.pow_right_injective (by decide +kernel : 2 ≤ 2) hc
  exact ⟨(LinearEquiv.ofFinrankEq (R := F) M (F × F) (by simp [Module.finrank_prod,hd])).toAddEquiv⟩

include hc ht in
theorem bit_add (t : Pts M) (x y : M) : bit t.val (x+y) = bit t.val x + bit t.val y := by
  obtain ⟨e⟩ := model hc ht
  have h : ∀ t x y : F × F, t ≠ 0 →
      bit t (x+y) = bit t x + bit t y := by decide +kernel
  simpa [bit, ← map_add] using h (e t.val) (e x) (e y) (by simpa using t.property)

include hc ht in
theorem bijective :
    Function.Bijective (fun p : M × F => fun t : Pts M => bit t.val p.1 + p.2) := by
  let := Nat.finite_of_card_ne_zero (show Nat.card M ≠ 0 by omega)
  obtain ⟨e⟩ := model hc ht
  let := Fintype.ofFinite M
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ he
    have h : ∀ (x y : F × F) (a b : F),
        (∀ t : F × F, t ≠ 0 → bit t x + a = bit t y + b) → x = y ∧ a = b := by decide +kernel
    have hj := h (e x) (e y) a b (by
      intro t ht
      obtain ⟨z,rfl⟩ := e.surjective t
      simpa [bit] using congrFun he (⟨z,by simpa using ht⟩ : Pts M))
    exact Prod.ext (e.injective hj.1) hj.2
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fun, Nat.card_zmod, three hc, hc]
    decide

end BSDThreeCoordinates
#print axioms BSDThreeCoordinates.bijective
