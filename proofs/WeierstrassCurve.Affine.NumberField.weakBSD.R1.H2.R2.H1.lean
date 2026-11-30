import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2

namespace A9Sha

theorem torsion_stable {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}) :
    ∃ N, ∀ n, N ≤ n → Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : A // (2 ^ (n + 1) : ℕ) • x = 0} = Nat.card {x : A // (2 ^ n : ℕ) • x = 0} := by
  classical
  have := Fintype.ofFinite {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}
  let f : {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} → ℕ := fun t => Nat.find t.2
  refine ⟨Finset.univ.sup f, fun n hn => ?_⟩
  have mono : ∀ (x : A) (m k : ℕ), m ≤ k → (2 ^ m : ℕ) • x = 0 → (2 ^ k : ℕ) • x = 0 := by
    intro x m k hmk h
    rw [← Nat.sub_add_cancel hmk, pow_add, mul_smul, h, smul_zero]
  have key : ∀ x : A, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) → (2 ^ n : ℕ) • x = 0 := by
    intro x hx
    have h1 : f ⟨x, hx⟩ ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ _)
    exact mono x _ n (h1.trans hn) (Nat.find_spec hx)
  constructor
  · have : Finite {x : A // (2 ^ n : ℕ) • x = 0} :=
      Finite.of_injective
        (fun y => (⟨y.1, n, y.2⟩ : {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}))
        (fun a b h => Subtype.ext (Subtype.mk.inj h))
    have : Nonempty {x : A // (2 ^ n : ℕ) • x = 0} := ⟨⟨0, smul_zero _⟩⟩
    exact Nat.card_pos.ne'
  · exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
      ⟨fun h => key x ⟨_, h⟩, fun h => mono x n (n + 1) (by omega) h⟩))

end A9Sha

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2.H1 := by
  intro hfin K _ _ _ E _
  obtain ⟨N, hN⟩ := A9Sha.torsion_stable (hfin K E)
  exact ⟨N, fun n hn => hN n hn⟩
