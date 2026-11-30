import Mathlib

/-! The point norm criterion for a Kummer cocycle shared with a quadratic twist. -/

namespace BSDKummerNorm

open scoped Classical

variable {G A : Type*} [Group G] [AddCommGroup A]

private abbrev act (ρ : G →* Multiplicative (AddAut A)) (g : G) : AddAut A :=
  Multiplicative.toAdd (ρ g)

/-- The conjugation action with the sign reversed outside the quadratic subgroup. -/
noncomputable def twistAct (ρ : G →* Multiplicative (AddAut A)) (H : Subgroup G) (g : G) (P : A) : A :=
  if g ∈ H then act ρ g P else -act ρ g P

private theorem act_mul (ρ : G →* Multiplicative (AddAut A)) (g h : G) (P : A) :
    act ρ (g*h) P = act ρ g (act ρ h P) := by
  simp only [act, map_mul]
  rfl

/-- A base point has a two-Kummer representative in common with the twist
exactly when the point is a norm from the quadratic extension. -/
theorem shared_rep_iff_norm (ρ : G →* Multiplicative (AddAut A)) (H : Subgroup G) (τ : G)
    (hτ : τ ∉ H) (hs : τ*τ ∈ H) (hindex : ∀ g : G, g ∈ H ∨ τ⁻¹*g ∈ H)
    (hhalf : Function.Surjective (fun X : A => (2 : ℕ) • X))
    (P : A) (hP : ∀ g : G, act ρ g P = P) :
    (∃ U V : A, (2 : ℕ) • U = P ∧
      ∀ g : G, act ρ g U - U = twistAct ρ H g V - V) ↔
    ∃ R : A, (∀ g ∈ H, act ρ g R = R) ∧ R + act ρ τ R = P := by
  constructor
  · rintro ⟨U, V, hU, hK⟩
    let R := U - V
    have hR (g : G) (hg : g ∈ H) : act ρ g R = R := by
      have h := hK g
      rw [twistAct, if_pos hg] at h
      change act ρ g (U - V) = U - V
      rw [map_sub]
      linear_combination (norm := abel) h
    have h := hK τ
    rw [twistAct, if_neg hτ] at h
    have he : act ρ τ (U + V) = R := by
      rw [map_add]
      change act ρ τ U + act ρ τ V = U - V
      linear_combination (norm := abel) h
    have h2 : act ρ τ R = U + V := by
      apply (act ρ τ).injective
      rw [← act_mul, hR _ hs, he]
    refine ⟨R, hR, ?_⟩
    rw [h2, ← hU, two_nsmul]
    change U - V + (U + V) = U + U
    abel
  · rintro ⟨R, hR, hN⟩
    obtain ⟨U, hU⟩ := hhalf P
    change (2 : ℕ) • U = P at hU
    let V := U - R
    refine ⟨U, V, hU, fun g => ?_⟩
    by_cases hg : g ∈ H
    · rw [twistAct, if_pos hg]
      change act ρ g U - U = act ρ g (U - R) - (U - R)
      rw [map_sub, hR _ hg]
      abel
    · rw [twistAct, if_neg hg]
      have hg' := (hindex g).resolve_left hg
      have hRg : act ρ g R = act ρ τ R := by
        have he : τ*(τ⁻¹*g) = g := by group
        rw [← he, act_mul, hR _ hg']
      have hUV : U + V = P - R := by
        rw [← hU, two_nsmul]
        change U + (U - R) = U + U - R
        abel
      have he : act ρ g (U+V) = R := by
        rw [hUV, map_sub, hP g, hRg, ← hN]
        abel
      have he' : act ρ g U + act ρ g V = U - V := by
        rw [← map_add, he]
        change R = U - (U - R)
        abel
      linear_combination (norm := abel) he'

private theorem twistAct_add (ρ : G →* Multiplicative (AddAut A)) (H : Subgroup G) (g : G) (P Q : A) :
    twistAct ρ H g (P+Q) = twistAct ρ H g P + twistAct ρ H g Q := by
  by_cases hg : g ∈ H <;> simp [twistAct, hg, add_comm]

private theorem twistAct_two_torsion (ρ : G →* Multiplicative (AddAut A)) (H : Subgroup G) (g : G)
    (T : A) (hT : (2 : ℕ) • T = 0) : twistAct ρ H g T = act ρ g T := by
  have hs : (2 : ℕ) • act ρ g T = 0 := by rw [← map_nsmul, hT, map_zero]
  have he : act ρ g T = -act ρ g T := eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using hs)
  by_cases hg : g ∈ H
  · simp [twistAct, hg]
  · simpa [twistAct, hg] using he.symm

/-- The same criterion holds for equality of the two Kummer classes
modulo a coboundary from geometric two-torsion. -/
theorem shared_class_iff_norm (ρ : G →* Multiplicative (AddAut A)) (H : Subgroup G) (τ : G)
    (hτ : τ ∉ H) (hs : τ*τ ∈ H) (hindex : ∀ g : G, g ∈ H ∨ τ⁻¹*g ∈ H)
    (hhalf : Function.Surjective (fun X : A => (2 : ℕ) • X))
    (P : A) (hP : ∀ g : G, act ρ g P = P) :
    (∃ U V T : A, (2 : ℕ) • U = P ∧ (2 : ℕ) • T = 0 ∧
      (∀ g, twistAct ρ H g ((2 : ℕ) • V) = (2 : ℕ) • V) ∧
      ∀ g : G, (act ρ g U - U) - (twistAct ρ H g V - V) = act ρ g T - T) ↔
    ∃ R : A, (∀ g ∈ H, act ρ g R = R) ∧ R + act ρ τ R = P := by
  rw [← shared_rep_iff_norm ρ H τ hτ hs hindex hhalf P hP]
  constructor
  · rintro ⟨U, V, T, hU, hT, _, h⟩
    refine ⟨U, V+T, hU, fun g => ?_⟩
    rw [twistAct_add, twistAct_two_torsion _ _ _ _ hT]
    linear_combination (norm := abel) h g
  · rintro ⟨U, V, hU, h⟩
    refine ⟨U, V, 0, hU, nsmul_zero _, ?_, fun g => ?_⟩
    · intro g
      have he := congrArg ((2 : ℕ) • ·) (h g)
      rw [nsmul_sub, nsmul_sub, ← map_nsmul, hU, hP g, sub_self] at he
      rw [show twistAct ρ H g ((2 : ℕ) • V) = (2 : ℕ) • twistAct ρ H g V by
        simp only [two_nsmul, twistAct_add]]
      exact sub_eq_zero.mp he.symm
    · rw [h g, sub_self, map_zero, sub_self]

end BSDKummerNorm

#print axioms BSDKummerNorm.shared_rep_iff_norm
#print axioms BSDKummerNorm.shared_class_iff_norm
