import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

/-! A sign in a functional equation determines the parity of the central order. -/

open Filter Set
open scoped Topology

namespace BSDParityFunctionalEquation

theorem sign_eq_neg_one_pow_order {F : ℂ → ℂ} {a : ℕ} {ε : ℂ}
    (hF : AnalyticAt ℂ F 1) (ha : meromorphicOrderAt F 1 = a)
    (hFE : ∀ᶠ s in 𝓝[≠] (1 : ℂ), F (2 - s) = ε * F s) : ε = (-1 : ℂ)^a := by
  have hi : meromorphicOrderAt F 1 = ((a : ℤ) : WithTop ℤ) := by exact_mod_cast ha
  obtain ⟨G, hG, hGne, hfactor⟩ := (meromorphicOrderAt_eq_int_iff hF.meromorphicAt).mp hi
  simp only [zpow_natCast, smul_eq_mul] at hfactor
  have hfactor' : F =ᶠ[𝓝 (1 : ℂ)] fun s => (s-1)^a * G s :=
    (hF.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (by fun_prop)).mp hfactor
  have hone : (2 : ℂ) - 1 = 1 := by norm_num
  have hreflect : Tendsto (fun s : ℂ => 2 - s) (𝓝 1) (𝓝 1) := by
    have hc : ContinuousAt (fun s : ℂ => 2 - s) 1 := by fun_prop
    have ht := hc.tendsto
    change Tendsto (fun s : ℂ => 2 - s) (𝓝 1) (𝓝 (2-1)) at ht
    rwa [hone] at ht
  have hlead : (fun s : ℂ => (-1 : ℂ)^a * G (2-s)) =ᶠ[𝓝[≠] 1] fun s => ε * G s := by
    filter_upwards [hfactor, (hfactor'.comp_tendsto hreflect).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := ({1} : Set ℂ)ᶜ), hFE] with s hs ht hne h
    have hne' : s - 1 ≠ 0 := sub_ne_zero.mpr hne
    change F (2-s) = (2-s-1)^a * G (2-s) at ht
    rw [ht, hs, show 2-s-1 = -(s-1) by ring, neg_pow] at h
    apply mul_left_cancel₀ (pow_ne_zero a hne')
    calc
      (s-1)^a * ((-1 : ℂ)^a * G (2-s)) = ((-1 : ℂ)^a * (s-1)^a) * G (2-s) := by ring
      _ = ε * ((s-1)^a * G s) := h
      _ = (s-1)^a * (ε * G s) := by ring
  have hcomp : ContinuousAt (fun s : ℂ => G (2-s)) 1 := by
    change Tendsto (fun s : ℂ => G (2-s)) (𝓝 1) (𝓝 (G (2-1)))
    rw [hone]
    exact hG.continuousAt.tendsto.comp hreflect
  have hc : ContinuousAt (fun s : ℂ => (-1 : ℂ)^a * G (2-s)) 1 := continuousAt_const.mul hcomp
  have hc' : ContinuousAt (fun s : ℂ => ε * G s) 1 := continuousAt_const.mul hG.continuousAt
  have h := ((hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc').mp hlead).eq_of_nhds
  change (-1 : ℂ)^a * G (2-1) = ε * G 1 at h
  rw [hone] at h
  exact (mul_right_cancel₀ hGne h).symm

theorem order_parity_of_sign {F : ℂ → ℂ} {a d : ℕ}
    (hF : AnalyticAt ℂ F 1) (ha : meromorphicOrderAt F 1 = a)
    (hFE : ∀ᶠ s in 𝓝[≠] (1 : ℂ), F (2 - s) = (-1 : ℂ)^d * F s) : d % 2 = a % 2 := by
  have h := sign_eq_neg_one_pow_order hF ha hFE
  rw [neg_one_pow_eq_pow_mod_two d, neg_one_pow_eq_pow_mod_two a] at h
  have hd : d % 2 < 2 := Nat.mod_lt _ (by decide)
  have ha' : a % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with hd' | hd' <;>
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha' | ha' <;>
    rw [hd', ha'] at h ⊢ <;> norm_num at h

/-- Multiplying by a completion factor analytic and nonzero at one preserves
the central order and hence the parity inferred from the functional equation. -/
theorem order_parity_of_completed_sign {L C : ℂ → ℂ} {a d : ℕ}
    (hC : AnalyticAt ℂ C 1) (hCne : C 1 ≠ 0) (hF : AnalyticAt ℂ (C * L) 1)
    (ha : meromorphicOrderAt L 1 = a)
    (hFE : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (C * L) (2 - s) = (-1 : ℂ)^d * (C * L) s) :
    d % 2 = a % 2 :=
  order_parity_of_sign hF ((meromorphicOrderAt_mul_of_ne_zero hC hCne).trans ha) hFE

/-- The conductor and archimedean factor in the completion of an elliptic
curve's weight-two L-function. -/
noncomputable abbrev completionFactor (N : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)

/-- Only the completed germ at the center is needed. The totalized gamma
factor has artificial point values at its poles. -/
def reflectsNearOne (F : ℂ → ℂ) (ε : ℂ) : Prop :=
  ∀ᶠ s in 𝓝[≠] (1 : ℂ), F (2 - s) = ε * F s

end BSDParityFunctionalEquation

#print axioms BSDParityFunctionalEquation.order_parity_of_completed_sign
