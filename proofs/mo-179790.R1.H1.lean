import OMAReductions.R_mo_179790_R1
import Mathlib

/-! Step mo-179790.R1.H1: a product of chain-complete posets has the fixed point property.
The product is chain-complete (coordinatewise suprema); Zorn's lemma on the post-fixed points
x with x ≤ f x gives a maximal m, and m ≤ f m with f m post-fixed forces f m = m. -/

namespace OMA.P179

/-- A chain-complete poset (every chain has a supremum): every monotone self-map has a fixed
point (Zorn on the post-fixed points). -/
theorem fixed_of_chainComplete {R : Type} [PartialOrder R]
    (hR : ∀ c : Set R, IsChain (· ≤ ·) c → ∃ s, IsLUB c s) (f : R →o R) : ∃ x, f x = x := by
  obtain ⟨m, hm⟩ := zorn_le₀ {x : R | x ≤ f x} (by
    intro c hcS hc
    obtain ⟨s, hs⟩ := hR c hc
    refine ⟨s, ?_, hs.1⟩
    show s ≤ f s
    apply hs.2
    intro z hz
    exact (hcS hz).trans (f.monotone (hs.1 hz)))
  have hm1 : m ≤ f m := hm.prop
  have hm2 : f m ∈ {x : R | x ≤ f x} := f.monotone hm1
  exact ⟨m, (hm.eq_of_le hm2 hm1).symm⟩

theorem prod_chainComplete {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (hP : ∀ c : Set P, IsChain (· ≤ ·) c → ∃ s, IsLUB c s)
    (hQ : ∀ c : Set Q, IsChain (· ≤ ·) c → ∃ s, IsLUB c s) :
    ∀ c : Set (P × Q), IsChain (· ≤ ·) c → ∃ s, IsLUB c s := by
  intro c hc
  obtain ⟨s, hs⟩ := hP _ (hc.image (OrderHom.fst : P × Q →o P))
  obtain ⟨t, ht⟩ := hQ _ (hc.image (OrderHom.snd : P × Q →o Q))
  exact ⟨(s, t), isLUB_prod.mpr ⟨hs, ht⟩⟩

end OMA.P179

theorem OMA.solution : OMA.R_mo_179790_R1.H1 := by
  intro P Q _ _ hP hQ f
  exact OMA.P179.fixed_of_chainComplete (OMA.P179.prod_chainComplete hP hQ) f
