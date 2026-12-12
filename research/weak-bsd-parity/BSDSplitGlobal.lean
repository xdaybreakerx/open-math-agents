import BSDSplitRestriction

/-! The Hilbert product of the two descent coordinates for an actual relaxed Selmer class. -/
namespace BSDSplitGlobal
open BSDTwoKummer WeierstrassCurve BSDSplitCubic BSDSplitCharacter BSDSplitConic
open BSDTwistParity BSDTwoSelmerLocalization BSDSplitRestriction
open scoped Classical
local instance (v : Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective

variable (E : Affine ℚ) [E.IsElliptic] {a b c : ℚ} (hE : E = model a b c)
  (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (S : Finset Place)

include hE in
omit [E.IsElliptic] in
theorem mapped (w : Place) : E.map (completionMap w) =
    model (completionMap w a) (completionMap w b) (completionMap w c) := by
  rw [hE]
  simp [model,WeierstrassCurve.map]

include hE hab hac hbc in
theorem global_product (C : cocycles E) (h : classOf E C ∈ relaxedSelmer E S)
    {u v : ℚˣ} (hu : Witness E a C u) (hv : Witness E b C v) :
    ∏ w ∈ S, obstruction a b c hab hac hbc u v w = 1 := by
  apply product
  intro w hw
  let f := completionMap w
  have he := (mem_relaxedSelmer_iff E S _).mp h w hw
  exact on_image (E.map f) (mapped E hE w)
    (BSDSplitRestriction.restrict f E hu) (BSDSplitRestriction.restrict f E hv)
    (f.injective.ne hab) (f.injective.ne hac) (f.injective.ne hbc) he

include hE in
theorem coordinates (x : relaxedSelmer E S) :
    ∃ (C : cocycles E) (u v : ℚˣ), classOf E C = x.val ∧ Witness E a C u ∧ Witness E b C v ∧
      ∏ w ∈ S, obstruction a b c hab hac hbc u v w = 1 := by
  obtain ⟨C,hC⟩ := classOf_surjective E x.val
  obtain ⟨u,hu⟩ := exists_witness E hE hab C
  obtain ⟨v,hv⟩ := exists_witness E (hE.trans (model_swap_first_two a b c)) hab.symm C
  exact ⟨C,u,v,hC,hu,hv,global_product E hE hab hac hbc S C (hC.symm ▸ x.property) hu hv⟩

end BSDSplitGlobal
#print axioms BSDSplitGlobal.coordinates
