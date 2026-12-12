import BSDSplitEquiv

/-! Explicit split descent over every characteristic zero field. -/
namespace BSDSplitDescent
open BSDCharacterCount BSDHilbertForm BSDSplitAdditive
open scoped Padic
open BSDSplitCharacter BSDSplitKummerCoordinate
open BSDTwoKummer WeierstrassCurve Affine BSDSplitCubic
open BSDQuadraticCharacters BSDSplitConic BSDContinuousCohomology CategoryTheory TopRep
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] (W : Affine K) [W.IsElliptic]
local notation "Ω" => AlgebraicClosure K
local notation "i" => (algebraMap K Ω)
local notation "G" => (Ω ≃ₐ[K] Ω)
local notation "F" => ZMod 2
local notation "B" => Multiplicative F
variable {a b c : K} (hW : W = model a b c) (hab : a ≠ b)
local notation "V" => (model (i a) (i b) (i c))
local instance : TopologicalSpace B := ⊥
local instance : DiscreteTopology B := ⟨rfl⟩

include hW in
theorem realize (T : TwoPoints W) (χ : Chars G) :
    ∃ C : cocycles W, ∀ g : G, C.val g = if χ.val g = 1 then 0 else T.val := by
  let z (x : B) := if x = 1 then (0 : W.galoisRepresentation) else T.val
  refine ⟨⟨z ∘ χ.val,(continuous_of_discreteTopology (f := z)).comp χ.property,?_,?_⟩,fun _ => rfl⟩
  · intro (g : G)
    change (2 : ℕ) • (if χ.val g = 1 then (0 : W.galoisRepresentation) else T.val) = 0
    split
    · simp
    exact T.property
  · intro (g : G) (h : G)
    have ha : T.val + T.val = 0 := (two_nsmul T.val).symm.trans T.property
    have he : ∀ x y : B, x ≠ 1 → y ≠ 1 → x*y = 1 := by decide
    have hf := BSDSplitCharacter.fixed W hW g T
    change z (χ.val (g*h)) = z (χ.val g) + W.galoisRepresentation.ρ g (z (χ.val h))
    rw [map_mul χ.val]
    unfold z
    by_cases hg : χ.val g = 1
    · by_cases hh : χ.val h = 1 <;> simp [hg,hh,hf]
    by_cases hh : χ.val h = 1
    · simp [hh,hg]
    simp [hg,hh,he _ _ hg hh,hf,ha]

include hW hab in
theorem one_coordinate (u : Kˣ) :
    ∃ C : cocycles W, Witness W a C u ∧ Witness W b C 1 := by
  let := (show (V).IsElliptic from (eqn W hW) ▸ (inferInstanceAs (W.map i).IsElliptic))
  let e := pointModelCongr (eqn W hW)
  let t := secondTorsion (i a) (i b) (i c)
  let T : TwoPoints W := ⟨e.symm t.val, (map_nsmul e.symm 2 _).symm.trans
    ((congrArg e.symm t.property).trans (map_zero e.symm))⟩
  have he : e T.val = t.val := e.apply_symm_apply _
  have hb : tag (i b) T.val := by
    rw [← tag_congr (eqn W hW),show pointModelCongr (eqn W hW) T.val = t.val from he]
    exact Or.inr ⟨_,rfl⟩
  have ha : ¬ tag (i a) T.val := by
    rw [← tag_congr (eqn W hW),show pointModelCongr (eqn W hW) T.val = t.val from he]
    rintro (h|⟨_,h⟩)
    · exact Point.some_ne_zero _ h
    exact hab.symm ((algebraMap K Ω).injective (Point.some.inj h).1)
  obtain ⟨χ,z,hz⟩ := from_unit u
  obtain ⟨C,hC⟩ := realize W hW T χ
  refine ⟨C,⟨z.val,hz.1,?_⟩,⟨1,by simp,?_⟩⟩
  · intro g
    rw [fixed_iff hz,hC]
    by_cases h : χ.val g = 1
    · exact iff_of_true h (by rw [if_pos h]; exact Or.inl rfl)
    rw [if_neg h]
    exact iff_of_false h ha
  · intro g
    rw [map_one,hC]
    exact iff_of_true rfl (by split; exact Or.inl rfl; exact hb)


theorem bijective : Function.Bijective (pair W hW hab) := by
  refine ⟨BSDSplitAdditive.injective W hW hab, ?_⟩
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := BSDHilbertForm.onto x
  obtain ⟨v,rfl⟩ := BSDHilbertForm.onto y
  let hW' := hW.trans (model_swap_first_two a b c)
  obtain ⟨C,ha,hb⟩ := one_coordinate W hW hab u
  obtain ⟨D,hb',ha'⟩ := one_coordinate W hW' hab.symm v
  refine ⟨classOf W (C+D),Prod.ext ?_ ?_⟩
  · exact component_eq W hW hab (by simpa only [mul_one] using BSDSplitAdditive.mul W hW hab ha ha')
  · exact component_eq W hW' hab.symm (by simpa only [one_mul] using BSDSplitAdditive.mul W hW' hab.symm hb hb')

open BSDLocalKummerCohomology
noncomputable local instance : Module F (H1 W) := cohomologyModule W

private def linearize (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [Module F X] [Module F Y] (f : X →+ Y) : X →ₗ[F] Y := f.toZModLinearMap 2

noncomputable def equiv (hW : W = model a b c) (hab : a ≠ b) : H1 W ≃ₗ[F] Sq K × Sq K :=
  let l := LinearMap.prod
    (linearize (H1 W) (Sq K) (component W hW hab))
    (linearize (H1 W) (Sq K) (component W (hW.trans (model_swap_first_two a b c)) hab.symm))
  LinearEquiv.ofBijective l (show Function.Bijective l from bijective W hW hab)

end BSDSplitDescent
#print axioms BSDSplitDescent.equiv
