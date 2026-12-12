import BSDSplitGlobal

/-! The same conic vanishes on the transported Kummer image of a quadratic twist. -/
namespace BSDSplitTwistConic
open BSDSplitCharacter BSDSplitKummerCoordinate BSDLocalKummerCohomology BSDQuadraticTwist
open BSDTwoKummer WeierstrassCurve Affine BSDSplitCubic
open BSDQuadraticCharacters BSDSplitConic BSDContinuousCohomology CategoryTheory TopRep
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] (W : Affine K) [W.IsElliptic]
local notation "Ω" => AlgebraicClosure K
local notation "i" => (algebraMap K Ω)
local notation "G" => (Ω ≃ₐ[K] Ω)
local notation "F" => ZMod 2
local notation "B" => Multiplicative F

variable {a b c : K} (hW : W = model a b c)
  {d : K} {r : AlgebraicClosure K} (hr : r ≠ 0) (hs : r^2 = algebraMap K (AlgebraicClosure K) d) (hd : d ≠ 0)

omit [CharZero K] in
theorem twist_model (a b c d : K) :
    BSDQuadraticTwist.twist (model a b c) d = model (d*a) (d*b) (d*c) := by
  apply WeierstrassCurve.ext <;> simp [BSDQuadraticTwist.twist, model, completeSquareChange, variableChange_a₂, variableChange_a₄, variableChange_a₆] <;> ring

include hW in
theorem tag_twist (s : K) (P : (W⁄Ω).Point) :
    tag (i (d*s)) (pointEquivTwist W hr hs P) ↔ tag (i s) P := by
  cases P with
  | zero => exact iff_of_true (Or.inl (map_zero _)) (Or.inl rfl)
  | some x y h =>
    rw [(pointEquivTwist_some W hr hs h).choose_spec, BSDSplitRestriction.tag_some,
      BSDSplitRestriction.tag_some, map_mul, ← hs, mul_right_inj' (pow_ne_zero 2 hr),
      mul_eq_zero, or_iff_right (pow_ne_zero 3 hr)]
    have h₁ : (W⁄Ω).a₁ = 0 := by rw [hW]; exact map_zero _
    have h₃ : (W⁄Ω).a₃ = 0 := by rw [hW]; exact map_zero _
    simp only [completeSquareY,h₁,h₃,zero_mul,zero_div,add_zero]

include hW in
theorem witness_twist {s : K} {C : cocycles (BSDQuadraticTwist.twist W d)} {u : Kˣ}
    (hu : Witness W s (twistCocycle W hr hs C) u) :
    Witness (BSDQuadraticTwist.twist W d) (d*s) C u := by
  obtain ⟨z,hz,he⟩ := hu
  refine ⟨z,hz,?_⟩
  intro g
  have ht := tag_twist W hW hr hs s ((pointEquivTwist W hr hs).symm (C.val g))
  erw [AddEquiv.apply_symm_apply] at ht
  exact (he g).trans ht.symm

include hW in
theorem on_twist {C : cocycles W} {u v : Kˣ} (hu : Witness W a C u) (hv : Witness W b C v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : classOf W C ∈ twistImage W hr hs hd) :
    test a b c u.val v.val := by
  let := twist_isElliptic W hd
  let T := BSDQuadraticTwist.twist W d
  obtain ⟨P,hP⟩ := he
  obtain ⟨D,hD⟩ := classOf_surjective T (pointKummer T P)
  have hc : twistCocycle W hr hs D = C := class_injective W hW
    ((twistComparison_class_eval W hr hs D).symm.trans
      ((congrArg (twistComparison W hr hs) hD).trans hP))
  subst C
  apply BSDSplitConic.twist hd
  exact BSDSplitRestriction.on_image T (by unfold T; rw [hW,twist_model])
    (witness_twist W hW hr hs hu) (witness_twist W hW hr hs hv)
    (mt (mul_left_cancel₀ hd) hab) (mt (mul_left_cancel₀ hd) hac)
    (mt (mul_left_cancel₀ hd) hbc) ⟨P,hD.symm⟩

end BSDSplitTwistConic
#print axioms BSDSplitTwistConic.on_twist
