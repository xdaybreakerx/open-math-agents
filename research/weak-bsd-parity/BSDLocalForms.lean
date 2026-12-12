import BSDLocalComplement

/-! Local quadratic forms with both Kummer images Lagrangian. -/
namespace BSDLocalForms
open BSDMetabolicParity Module
section
local notation "F" => ZMod 2
variable {H : Type*} [AddCommGroup H] [Module F H] [FiniteDimensional F H]
    {P Q : Submodule F H} (hc : IsCompl P Q) (e : Q ≃ₗ[F] Dual F P)

include hc e in
theorem hyperbolic :
    ∃ q : QuadraticForm F H, (polarForm q).Nondegenerate ∧ Lagrangian q P ∧
      Lagrangian q Q ∧ ∀ (x : P) (y : Q), q (x.val + y.val) = e y x := by
  let j := Submodule.prodEquivOfIsCompl P Q hc
  let a := (LinearMap.fst F P Q).comp j.symm.toLinearMap
  let b := e.toLinearMap.comp ((LinearMap.snd F P Q).comp j.symm.toLinearMap)
  let q : QuadraticForm F H := LinearMap.BilinMap.toQuadraticMap (b.compl₂ a)
  have hq (x : P) (y : Q) : q (x.val + y.val) = e y x := by
    change e (j.symm (j (x,y))).2 (j.symm (j (x,y))).1 = _
    rw [j.symm_apply_apply]
  have hl (z : H) (hz : ∀ w, polarForm q z w = 0) : z = 0 := by
    obtain ⟨⟨x,y⟩,rfl⟩ := j.surjective z
    have hz' (u : P) (v : Q) : e y u + e v x = 0 := by
      have he := hz (j (u,v))
      change q (j (x,y) + j (u,v)) - q (x.val + y.val) - q (u.val + v.val) = 0 at he
      rw [← map_add, show j ((x,y) + (u,v)) = (x+u : P).val + (y+v : Q).val from rfl,
        hq,hq,hq,map_add e,LinearMap.add_apply,map_add,map_add] at he
      linear_combination he
    have hx : x = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff F x).mp
      intro l
      obtain ⟨v,rfl⟩ := e.surjective l
      simpa using hz' 0 v
    have hy : y = 0 := by
      apply e.injective
      ext u
      simpa using hz' u 0
    rw [hx,hy]
    exact map_zero j
  have hn : (polarForm q).Nondegenerate := by
    refine ⟨hl, fun z hz => hl z (fun w => ?_)⟩
    change QuadraticMap.polar q z w = 0
    rw [QuadraticMap.polar_comm]
    exact hz w
  have hd := Submodule.finrank_add_eq_of_isCompl hc
  have he := e.finrank_eq
  rw [Subspace.dual_finrank_eq] at he
  refine ⟨q,hn,lagrangian_of_half_dimension q hn P ?_ (by omega),
    lagrangian_of_half_dimension q hn Q ?_ (by omega),hq⟩
  · intro x hx
    simpa using hq ⟨x,hx⟩ 0
  · intro y hy
    simpa using hq 0 ⟨y,hy⟩
end

open WeierstrassCurve BSDTwistedSelmerLocalization BSDTwistParity BSDClassicalFiniteSelmer
open BSDTwoKummer BSDLocalKummerCohomology BSDTwoSelmerLocalization BSDQuadraticTwist
open BSDGoodComparison BSDRamifiedSupport BSDCrossPairing BSDLocalDimensions
open scoped Classical

local notation "F" => ZMod 2
local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective
noncomputable local instance {K : Type*} [Field K] (E : Affine K) : Module F (H1 E) :=
  cohomologyModule E

variable (A : Affine ℚ) [A.IsElliptic] {d : ℕ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ)) (hd : (d : ℚ) ≠ 0)
variable (h : SplitOutsideGood A d) (hsf : Squarefree d)

local notation "S" => BSDRamifiedSupport.support d
local notation "X" => originalPreimage A S
local notation "Y" => twistedPreimage A hr hs hd S

open Module
local notation "U" => (relaxedSelmer A S)
local notation "V" => (LocalPoints A d)
local notation "Z" => (TwistPoints A hr hs hd)
local notation "loc" => (finiteLocalization A S)
include h hsf in
theorem local_forms (v : S) :
    ∃ q : QuadraticForm F (H1 (localCurve A v.val)), (polarForm q).Nondegenerate ∧
      Lagrangian q (originalSubmodule (localCurve A v.val)) ∧
      Lagrangian q (twistedCondition A hr hs hd v.val) := by
  let := finiteDimensional_cohomology A v.val
  have hc := BSDLocalComplement.compl A hr hs hd h hsf v.val v.property
  let e : twistedCondition A hr hs hd v.val ≃ₗ[F] Dual F (originalSubmodule (localCurve A v.val)) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,
      equal_dimension A hr hs hd h hsf v.val v.property])
  obtain ⟨q,hq,hx,hy,_⟩ := hyperbolic hc e
  exact ⟨q,hq,hx,hy⟩

end BSDLocalForms
#print axioms BSDLocalForms.local_forms
