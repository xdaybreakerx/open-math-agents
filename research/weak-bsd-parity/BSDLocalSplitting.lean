import BSDReciprocity

/-! Split the restrictions of relaxed classes into original and twisted local classes. -/
namespace BSDLocalSplitting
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

local notation "S" => support d
local notation "X" => originalPreimage A S
local notation "Y" => twistedPreimage A hr hs hd S

open Module
local notation "U" => (relaxedSelmer A S)
local notation "V" => (LocalPoints A d)
local notation "Z" => (TwistPoints A hr hs hd)
local notation "loc" => (finiteLocalization A S)

def Decomposes (u : U) (x : V) (y : Z) : Prop :=
  ∀ v : S, loc u v = (x v).val + (y v).val

include h hsf in
theorem unique {u : U} {x x' : V} {y y' : Z}
    (hx : Decomposes A hr hs hd u x y) (hy : Decomposes A hr hs hd u x' y') :
    x = x' ∧ y = y' := by
  have he (v : S) := (hx v).symm.trans (hy v)
  have ex : x = x' := by
    funext v
    apply Subtype.ext
    rw [← sub_eq_zero]
    apply (Submodule.mem_bot F).mp
    rw [← (inside A hr hs hd h hsf v.val v.property).eq_bot]
    refine ⟨sub_mem (x v).property (x' v).property, ?_⟩
    rw [show (x v).val - (x' v).val = (y' v).val - (y v).val from
      sub_eq_sub_iff_add_eq_add.mpr ((he v).trans (add_comm _ _))]
    exact sub_mem (y' v).property (y v).property
  subst x'
  exact ⟨rfl, funext fun v => Subtype.ext (add_left_cancel (he v))⟩

include h hsf in
theorem split (hc : ∀ u : U, ∃ x : V, ∃ y : Z, Decomposes A hr hs hd u x y) :
    ∃ (a : U →ₗ[F] V) (b : U →ₗ[F] Z),
      (∀ u, Decomposes A hr hs hd u (a u) (b u)) ∧ a.ker = Y ∧ b.ker = X := by
  choose a b he using hc
  have hadd (u w : U) : a (u+w) = a u + a w ∧ b (u+w) = b u + b w := by
    apply unique A hr hs hd h hsf (he _)
    intro v
    rw [map_add, Pi.add_apply, he u v, he w v, add_add_add_comm]
    rfl
  have hsmul (c : F) (u : U) : a (c • u) = c • a u ∧ b (c • u) = c • b u := by
    apply unique A hr hs hd h hsf (he _)
    intro v
    rw [map_smul, Pi.smul_apply, he u v, smul_add]
    rfl
  let a' : U →ₗ[F] V := ⟨⟨a, fun u w => (hadd u w).1⟩, fun c u => (hsmul c u).1⟩
  let b' : U →ₗ[F] Z := ⟨⟨b, fun u w => (hadd u w).2⟩, fun c u => (hsmul c u).2⟩
  refine ⟨a', b', he, ?_, ?_⟩
  · ext u
    rw [LinearMap.mem_ker]
    change a u = 0 ↔ _
    constructor
    · intro hu v _
      rw [he u v, hu, Pi.zero_apply, Submodule.coe_zero, zero_add]
      exact (b u v).property
    · intro hu
      let y : Z := fun v => ⟨loc u v, hu v (Set.mem_univ v)⟩
      exact (unique A hr hs hd h hsf (he u) (x' := 0) (y' := y)
        (fun v => (zero_add _).symm)).1
  · ext u
    rw [LinearMap.mem_ker]
    change b u = 0 ↔ _
    constructor
    · intro hu v _
      rw [he u v, hu, Pi.zero_apply, Submodule.coe_zero, add_zero]
      exact (a u v).property
    · intro hu
      let x : V := fun v => ⟨loc u v, hu v (Set.mem_univ v)⟩
      exact (unique A hr hs hd h hsf (he u) (x' := x) (y' := 0)
        (fun v => (add_zero _).symm)).2

/- This is a vector-space identification. Arithmetic compatibility is a separate claim. -/
include h hsf in
theorem dual_exists : Nonempty (Z ≃ₗ[F] Dual F V) := by
  let (v : S) : FiniteDimensional F (H1 (localCurve A v.val)) :=
    finiteDimensional_cohomology A v.val
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [Subspace.dual_finrank_eq, product_dimension A hr hs hd h hsf]

def Compatible (e : Z ≃ₗ[F] Dual F V) : Prop :=
  (∀ u : U, ∃ x : V, ∃ y : Z, Decomposes A hr hs hd u x y ∧ e y x = 0) ∧
  (∀ y : Z, (∀ (u : U) (x : V) (z : Z), Decomposes A hr hs hd u x z → e y x = 0) →
    ∃ u : U, Decomposes A hr hs hd u 0 y)

include h hsf in
theorem reciprocity (e : Z ≃ₗ[F] Dual F V) (hc : Compatible A hr hs hd e) :
    Reciprocity A hr hs hd := by
  let (v : S) : FiniteDimensional F (H1 (localCurve A v.val)) :=
    finiteDimensional_cohomology A v.val
  let := relaxed_finite A S
  obtain ⟨a,b,hab,ha,hb⟩ := split A hr hs hd h hsf (fun u => by
    obtain ⟨x,y,hsplit,_⟩ := hc.1 u
    exact ⟨x,y,hsplit⟩)
  let c := e.toLinearMap.comp b
  have hk : c.ker = X := by
    rw [← hb]
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact e.map_eq_zero_iff
  have hrec (u : U) : c u (a u) = 0 := by
    obtain ⟨x,y,hsplit,he⟩ := hc.1 u
    obtain ⟨rfl,rfl⟩ := unique A hr hs hd h hsf (hab u) hsplit
    exact he
  refine ⟨a,c,ha,hk,hrec,?_⟩
  have he := BSDReciprocity.rank_of_lifting a c hrec (by
    intro l hl
    obtain ⟨y,rfl⟩ := e.surjective l
    obtain ⟨u,hu⟩ := hc.2 y (by
      intro u x z hz
      rw [← (unique A hr hs hd h hsf (hab u) hz).1]
      exact hl u)
    obtain ⟨h₁,h₂⟩ := unique A hr hs hd h hsf (hab u) hu
    exact ⟨u,h₁,congrArg e h₂⟩)
  rw [ha, hk, inf_comm, BSDGlobalDimensions.intersection A hr hs hd h hsf] at he
  exact Nat.add_right_cancel ((LinearMap.finrank_range_add_finrank_ker loc).trans he)

end BSDLocalSplitting
#print axioms BSDLocalSplitting.dual_exists
#print axioms BSDLocalSplitting.reciprocity
