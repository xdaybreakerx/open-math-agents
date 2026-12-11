import BSDLocalDimensions
import BSDInertCorank

/-! Both Selmer dimensions lie in one interval determined by the strict group and the local images. -/
namespace BSDSelmerBounds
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
private theorem bound {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module F (V i)] [∀ i, FiniteDimensional F (V i)]
    (f : U →ₗ[F] ∀ i, V i) (C : ∀ i, Submodule F (V i)) :
    let B := (Submodule.pi Set.univ C).comap f
    finrank F f.ker ≤ finrank F B ∧ finrank F B ≤ finrank F f.ker + finrank F (∀ i, C i) := by
  intro B
  have hle : f.ker ≤ B := by
    intro x hx
    exact Submodule.mem_comap.mpr ((LinearMap.mem_ker.mp hx).symm ▸ (Submodule.zero_mem _))
  refine ⟨Submodule.finrank_mono hle, ?_⟩
  let g : B →ₗ[F] ∀ i, C i :=
    LinearMap.pi fun i => ((LinearMap.proj i).comp (f.comp B.subtype)).codRestrict (C i)
      (fun x => x.property i (Set.mem_univ i))
  have hk : g.ker.map B.subtype ≤ f.ker := by
    rintro _ ⟨x,hx,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hx) i)
  have hm := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at hm
  have h₁ := LinearMap.finrank_range_add_finrank_ker g
  have h₂ := Submodule.finrank_le g.range
  omega

noncomputable abbrev strictDimension (A : Affine ℚ) [A.IsElliptic] (d : ℕ) :=
  finrank F (finiteLocalization A (BSDRamifiedSupport.support d)).ker

include hr hs hd h hsf in
theorem interval :
    let k := strictDimension A d
    let m := finrank F (LocalPoints A d)
    k ≤ classicalTwoDimension A ∧ classicalTwoDimension A ≤ k + m ∧
    k ≤ classicalTwoDimension (twist A (d : ℚ)) ∧
    classicalTwoDimension (twist A (d : ℚ)) ≤ k + m := by
  let (v : S) : FiniteDimensional F (H1 (localCurve A v.val)) :=
    finiteDimensional_cohomology A v.val
  let := relaxed_finite A S
  have hx := bound (finiteLocalization A S) (fun v => originalSubmodule (localCurve A v.val))
  have hy := bound (finiteLocalization A S) (fun v => twistedCondition A hr hs hd v.val)
  dsimp only
  rw [← originalPreimage_dimension A S,
    ← twistedPreimage_dimension A hr hs hd S (outside A hr hs hd h)]
  refine ⟨hx.1,hx.2,hy.1,?_⟩
  rw [← product_dimension A hr hs hd h hsf]
  exact hy.2

open BSDInertCorank BSDPrimarySelmerExponent

noncomputable abbrev correctedCorank (E : Affine ℚ) [E.IsElliptic] :=
  classicalSelmerCorank E + reducedShaTwoLog E

include h hsf in
theorem distance :
    letI : (twist A (d : ℚ)).IsElliptic := twist_isElliptic A (Nat.cast_ne_zero.mpr hsf.ne_zero)
    Nat.dist (correctedCorank A) (correctedCorank (twist A (d : ℚ))) ≤ finrank F (LocalPoints A d) := by
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsf.ne_zero
  let := twist_isElliptic A hd
  obtain ⟨r, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ))
    (n := 2) (by decide)
  have hr : r ≠ 0 := by
    intro he
    exact (map_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mpr hd (by rw [← hs, he]; norm_num)
  have hi := interval A hr hs hd h hsf
  dsimp only at hi ⊢
  rw [dimension_eq, dimension_eq, ← torsion A hd] at hi
  unfold correctedCorank Nat.dist
  omega

include h hsf in
theorem upper :
    classicalSelmerCorank A + rationalTwoLog A ≤
      classicalTwoDimension (twist A (d : ℚ)) + finrank F (LocalPoints A d) := by
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsf.ne_zero
  let := twist_isElliptic A hd
  have hi := distance A h hsf
  dsimp only [correctedCorank, Nat.dist] at hi
  rw [dimension_eq, ← torsion A hd]
  omega

end BSDSelmerBounds
#print axioms BSDSelmerBounds.distance
#print axioms BSDSelmerBounds.upper
