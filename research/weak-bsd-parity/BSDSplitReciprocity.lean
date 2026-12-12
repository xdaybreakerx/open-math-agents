import BSDSplitParity

/-! Construct the two component maps required by the twist comparison. -/
namespace BSDSplitReciprocity
open BSDCrossPairing BSDLocalSplitting BSDInertCorank BSDLocalComplement Module
open BSDGoodComparison BSDRamifiedSupport BSDLocalDimensions BSDTwistParity
open BSDTwoKummer BSDLocalKummerCohomology BSDTwoSelmerLocalization BSDTwistedSelmerLocalization
open BSDMetabolicParity BSDTwistRootNumber BSDSplitCharacter BSDSplitConic
open WeierstrassCurve NumberField IsDedekindDomain BSDSplitCubic
open scoped Classical Padic

local notation "F" => ZMod 2
local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective
noncomputable local instance {K : Type*} [Field K] (E : Affine K) : Module F (H1 E) :=
  cohomologyModule E

variable (E : Affine ℚ) [E.IsElliptic] {a b c : ℚ} (hE : E = model a b c)
  (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
variable {d : ℕ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ)) (hd : (d : ℚ) ≠ 0)
variable (h : SplitOutsideGood E d) (hsf : Squarefree d)
local notation "S" => BSDRamifiedSupport.support d
local notation "loc" => (finiteLocalization E S)
local notation "M" => (fun v : S => H1 (localCurve E (Subtype.val v)))
local notation "U" => relaxedSelmer E S
local notation "V" => LocalPoints E d
local notation "X" => (fun v : S => originalSubmodule (localCurve E (Subtype.val v)))

include hE hab hac hbc h hsf hr hs hd in
theorem dimension :
    finrank F (loc).range = finrank F V := by
  apply le_antisymm (BSDSplitIsotropic.upper E hE hab hac hbc hr hs hd h hsf)
  exact BSDOutsideSupport.lower E hE hab hac hbc S (BSDSplitPadic.all E hE hab hac hbc)

set_option maxHeartbeats 1200000 in
include hE hab hac hbc h hsf in
theorem reciprocity : Reciprocity E hr hs hd := by
  obtain ⟨q,hn,hx,hy,hg⟩ := BSDSplitIsotropic.forms E hE hab hac hbc hr hs hd h hsf
  obtain ⟨a',b',hu,ha,_⟩ := projections E hr hs hd h hsf
  let j : V →ₗ[F] (∀ v : S, M v) := LinearMap.pi fun v => (X v).subtype.comp (LinearMap.proj v)
  let B := polarForm (QuadraticMap.pi q)
  let g (u : U) : Dual F V := (B.flip (loc u)).comp j
  let b₀ : U →ₗ[F] Dual F V := {
    toFun := g
    map_add' := by intro u v; apply LinearMap.ext; intro x; change B (j x) (loc (u+v)) = _; rw [map_add,map_add]; rfl
    map_smul' := by intro s u; apply LinearMap.ext; intro x; change B (j x) (loc (s • u)) = _; rw [map_smul,map_smul]; rfl }
  let L := Submodule.pi Set.univ X
  have hL := lagrangian_pi q X hx
  have hj (x : V) : j x ∈ L := fun v _ => (x v).property
  refine ⟨a',b₀,ha,?_,?_,dimension E hE hab hac hbc hr hs hd h hsf⟩
  · ext u
    rw [LinearMap.mem_ker]
    change b₀ u = 0 ↔ loc u ∈ L
    have he : B.orthogonal L = L := hL.2
    rw [← he]
    constructor
    · intro h y hy'
      let x : V := fun v => ⟨y v,hy' v (Set.mem_univ v)⟩
      exact DFunLike.congr_fun h x
    intro h
    apply LinearMap.ext
    intro x
    exact h _ (hj x)
  · intro u
    let x := j (a' u)
    let y : (∀ v : S, M v) := fun v => (b' u v).val
    have he : loc u = x + y := funext (hu u)
    have hxy : x + loc u = y := by
      rw [he,← add_assoc,← two_nsmul,ZModModule.char_nsmul_eq_zero 2,zero_add]
    have hz : QuadraticMap.pi q y = 0 := by
      rw [QuadraticMap.pi_apply]
      exact Finset.sum_eq_zero (fun v _ => (hy v).1 _ (b' u v).property)
    change QuadraticMap.polar (QuadraticMap.pi q) x (loc u) = 0
    rw [QuadraticMap.polar,hxy,hz,hL.1 _ (hj (a' u)),hg _ ⟨u,rfl⟩,sub_zero,sub_zero]

include hE hab hac hbc h hsf in
theorem comparison : Comparison E d := by
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsf.ne_zero
  obtain ⟨r',hs'⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ))
    (n := 2) (by decide)
  have hr' : r' ≠ 0 := fun h => (map_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mpr hd'
    (by rw [← hs',h]; simp)
  exact Or.inr ⟨r',hr',hs',hd',reciprocity E hE hab hac hbc hr' hs' hd' h hsf⟩

end BSDSplitReciprocity
#print axioms BSDSplitReciprocity.comparison
