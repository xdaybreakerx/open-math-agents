import BSDSplitAllPlaces

/-! Descend the lower bound on the localization rank from a larger set of places. -/
namespace BSDLocalizationProjection
open Module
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


variable (E : Affine ℚ) [E.IsElliptic] (S T : Finset BSDTwistParity.Place)
local notation "M" => (fun v : BSDTwistParity.Place => H1 (localCurve E v))
local notation "K" => (fun v : BSDTwistParity.Place => originalSubmodule (localCurve E v))
local notation "L" => (fun U => LinearMap.range (finiteLocalization E U))
variable (q : ∀ v, QuadraticForm F (H1 (localCurve E v)))
local notation "Q" => (fun U : Finset BSDTwistParity.Place =>
  QuadraticMap.pi (fun v : U => q (Subtype.val v)))

noncomputable def conditions : Submodule F (∀ v : T, M v.val) :=
  Submodule.pi Set.univ fun v => if v.val ∈ S then ⊤ else K v.val

theorem mem_iff (x : ∀ v : T, M v.val) : x ∈ conditions E S T ↔
    ∀ v : T, v.val ∉ S → x v ∈ K v.val := by
  simp only [conditions,Submodule.mem_pi,Set.mem_univ,forall_const]
  apply forall_congr'
  intro v
  by_cases hv : v.val ∈ S <;> simp [hv]

theorem shrink (z : relaxedSelmer E T)
    (hz : finiteLocalization E T z ∈ conditions E S T) : z.val ∈ relaxedSelmer E S := by
  apply (mem_relaxedSelmer_iff E S _).mpr
  intro v hv
  by_cases h : v ∈ T
  · exact (mem_iff E S T _).mp hz ⟨v,h⟩ hv
  exact (mem_relaxedSelmer_iff E T _).mp z.property v h

set_option maxHeartbeats 1000000 in
theorem orthogonal_conditions
    (hn : ∀ v, (polarForm (q v)).Nondegenerate)
    (hk : ∀ v ∈ T, v ∉ S → Lagrangian (q v) (K v))
    (x : ∀ v : T, M v.val) (hx : x ∈ (polarForm (Q T)).orthogonal (conditions E S T)) :
    x ∈ conditions E S T ∧ ∀ v : T, v.val ∈ S → x v = 0 := by
  have ht (v : T) (y : M v.val) (hy : v.val ∉ S → y ∈ K v.val) : polarForm (q v.val) y (x v) = 0 := by
    rw [← polar_pi_single (fun w : T => q w.val) x v y]
    apply hx
    apply (mem_iff E S T _).mpr
    intro w hw
    by_cases h : w = v
    · subst w
      rw [Pi.single_eq_same]
      exact hy hw
    rw [Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _
  refine ⟨(mem_iff E S T _).mpr ?_,?_⟩
  · intro v hv
    rw [← (hk _ v.property hv).2]
    exact fun y hy => ht v y (fun _ => hy)
  · intro v hv
    exact (hn _).2 _ (fun y => ht v y (fun h => (h hv).elim))

set_option maxHeartbeats 1500000 in
theorem orthogonal_projection (hst : S ⊆ T)
    (hn : ∀ v, (polarForm (q v)).Nondegenerate)
    (hk : ∀ v ∈ T, v ∉ S → Lagrangian (q v) (K v))
    (hL : Lagrangian (Q T) (L T)) :
    (polarForm (Q S)).orthogonal (L S) ≤ L S := by
  let (v : T) : FiniteDimensional F (M v.val) := finiteDimensional_cohomology E v.val
  intro x hx
  let y (v : BSDTwistParity.Place) : M v := if h : v ∈ S then x ⟨v,h⟩ else 0
  let u (v : T) : M v.val := y v.val
  have hu : u ∈ (polarForm (Q T)).orthogonal ((L T) ⊓ conditions E S T) := by
    rintro _ ⟨⟨z,rfl⟩,hz⟩
    let w : relaxedSelmer E S := ⟨z.val,shrink E S T z hz⟩
    have hw := hx (finiteLocalization E S w) ⟨w,rfl⟩
    let f (v : BSDTwistParity.Place) := QuadraticMap.polar (q v) (restriction E v z.val) (y v)
    have hy : (fun i : S => y i.val) = x := by funext i; simp [y,i.property]
    rw [← hy] at hw
    change QuadraticMap.polar _ _ _ = 0 at hw ⊢
    rw [QuadraticMap.Ring.polar_pi] at hw ⊢
    change ∑ i : S, f i.val = 0 at hw
    change ∑ i : T, f i.val = 0
    rw [Finset.sum_coe_sort S f] at hw
    rw [Finset.sum_coe_sort T f,← Finset.sum_subset hst]
    · exact hw
    intro v _ hv
    simp [f,y,hv]
  have hnd := polar_pi_nondegenerate (fun v : T => q v.val) (fun v => hn _)
  rw [orth_inf _ hnd,hL.2] at hu
  obtain ⟨_,⟨z,rfl⟩,b,hb,he⟩ := Submodule.mem_sup.mp hu
  obtain ⟨hc,hz⟩ := orthogonal_conditions E S T q hn hk b hb
  have ht : u ∈ conditions E S T := by
    apply (mem_iff E S T _).mpr
    intro v hv
    simp [u,y,hv]
  have hp : finiteLocalization E T z ∈ conditions E S T := by
    rw [← he] at ht
    simpa using (conditions E S T).sub_mem ht hc
  refine ⟨⟨z.val,shrink E S T z hp⟩,?_⟩
  funext i
  have hi := congrFun he ⟨i.val,hst i.property⟩
  rw [Pi.add_apply,hz _ i.property,add_zero] at hi
  exact hi.trans (dif_pos i.property)

end BSDLocalizationProjection
#print axioms BSDLocalizationProjection.orthogonal_projection
