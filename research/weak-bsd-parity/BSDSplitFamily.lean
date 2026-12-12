import BSDSupportedUnits

/-! Count a family of global classes from products of rational primes. -/
namespace BSDSplitFamily
open BSDHilbertForm BSDSupportedUnits BSDSplitAdditive Module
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

local notation "P" => BSDTwistParity.Place
variable (T : Finset P)

def GoodOutside (a b : ℚ) : Prop :=
  ∀ v ∉ T, ∀ (C : cocycles E) (x y : T → Bool),
    Witness E a C (product T x) → Witness E b C (product T y) →
      restriction E v (classOf E C) ∈ originalSubmodule (localCurve E v)

include hE hab in
theorem pair_exists (u v : ℚˣ) :
    ∃ C : cocycles E, Witness E a C u ∧ Witness E b C v := by
  let hE' := hE.trans (model_swap_first_two a b c)
  obtain ⟨C,ha,hb⟩ := BSDSplitDescent.one_coordinate E hE hab u
  obtain ⟨D,hb',ha'⟩ := BSDSplitDescent.one_coordinate E hE' hab.symm v
  exact ⟨C+D,by simpa only [mul_one] using BSDSplitAdditive.mul E hE hab ha ha',
    by simpa only [one_mul] using BSDSplitAdditive.mul E hE' hab.symm hb hb'⟩

include hE hab in
theorem identify {C D : cocycles E} {x y : T → Bool}
    (hx : Witness E a C (product T x)) (hy : Witness E a D (product T y))
    (he : ∀ v : T, restriction E v.val (classOf E C) = restriction E v.val (classOf E D)) : x = y := by
  funext v
  apply distinguish T x y v
  let f := completionMap v.val
  let g := component (E.map f) (BSDSplitGlobal.mapped E hE v.val) (f.injective.ne hab)
  have hu : g (restriction E v.val (classOf E C)) = cl (embed v.val (product T x)) :=
    component_eq _ _ _ (BSDSplitRestriction.restrict f E hx)
  have hw : g (restriction E v.val (classOf E D)) = cl (embed v.val (product T y)) :=
    component_eq _ _ _ (BSDSplitRestriction.restrict f E hy)
  exact hu.symm.trans ((congrArg g (he v)).trans hw)

include hE hab in
theorem lower (h : GoodOutside E T a b) :
    2*T.card ≤ finrank F (finiteLocalization E T).range := by
  let (v : T) := finiteDimensional_cohomology E v.val
  let I := (T → Bool) × (T → Bool)
  choose C h₁ h₂ using fun i : I => pair_exists E hE hab (product T i.1) (product T i.2)
  let w (i : I) : relaxedSelmer E T :=
    ⟨classOf E (C i),(mem_relaxedSelmer_iff E T _).mpr
      (fun v hv => h v hv (C i) i.1 i.2 (h₁ i) (h₂ i))⟩
  let j (i : I) : (finiteLocalization E T).range :=
    ⟨finiteLocalization E T (w i),w i,rfl⟩
  have hi : Function.Injective j := by
    intro i k he
    have hl (v : T) : restriction E v.val (classOf E (C i)) = restriction E v.val (classOf E (C k)) :=
      congrFun (congrArg Subtype.val he) v
    exact Prod.ext (identify E hE hab T (h₁ i) (h₁ k) hl)
      (identify E (hE.trans (model_swap_first_two a b c)) hab.symm T (h₂ i) (h₂ k) hl)
  let : Finite ↥(finiteLocalization E T).range := Nat.finite_of_card_ne_zero (by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
    exact pow_ne_zero _ (by decide))
  have hh := Nat.card_le_card_of_injective j hi
  rw [Module.natCard_eq_pow_finrank (K := F) (V := ↥(finiteLocalization E T).range), Nat.card_zmod] at hh
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  refine le_trans (le_of_eq ?_) hh
  simp [I,two_mul,pow_add]

end BSDSplitFamily
#print axioms BSDSplitFamily.lower
