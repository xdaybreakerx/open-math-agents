import BSDOrbitDimension
import BSDLocalSplitting

/-! The original and twisted local Kummer images are complementary at each ramified prime. -/
namespace BSDLocalComplement
open BSDGoodReductionPoints BSDLocalKummerNorm NumberField IsDedekindDomain
open WeierstrassCurve BSDTwistedSelmerLocalization BSDTwistParity BSDClassicalFiniteSelmer
open BSDTwoKummer BSDLocalKummerCohomology BSDTwoSelmerLocalization BSDQuadraticTwist
open BSDGoodComparison BSDRamifiedSupport BSDCrossPairing BSDLocalDimensions
open scoped Classical Padic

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

theorem torsion_le {K : Type*} [Field K] [CharZero K] (E : Affine K) [E.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (e : K ≃+* ℚ_[p]) (W : Affine ℤ_[p])
    (hW : E.map e.toRingHom = W.map (algebraMap ℤ_[p] ℚ_[p]))
    [(W.map PadicInt.toZMod).IsElliptic] :
    Nat.card {P : E.Point // (2 : ℕ) • P = 0} ≤
      Nat.card {P : (W.map PadicInt.toZMod).Point // (2 : ℕ) • P = 0} := by
  let j := (pointEquivOfRingEquiv E e).trans (BSDSplitCubic.pointModelCongr hW)
  let f := (reductionHom W).comp j.toAddMonoidHom
  let k : {P : E.Point // (2 : ℕ) • P = 0} →
      {P : (W.map PadicInt.toZMod).Point // (2 : ℕ) • P = 0} :=
    fun P => ⟨f P.val, by rw [← map_nsmul, P.property, map_zero]⟩
  apply Nat.card_le_card_of_injective k
  intro P Q he
  have h : reductionHom W (j P.val) = reductionHom W (j Q.val) := congrArg Subtype.val he
  let B : (reductionHom W).ker := ⟨j P.val - j Q.val, by
    rw [AddMonoidHom.mem_ker,map_sub,h,sub_self]⟩
  have hz : (2 : ℕ) • B = 0 := by
    apply Subtype.ext
    change (2 : ℕ) • (j P.val - j Q.val) = 0
    rw [← map_sub, ← map_nsmul, nsmul_sub, P.property, Q.property, sub_self, map_zero]
  have hb := two_nsmul_injective_on_reduction_kernel W hp (a₁ := B) (a₂ := 0)
    (hz.trans (nsmul_zero 2).symm)
  exact Subtype.ext (j.injective (sub_eq_zero.mp (congrArg Subtype.val hb)))

private theorem log_sq {B : Type*} [AddCommGroup B] [Finite B] (n : ℕ)
    (h : 2^n ≤ (Nat.card {x : B // (2 : ℕ) • x = 0})^2) :
    n ≤ 2 * Nat.log 2 (Nat.card {x : B // (2 : ℕ) • x = 0}) := by
  let C := (nsmulAddMonoidHom (2 : ℕ) : B →+ B).ker
  let : Module F C := AddCommGroup.zmodModule (fun x => Subtype.ext x.property)
  change 2^n ≤ (Nat.card C)^2 at h
  change n ≤ 2 * Nat.log 2 (Nat.card C)
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, ← pow_mul] at h
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, Nat.log_pow (by decide : 1 < 2), mul_comm]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

include hr hs hd h hsf in
theorem dim_le (v : BSDTwistParity.Place) (hv : v ∈ S) :
    finrank F (H1 (localCurve A v)) ≤ 2 * finrank F (originalSubmodule (localCurve A v)) := by
  let := finiteDimensional_cohomology A v
  rw [← index_inside A hr hs h hsf v hv]
  rcases v with i | p
  · simp [BSDRamifiedSupport.support] at hv
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let : NeZero d := ⟨hsf.ne_zero⟩
  have hv₁ : padicValNat q.val d = 1 :=
    BSDJacobiTwist.prime_val hsf ((mem_support_iff p hsf.ne_zero).mp hv)
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
  let f := completionMap (.inr p)
  obtain ⟨hp, hg⟩ : q.val ≠ 2 ∧ hasSmoothIntegralModel p (localCurve A (.inr p)) := by
    rcases h (.inr p) with ⟨x, hx⟩ | ⟨p', he, hp, hg⟩
    · have hx' : e x ^ 2 = (d : ℚ_[q.val]) := by
        rw [← map_pow, hx, map_natCast, map_natCast]
      have hz := congrArg Padic.valuation hx'
      rw [Padic.valuation_pow, Padic.valuation_natCast, hv₁] at hz
      omega
    · cases Sum.inr.inj he
      exact ⟨hp, hg⟩
  obtain ⟨W₀, hV, hE⟩ := exists_padic_model p (localCurve A (.inr p)) hg
  let := hE
  have hv₂ : padicValRat q.val (d : ℚ) = 1 := by rw [padicValRat.of_nat, hv₁]; rfl
  obtain ⟨u, hu⟩ := exists_padic_uniformizer_unit p d hd hv₂
  rw [localNormIndex_eq_log_card_residueTwoTorsion_of_padic_model f A hr hs e W₀ hV hp u hu]
  let : CharZero (Completion (.inr p)) := charZero_of_injective_ringHom f.injective
  have hc := (BSDOrbitDimension.upper (localCurve A (.inr p)) hp e).trans
    (Nat.pow_le_pow_left (torsion_le _ hp e W₀ hV) 2)
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod] at hc
  exact log_sq _ hc

include h hsf in
theorem compl (v : BSDTwistParity.Place) (hv : v ∈ S) :
    IsCompl (originalSubmodule (localCurve A v)) (twistedCondition A hr hs hd v) := by
  let := finiteDimensional_cohomology A v
  have hi := inside A hr hs hd h hsf v hv
  refine ⟨hi, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (originalSubmodule (localCurve A v))
    (twistedCondition A hr hs hd v)
  rw [hi.eq_bot, finrank_bot, equal_dimension A hr hs hd h hsf v hv] at ht
  exact le_antisymm (Submodule.finrank_le _) ((dim_le A hr hs hd h hsf v hv).trans (by omega))

open BSDLocalSplitting

include h hsf in
theorem decompose (u : U) : ∃ x : V, ∃ y : Z, Decomposes A hr hs hd u x y := by
  have he (v : S) : loc u v ∈ originalSubmodule (localCurve A v.val) ⊔
      twistedCondition A hr hs hd v.val := by
    rw [(compl A hr hs hd h hsf v.val v.property).sup_eq_top]
    exact Submodule.mem_top
  choose x hx y hy heq using fun v => Submodule.mem_sup.mp (he v)
  exact ⟨fun v => ⟨x v,hx v⟩, fun v => ⟨y v,hy v⟩, fun v => (heq v).symm⟩

include h hsf in
theorem projections :
    ∃ (a : U →ₗ[F] V) (b : U →ₗ[F] Z),
      (∀ u, Decomposes A hr hs hd u (a u) (b u)) ∧ a.ker = Y ∧ b.ker = X :=
  BSDLocalSplitting.split A hr hs hd h hsf (decompose A hr hs hd h hsf)

end BSDLocalComplement
#print axioms BSDLocalComplement.compl
#print axioms BSDLocalComplement.projections
