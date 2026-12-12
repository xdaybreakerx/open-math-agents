import BSDFiniteAlternation

/-! Parity of reduced two-torsion from finite lifting obstructions. -/
namespace BSDDivisibilityParity
open Module BSDPersistentTateModule BSDReducedPrimary
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1 (layer_finite)
local notation "F" => ZMod 2
variable (A : Type*) [AddCommGroup A]

noncomputable instance twoModule : Module F (layer A 1) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext x.property)

noncomputable def project (n : ℕ) : layer A (n+1) →+ layer A 1 :=
  ((nsmulAddMonoidHom (2^n : ℕ)).comp (layer A (n+1)).subtype).codRestrict _ (by
    intro x
    change (2 : ℕ) • (2^n : ℕ) • x.val = 0
    rw [← mul_smul,← pow_succ']
    exact x.property)

def Test (n : ℕ) : Prop :=
  ∃ g : layer A (n+1) →+ Dual F (layer A 1),
    (∀ x, g x (project A n x) = 0) ∧
    (∀ x, g x = 0 ↔ ∃ y : A, (2 : ℕ) • y = x.val)

variable (n : ℕ)
local notation "Z" => layer A (n+1)
local notation "V" => layer A 1
local notation "f" => project A n

theorem first_equiv : Nonempty ({x : Z // (2 : ℕ) • x = 0} ≃ V) := by
  refine ⟨⟨fun x => ⟨x.val.val,congrArg Subtype.val x.property⟩,
    fun x => ⟨⟨x.val,?_⟩,Subtype.ext x.property⟩,fun _ => rfl,fun _ => rfl⟩⟩
  change (2^(n+1) : ℕ) • x.val = 0
  rw [pow_succ,mul_smul,show (2 : ℕ) • x.val = 0 from x.property,smul_zero]

theorem joint_card [Finite (Z)] (g : Z →+ Dual F V)
    (hg : ∀ x, g x = 0 ↔ ∃ y : A, (2 : ℕ) • y = x.val) :
    Nat.card ((f).prod g).range = Nat.card V := by
  let m := (nsmulAddMonoidHom 2 : Z →+ Z)
  have he : ((f).prod g).ker = m.range := by
    ext x
    constructor
    · intro h
      have h' : (f x,g x) = 0 := h
      have hx : (2^n : ℕ) • x.val = 0 := congrArg Subtype.val (congrArg Prod.fst h')
      obtain ⟨y,hy⟩ := (hg x).mp (congrArg Prod.snd h')
      have hz : (2^(n+1) : ℕ) • y = 0 := by rw [pow_succ,mul_smul,hy,hx]
      exact ⟨⟨y,hz⟩,Subtype.ext hy⟩
    rintro ⟨y,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    refine Prod.ext (Subtype.ext ?_) ((hg _).mpr ⟨y.val,rfl⟩)
    change (2^n : ℕ) • (2 : ℕ) • y.val = 0
    rw [← mul_smul,← pow_succ]
    exact y.property
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ((f).prod g)).toEquiv,he]
  exact (BSDQuadraticNorm.card_quotientDoubles_eq_card_twoTorsion (A := Z)).trans
    (Nat.card_congr (first_equiv A n).some)

theorem range_project : (f).range.map (layer A 1).subtype = orderTwoImage A n := by
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨(f y).property,y.val,rfl⟩
  rintro ⟨hx,y,hy⟩
  have hz : (2^(n+1) : ℕ) • y = 0 := by
    rw [pow_succ',mul_smul,show (2^n : ℕ) • y = x from hy]
    exact hx
  exact ⟨⟨x,hx⟩,⟨⟨y,hz⟩,Subtype.ext hy⟩,rfl⟩

theorem range_kernel (g : Z →+ Dual F V)
    (hg : ∀ x, g x = 0 ↔ ∃ y : A, (2 : ℕ) • y = x.val) :
    (g.ker.map f).map (layer A 1).subtype = orderTwoImage A (n+1) := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨z,hz⟩ := (hg y).mp hy
    refine ⟨(f y).property,z,?_⟩
    change (2^(n+1) : ℕ) • z = (2^n : ℕ) • y.val
    rw [pow_succ,mul_smul,hz]
  rintro ⟨hx,y,hy⟩
  have he : (2^n : ℕ) • (2 : ℕ) • y = x := by rw [← mul_smul,← pow_succ]; exact hy
  have hz : (2^(n+1) : ℕ) • (2 : ℕ) • y = 0 := by rw [pow_succ',mul_smul,he]; exact hx
  exact ⟨⟨x,hx⟩,⟨⟨(2 : ℕ) • y,hz⟩,(hg _).mpr ⟨y,rfl⟩,Subtype.ext he⟩,rfl⟩


theorem step (hf : {x : A | (2 : ℕ) • x = 0}.Finite) (h : Test A n) :
    Nat.log 2 (Nat.card (orderTwoImage A n)) % 2 =
      Nat.log 2 (Nat.card (orderTwoImage A (n+1))) % 2 := by
  let : Finite (V) := Set.finite_coe_iff.mpr hf
  let : Finite (Z) := Set.finite_coe_iff.mpr (layer_finite hf (n+1))
  obtain ⟨g,ha,hg⟩ := h
  rw [← range_project A n,← range_kernel A n g hg,AddSubgroup.card_map_of_injective
    (layer A 1).subtype_injective,AddSubgroup.card_map_of_injective (layer A 1).subtype_injective]
  exact BSDFiniteAlternation.parity_card (project A n) g ha (joint_card A n g hg)

theorem even (hf : {x : A | (2 : ℕ) • x = 0}.Finite) (h : ∀ k, Test A k) :
    Even (Nat.log 2 (Nat.card (layer (Reduced A) 1))) := by
  have he (k : ℕ) : Nat.log 2 (Nat.card (layer A 1)) % 2 =
      Nat.log 2 (Nat.card (orderTwoImage A k)) % 2 := by
    induction k with
    | zero =>
      have h₀ : orderTwoImage A 0 = layer A 1 := by
        ext x
        exact ⟨fun hx => hx.1,fun hx => ⟨hx,x,one_smul ℕ x⟩⟩
      rw [h₀]
    | succ m ih => exact ih.trans (step A m hf (h m))
  obtain ⟨N,hN⟩ := eventually_orderTwoImage_eq_persistent A hf
  have hh := he N
  rw [hN N le_rfl,log_firstLayer_eq_rank_add_reduced A hf,
    BSDPadicTateModule.padicRank_eq_log_persistentTwo A hf] at hh
  rw [Nat.even_iff]
  omega

open WeierstrassCurve BSDPrimarySelmerExponent BSDContinuousCohomology in
theorem sha (E : Affine ℚ) [E.IsElliptic] (h : ∀ k, Test E.tateShafarevich k) :
    Even (reducedShaTwoLog E) := by
  let : Finite (Quotient (dyadicSelmerSetoid E 1)) := finite_registered_two_selmer E
  obtain ⟨i⟩ := sha_layer_embeds_in_selmer E 1
  exact even E.tateShafarevich (Set.finite_coe_iff.mp (Finite.of_injective i i.injective)) h

end BSDDivisibilityParity
#print axioms BSDDivisibilityParity.step
#print axioms BSDDivisibilityParity.sha
