import BSDExceptionalHilbert
import BSDSplitIsotropic

/-! Perfect pairings on square classes for all completions of the rationals. -/
namespace BSDAllHilbertForms
open BSDHilbertForm BSDExceptionalHilbert BSDDyadicHilbertNorm
open BSDPadicHilbertNorm BSDTwistParity NumberField
open scoped Classical Padic

local notation "F" => ZMod 2
local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective

def Perfect (K : Type*) [Field K] : Prop :=
  ∃ B : LinearMap.BilinForm F (Sq K), B.Nondegenerate ∧
    ∀ x y : Kˣ, B (cl x) (cl y) = 0 ↔ BSDSplitConic.norm x.val y.val

theorem transfer {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    (H : Lˣ →* Lˣ →* ℤˣ) (hc : ∀ x y, H x y = H y x)
    (ht : ∀ x y, H x y = 1 ↔ BSDSplitConic.norm x.val y.val)
    (hr : ∀ a, (∀ b, H a b = 1) → ∃ t, t^2 = a) : Perfect K := by
  let f := Units.map e.toRingHom.toMonoidHom
  let g := Units.map e.symm.toRingHom.toMonoidHom
  let m : Kˣ →* Kˣ →* ℤˣ :=
    MonoidHom.mk' (fun x => (H (f x)).comp f) (fun x y => by
      ext z
      simp [map_mul, MonoidHom.mul_apply])
  have hm (x y : Kˣ) : m x y = m y x := hc _ _
  let B := bilinear m hm
  have hv (x y : Kˣ) : B (cl x) (cl y) = 0 ↔ H (f x) (f y) = 1 :=
    (congrArg (· = 0) (BSDHilbertForm.eval m hm x y)).to_iff.trans (exponent_zero _)
  have hl (x : Sq K) (hx : ∀ y, B x y = 0) : x = 0 := by
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨t,ht⟩ := hr (f x) (fun b => by
      have he : f (g b) = b := Units.ext (e.apply_symm_apply _)
      exact he ▸ (hv x (g b)).mp (hx _))
    have he' : (g t)^2 = x := by rw [← map_pow,ht]; exact Units.ext (e.symm_apply_apply _)
    exact Additive.toMul.injective ((QuotientGroup.eq_one_iff x).mpr ⟨g t,he'⟩)
  have hb (x y : Sq K) : B x y = B y x := by
    change exponent (m _ _) = exponent (m _ _)
    rw [hm]
  refine ⟨B,⟨hl,fun x hx => hl x (fun y => (hb x y).trans (hx y))⟩,?_⟩
  intro x y
  rw [hv,ht]
  change (∃ s t : L, s^2 = e x.val + e y.val * t^2) ↔ _
  constructor
  · rintro ⟨s,t,hst⟩
    exact ⟨e.symm s,e.symm t,by
      apply e.injective
      rw [map_add,map_mul,map_pow,map_pow,e.apply_symm_apply,e.apply_symm_apply,hst]⟩
  · rintro ⟨s,t,hst⟩
    exact ⟨e s,e t,by rw [← map_pow,hst,map_add,map_mul,map_pow]⟩

theorem finite_place {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] (e : K ≃+* ℚ_[p]) :
    Perfect K := by
  by_cases h : p = 2
  · subst p
    exact transfer e dyadicSymbol symm_two dyadicSymbol_one_iff radical_two
  exact transfer e oddSymbol oddSymbol_comm (oddSymbol_one_iff h) (radical h)

theorem perfect (v : BSDTwistParity.Place) : Perfect (Completion v) := by
  rcases v with i|p
  · have hi : i.IsReal := Subsingleton.elim Rat.infinitePlace i ▸ Rat.isReal_infinitePlace
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hi
    exact transfer e realSymbol (fun x y => by simp only [real_apply,and_comm]) real_iff radical_real
  · let : Fact (Rat.HeightOneSpectrum.primesEquiv p).val.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv p).property⟩
    exact finite_place (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv

end BSDAllHilbertForms
#print axioms BSDAllHilbertForms.perfect
