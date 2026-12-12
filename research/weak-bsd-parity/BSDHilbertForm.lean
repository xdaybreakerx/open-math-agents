import BSDSplitAdditive
import BSDPadicHilbertNorm

/-! Nondegeneracy of the Hilbert symbol and its descent to a bilinear form over F₂. -/
namespace BSDHilbertForm
open BSDPadicHilbertNorm BSDQuadraticCharacters
open scoped Classical Padic

local notation "F" => ZMod 2
def exponent (v : ℤˣ) : F := if v = 1 then 0 else 1

theorem exponent_mul (v w : ℤˣ) : exponent (v*w) = exponent v + exponent w := by
  rcases Int.units_eq_one_or v with rfl|rfl <;>
    rcases Int.units_eq_one_or w with rfl|rfl <;> decide

theorem exponent_zero (v : ℤˣ) : exponent v = 0 ↔ v = 1 := by simp [exponent]

section
variable {p : ℕ} [Fact p.Prime]
local notation "I" => ℤ_[p]
local notation "K" => ℚ_[p]

theorem nonsquare_unit (hp : p ≠ 2) : ∃ u : Kˣ,
    (u : K).valuation = 0 ∧ ¬ IsSquare (PadicInt.toZMod (unitPart u : I)) := by
  have hn : ¬ Function.Surjective (fun x : ZMod p => x^2) := by
    intro h
    have he : (-1 : ZMod p) = 1 := (Finite.injective_iff_surjective.mpr h) (by simp)
    have hz : (2 : ZMod p) = 0 := by linear_combination -he
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact hp (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (Fact.out : p.Prime).ne_one)
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨z,hz⟩ := hn
  let t : I := z.val
  have ht : PadicInt.toZMod t = z := by simp [t]
  have hu : IsUnit t := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, ht]
    exact fun h => hz 0 (by simp [h])
  let u := Units.map (algebraMap I K).toMonoidHom hu.unit
  have h : ‖(u : K)‖ = 1 := PadicInt.norm_units hu.unit
  rw [Padic.norm_eq_zpow_neg_valuation u.ne_zero, ← zpow_zero (p : ℝ)] at h
  have hgt : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hv : (u : K).valuation = 0 := neg_eq_zero.mp ((zpow_right_strictMono₀ hgt).injective h)
  have he : (unitPart u : I) = t := by
    apply Subtype.ext
    rw [coe_unitPart,hv,neg_zero,zpow_zero,mul_one]
    rfl
  refine ⟨u,hv,?_⟩
  rw [he,ht,isSquare_iff_exists_sq]
  exact fun ⟨x,hx⟩ => hz x hx.symm

theorem radical (hp : p ≠ 2) (a : Kˣ) (h : ∀ b : Kˣ, oddSymbol a b = 1) :
    ∃ t : Kˣ, t^2 = a := by
  have he (b : Kˣ) := (representsNorm_iff hp a b).mp ((oddSymbol_one_iff hp a b).mp (h b))
  obtain ⟨u,hu,hn⟩ := nonsquare_unit hp
  have hv : (a : K).valuation % 2 = 0 := by
    by_contra hm
    exact hn (by simpa [hm,hu] using he u)
  let π := Units.mk0 (p : K) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hs : IsSquare (PadicInt.toZMod (unitPart a : I)) := by
    simpa [hv,π,Padic.valuation_p] using he π
  have hsq := (isSquare_unit_iff_residue hp _).mpr hs
  rw [isSquare_iff_exists_sq] at hsq
  obtain ⟨w,hw⟩ := hsq
  have ha := valuation_decompose a
  rw [hv,zpow_zero,one_mul,hw,← mul_pow] at ha
  generalize (p : K) ^ ((a : K).valuation / 2) * w = r at ha
  have hr : r ≠ 0 := fun hh => a.ne_zero (by rw [ha,hh]; simp)
  exact ⟨Units.mk0 r hr,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ha.symm)⟩
end

section
variable {K : Type*} [Field K]

abbrev Sq (K : Type*) [Field K] := Additive (SquareClasses K)
def cl (x : Kˣ) : Sq K := Additive.ofMul (QuotientGroup.mk x : SquareClasses K)

theorem cl_mul (x y : Kˣ) : cl (x*y) = cl x + cl y := by
  unfold cl
  rw [QuotientGroup.mk_mul]
  rfl

theorem onto : Function.Surjective (cl (K := K)) := by
  intro x
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective ((powMonoidHom 2 : Kˣ →* Kˣ).range) x.toMul
  exact ⟨u,Additive.toMul.injective hu⟩

noncomputable instance : Module F (Sq K) := AddCommGroup.zmodModule (fun x : Sq K => by
  obtain ⟨u,rfl⟩ := onto x
  rw [two_nsmul,← cl_mul,← pow_two]
  exact Additive.toMul.injective ((QuotientGroup.eq_one_iff (u^2)).mpr ⟨u,rfl⟩))

variable (H : Kˣ →* Kˣ →* ℤˣ)

theorem congr_left {x y : Kˣ} (h : cl x = cl y) (z : Kˣ) : H x z = H y z := by
  have he : (QuotientGroup.mk x : SquareClasses K) = QuotientGroup.mk y :=
    congrArg (fun u : Sq K => u.toMul) h
  obtain ⟨a,ha⟩ := QuotientGroup.eq_iff_div_mem.mp he
  change a^2 = x / y at ha
  have hx : a^2*y = x := by rw [ha,div_mul_cancel]
  rw [← hx,map_mul,MonoidHom.mul_apply,map_pow,MonoidHom.pow_apply,Int.units_sq,one_mul]

noncomputable def value (x y : Sq K) := exponent (H (onto x).choose (onto y).choose)

variable (hc : ∀ x y, H x y = H y x)
include hc in
theorem eval (x y : Kˣ) : value H (cl x) (cl y) = exponent (H x y) := by
  unfold value
  rw [congr_left H (onto (cl x)).choose_spec, hc, congr_left H (onto (cl y)).choose_spec, hc]

include hc in
theorem plus (x y z : Sq K) : value H (x+y) z = value H x z + value H y z := by
  obtain ⟨x,rfl⟩ := onto x
  obtain ⟨y,rfl⟩ := onto y
  obtain ⟨z,rfl⟩ := onto z
  rw [← cl_mul,eval H hc,eval H hc,eval H hc,map_mul,MonoidHom.mul_apply,exponent_mul]

noncomputable def bilinear (hc : ∀ x y, H x y = H y x) : LinearMap.BilinForm F (Sq K) := by
  have comm (x y : Sq K) : value H x y = value H y x := by unfold value; rw [hc]
  let f (x : Sq K) : Sq K →+ F := AddMonoidHom.mk' (value H x) (by
    intro y z
    rw [comm,plus H hc,comm y x,comm z x])
  let j (x : Sq K) : Sq K →ₗ[F] F := (f x).toZModLinearMap 2
  let g : Sq K →+ (Sq K →ₗ[F] F) := AddMonoidHom.mk' j
    (by intro x y; ext z; exact plus H hc x y z)
  exact g.toZModLinearMap 2
end

section
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] (e : K ≃+* ℚ_[p])

noncomputable def symbol : Kˣ →* Kˣ →* ℤˣ :=
  let f := Units.map e.toRingHom.toMonoidHom
  MonoidHom.mk' (fun x => (oddSymbol (f x)).comp f) (fun x y => by
    ext z
    simp [map_mul, MonoidHom.mul_apply])

theorem symmetric (x y : Kˣ) : symbol e x y = symbol e y x := oddSymbol_comm _ _

noncomputable def form : LinearMap.BilinForm F (Sq K) := bilinear (symbol e) (symmetric e)

theorem form_eval (x y : Kˣ) : form e (cl x) (cl y) = exponent (symbol e x y) :=
  eval (symbol e) (symmetric e) x y

theorem form_symm (x y : Sq K) : form e x y = form e y x := by
  obtain ⟨x,rfl⟩ := onto x
  obtain ⟨y,rfl⟩ := onto y
  rw [form_eval,form_eval,symmetric]

theorem nondegenerate (hp : p ≠ 2) : (form e).Nondegenerate := by
  have hl (x : Sq K) (hx : ∀ y, form e x y = 0) : x = 0 := by
    obtain ⟨x,rfl⟩ := onto x
    let f := Units.map e.toRingHom.toMonoidHom
    let g := Units.map e.symm.toRingHom.toMonoidHom
    have he (b : ℚ_[p]ˣ) : f (g b) = b := Units.ext (e.apply_symm_apply _)
    obtain ⟨t,ht⟩ := radical hp (f x) (fun b => by
      have ha := hx (cl (g b))
      rw [form_eval,exponent_zero] at ha
      rw [← he b]
      exact ha)
    have he' : (g t)^2 = x := by rw [← map_pow,ht]; exact Units.ext (e.symm_apply_apply _)
    exact Additive.toMul.injective ((QuotientGroup.eq_one_iff x).mpr ⟨g t,he'⟩)
  exact ⟨hl,fun x hx => hl x (fun y => (form_symm e x y).trans (hx y))⟩

end
end BSDHilbertForm
#print axioms BSDHilbertForm.nondegenerate
