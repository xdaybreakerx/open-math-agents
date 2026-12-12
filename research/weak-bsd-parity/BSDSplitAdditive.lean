import BSDSplitTwistConic

/-! The two descent coordinates define an injection of H¹ into a pair of square classes. -/
namespace BSDSplitAdditive
open BSDSplitCharacter BSDSplitKummerCoordinate
open BSDTwoKummer WeierstrassCurve Affine BSDSplitCubic
open BSDQuadraticCharacters BSDSplitConic BSDContinuousCohomology CategoryTheory TopRep
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] (W : Affine K) [W.IsElliptic]
local notation "Ω" => AlgebraicClosure K
local notation "i" => (algebraMap K Ω)
local notation "G" => (Ω ≃ₐ[K] Ω)
local notation "F" => ZMod 2
local notation "B" => Multiplicative F
variable {a b c : K} (hW : W = model a b c) (hab : a ≠ b)
local notation "V" => (model (i a) (i b) (i c))

include hW hab in
theorem tag_add (C D : cocycles W) (g : G) :
    tag (E := W⁄Ω) (i a) ((C+D : cocycles W).val g) ↔
      (tag (E := W⁄Ω) (i a) (C.val g) ↔ tag (E := W⁄Ω) (i a) (D.val g)) := by
  let := (show (V).IsElliptic from (eqn W hW) ▸ (inferInstanceAs (W.map i).IsElliptic))
  let e := pointModelCongr (eqn W hW)
  let T (A : cocycles W) : TwoTorsion (i a) (i b) (i c) :=
    ⟨e (A.val g),(map_nsmul e 2 _).symm.trans
      ((congrArg e (A.property.2.1 g)).trans (map_zero e))⟩
  have hn := (algebraMap K Ω).injective.ne hab
  obtain ⟨χ,hχ,ht⟩ := scalar (i a) (i b) (i c) hn
  have h (A : cocycles W) : tag (E := W⁄Ω) (i a) (A.val g) ↔ χ (T A) = 0 :=
    ((scalar_zero_iff_first _ _ _ hn χ hχ ht (T A)).trans
      ((tag_iff (T A).val).symm.trans (tag_congr (eqn W hW) (i a) (A.val g)))).symm
  have he : T (C+D) = T C + T D := Subtype.ext (map_add e _ _)
  rw [h,h,h,he,map_add]
  exact (show ∀ x y : F, x + y = 0 ↔ (x = 0 ↔ y = 0) by decide) _ _

omit [W.IsElliptic] in
theorem same_class {C : cocycles W} {u v : Kˣ} (hu : Witness W a C u) (hv : Witness W a C v) :
    (QuotientGroup.mk u : SquareClasses K) = QuotientGroup.mk v := by
  obtain ⟨z,hz,h₁⟩ := hu
  obtain ⟨w,hw,h₂⟩ := hv
  have hn : w ≠ 0 := fun he => (map_ne_zero (algebraMap K Ω)).mpr v.ne_zero
    (by rw [← hw, he]; simp)
  obtain ⟨t,ht,h⟩ := same hz hw hn (fun g => (h₁ g).trans (h₂ g).symm)
  refine QuotientGroup.eq_iff_div_mem.mpr ⟨Units.mk0 t ht,Units.ext ?_⟩
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_mk0]
  rw [h,mul_div_cancel_left₀ _ v.ne_zero]

include hW hab in
theorem mul {C D : cocycles W} {u v : Kˣ} (hu : Witness W a C u) (hv : Witness W a D v) :
    Witness W a (C+D) (u*v) := by
  obtain ⟨z,hz,h₁⟩ := hu
  obtain ⟨w,hw,h₂⟩ := hv
  refine ⟨z*w,by rw [mul_pow,hz,hw,Units.val_mul,map_mul],?_⟩
  intro g
  rw [tag_add W hW hab, ← h₁, ← h₂, map_mul]
  have hn : z ≠ 0 := fun he => (map_ne_zero (algebraMap K Ω)).mpr u.ne_zero
    (by rw [← hz, he]; simp)
  have hm : w ≠ 0 := fun he => (map_ne_zero (algebraMap K Ω)).mpr v.ne_zero
    (by rw [← hw, he]; simp)
  have neg (x : Ω) (hx : x ≠ 0) : -x ≠ x := fun h => hx ((mul_eq_zero.mp
    (show (2 : Ω)*x = 0 by linear_combination -h)).resolve_left two_ne_zero)
  have hz' : g z = z ∨ g z = -z := sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rw [← map_pow,hz,g.commutes])
  have hw' : g w = w ∨ g w = -w := sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rw [← map_pow,hw,g.commutes])
  rcases hz' with h|h <;> rcases hw' with k|k <;>
    simp [h,k,neg z hn,neg w hm,neg (z*w) (mul_ne_zero hn hm)]

local notation "S" => Additive (SquareClasses K)

noncomputable def read (hW : W = model a b c) (hab : a ≠ b) (x : H1 W) : Kˣ :=
  (exists_witness W hW hab ((classOf_surjective W x).choose)).choose

theorem read_spec (C : cocycles W) : Witness W a C (read W hW hab (classOf W C)) := by
  have he : (classOf_surjective W (classOf W C)).choose = C :=
    class_injective W hW (classOf_surjective W _).choose_spec
  have hu := (exists_witness W hW hab (classOf_surjective W (classOf W C)).choose).choose_spec
  exact (congrArg (fun D => Witness W a D (read W hW hab (classOf W C))) he).mp hu

noncomputable def component (hW : W = model a b c) (hab : a ≠ b) : H1 W →+ S :=
  AddMonoidHom.mk' (fun x => Additive.ofMul (QuotientGroup.mk (read W hW hab x) : SquareClasses K)) (by
    intro x y
    obtain ⟨C,rfl⟩ := classOf_surjective W x
    obtain ⟨D,rfl⟩ := classOf_surjective W y
    rw [← map_add]
    have he := same_class W (read_spec W hW hab (C+D))
      (mul W hW hab (read_spec W hW hab C) (read_spec W hW hab D))
    rw [QuotientGroup.mk_mul] at he
    exact Additive.toMul.injective he)

theorem component_eq {u : Kˣ} {C : cocycles W} (hu : Witness W a C u) :
    component W hW hab (classOf W C) = Additive.ofMul (QuotientGroup.mk u : SquareClasses K) :=
  Additive.toMul.injective (same_class W (read_spec W hW hab C) hu)

theorem zero_tag (C : cocycles W) (h : component W hW hab (classOf W C) = 0)
    (g : G) : tag (E := W⁄Ω) (i a) (C.val g) := by
  let u := read W hW hab (classOf W C)
  obtain ⟨z,hz,ht⟩ := read_spec W hW hab C
  have h' := congrArg (fun x : S => x.toMul) h
  obtain ⟨t,he⟩ := (QuotientGroup.eq_one_iff u).mp
    (show (QuotientGroup.mk u : SquareClasses K) = 1 from h')
  have he' : t.val^2 = u.val := by
    simpa only [powMonoidHom_apply,Units.val_pow_eq_pow_val] using congrArg Units.val he
  have hs : z^2 = (i t.val)^2 := hz.trans (by rw [← map_pow, he'])
  apply (ht g).mp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hj|hj <;> simp [hj,g.commutes]

noncomputable def pair (hW : W = model a b c) (hab : a ≠ b) : H1 W →+ S × S :=
  (component W hW hab).prod (component W (hW.trans (model_swap_first_two a b c)) hab.symm)

theorem injective : Function.Injective (pair W hW hab) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨C,rfl⟩ := classOf_surjective W x
  have hC : C = 0 := by
    apply Subtype.ext
    funext g
    have ha := zero_tag W hW hab C (congrArg Prod.fst hx) g
    have hb := zero_tag W (hW.trans (model_swap_first_two a b c)) hab.symm C (congrArg Prod.snd hx) g
    rcases ha with ha|⟨h₁,ha⟩
    · exact ha
    rcases hb with hb|⟨h₂,hb⟩
    · exact hb
    exact (hab ((algebraMap K Ω).injective (Point.some.inj (ha.symm.trans hb)).1)).elim
  rw [hC,map_zero]

end BSDSplitAdditive
#print axioms BSDSplitAdditive.injective
