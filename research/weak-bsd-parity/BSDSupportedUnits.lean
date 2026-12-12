import BSDSplitDimension

/-! Distinguish products of rational primes and minus one by their local square classes. -/
namespace BSDSupportedUnits
open BSDHilbertForm BSDExceptionalHilbert Module
open BSDRationalHilbertReciprocity (generator generator_valuation_zero)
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


local notation "P" => BSDTwistParity.Place
variable (T : Finset P)

noncomputable def product (x : T → Bool) : ℚˣ :=
  ∏ v : T, if x v then generator (placeEquiv v.val) else 1

noncomputable abbrev embed (v : P) := Units.map (completionMap v).toMonoidHom

section
variable (p : Nat.Primes) [Fact p.val.Prime]
local notation "D" => ℚ_[p.val]

noncomputable def val : ℚˣ →* Multiplicative ℤ :=
  MonoidHom.mk' (fun u => Multiplicative.ofAdd (Padic.valuation ((u.val : ℚ) : D))) (by
    intro a b
    have ha : (a.val : D) ≠ 0 := by exact_mod_cast a.ne_zero
    have hb : (b.val : D) ≠ 0 := by exact_mod_cast b.ne_zero
    rw [Units.val_mul,Rat.cast_mul,Padic.valuation_mul ha hb]
    rfl)

theorem val_gen (i : Option Nat.Primes) :
    val p (generator i) = if i = some p then Multiplicative.ofAdd 1 else 1 := by
  change Multiplicative.ofAdd (Padic.valuation ((generator i : ℚ) : D)) = _
  by_cases h : i = some p
  · rw [if_pos h,h,show (generator (some p) : ℚ) = (p.val : ℚ) from rfl,
      Rat.cast_natCast,Padic.valuation_natCast,padicValNat_self]
    rfl
  rw [if_neg h,generator_valuation_zero p i h]
  rfl

theorem val_prod (x : T → Bool) (v : T) (hv : placeEquiv v.val = some p) :
    val p (product T x) = if x v then Multiplicative.ofAdd 1 else 1 := by
  unfold product
  rw [map_prod,Fintype.prod_eq_single v]
  · split <;> simp [val_gen,hv]
  intro w hw
  have hn : placeEquiv w.val ≠ some p := fun h => hw (Subtype.ext
    (placeEquiv.injective (h.trans hv.symm)))
  split <;> simp [val_gen,hn]

theorem val_outside (x : T → Bool) (h : placeEquiv.symm (some p) ∉ T) : val p (product T x) = 1 := by
  rw [product,map_prod]
  apply Finset.prod_eq_one
  intro v _
  have hn : placeEquiv v.val ≠ some p := fun he => h (by rw [← he,placeEquiv.symm_apply_apply]; exact v.property)
  split <;> simp [val_gen,hn]
end

theorem square_ratio {L : Type*} [Field L] [CharZero L] {v : P}
    (e : Completion v ≃+* L) (u w : ℚˣ) (h : cl (embed v u) = cl (embed v w)) :
    ∃ t : L, t^2 * (w.val : L) = (u.val : L) := by
  have he := congrArg (fun x : Sq (Completion v) => x.toMul) h
  obtain ⟨t,ht⟩ := QuotientGroup.eq_iff_div_mem.mp he
  have ht' : t^2 * embed v w = embed v u := by
    rw [show t^2 = embed v u / embed v w from ht,div_mul_cancel]
  have hu : t.val^2 * completionMap v w.val = completionMap v u.val := by
    have hx := congrArg Units.val ht'
    rw [Units.val_mul,Units.val_pow_eq_pow_val] at hx
    exact hx
  have he := congrArg e hu
  simp only [map_mul,map_pow,eq_ratCast (completionMap v),map_ratCast] at he
  exact ⟨e t.val,he⟩

theorem sign_prod (x : T → Bool) (v : T) (hv : placeEquiv v.val = none) :
    realSign (Units.map (Rat.castHom ℝ).toMonoidHom (product T x)) = if x v then -1 else 1 := by
  let f := realSign.comp (Units.map (Rat.castHom ℝ).toMonoidHom)
  have he (i : Option Nat.Primes) : f (generator i) = if i = none then -1 else 1 := by
    change (if ((generator i : ℚ) : ℝ) < 0 then (-1 : ℤˣ) else 1) = _
    cases i with
    | none => norm_num [generator]
    | some p =>
      rw [show (generator (some p) : ℚ) = (p.val : ℚ) from rfl,Rat.cast_natCast]
      simp
  change f (product T x) = _
  rw [product,map_prod,Fintype.prod_eq_single v]
  · split <;> simp [he,hv]
  intro w hw
  have hn : placeEquiv w.val ≠ none := fun h => hw (Subtype.ext
    (placeEquiv.injective (h.trans hv.symm)))
  split <;> simp [he,hn]


theorem distinguish (x y : T → Bool) (v : T)
    (h : cl (embed v.val (product T x)) = cl (embed v.val (product T y))) : x v = y v := by
  rcases v with ⟨i|p,hv⟩
  · have hi : i.IsReal := Subsingleton.elim Rat.infinitePlace i ▸ Rat.isReal_infinitePlace
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hi
    obtain ⟨t,ht⟩ := square_ratio (v := .inl i) e _ _ h
    have hn : (((product T x).val : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (product T x).ne_zero
    have ht' : t ≠ 0 := fun h => hn (by rw [← ht,h]; simp)
    let s := realSign.comp (Units.map (Rat.castHom ℝ).toMonoidHom)
    have he : s (product T x) = s (product T y) := by
      change (if ((product T x).val : ℝ) < 0 then (-1 : ℤˣ) else 1) =
        if ((product T y).val : ℝ) < 0 then (-1 : ℤˣ) else 1
      have hp := sq_pos_of_ne_zero ht'
      simp [← ht,mul_neg_iff,hp,hp.not_gt]
    let v : T := ⟨.inl i,hv⟩
    have h₁ : s (product T x) = if x v then -1 else 1 := sign_prod T x v rfl
    have h₂ : s (product T y) = if y v then -1 else 1 := sign_prod T y v rfl
    rw [h₁,h₂] at he
    exact (show ∀ a b : Bool, (if a then (-1 : ℤˣ) else 1) = (if b then -1 else 1) → a = b by decide) _ _ he
  · let q := Rat.HeightOneSpectrum.primesEquiv p
    let : Fact q.val.Prime := ⟨q.property⟩
    let v : T := ⟨.inr p,hv⟩
    let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
    obtain ⟨t,ht⟩ := square_ratio (v := .inr p) e _ _ h
    have hn : ((product T x).val : ℚ_[q.val]) ≠ 0 := by exact_mod_cast (product T x).ne_zero
    have hm : ((product T y).val : ℚ_[q.val]) ≠ 0 := by exact_mod_cast (product T y).ne_zero
    have ht' : t ≠ 0 := fun h => hn (by rw [← ht,h]; simp)
    have he := congrArg Padic.valuation ht
    rw [Padic.valuation_mul (pow_ne_zero 2 ht') hm, Padic.valuation_pow] at he
    change _ + (val q (product T y)).toAdd = (val q (product T x)).toAdd at he
    rw [val_prod T q x v rfl,val_prod T q y v rfl] at he
    change x v = y v
    cases hx : x v <;> cases hy : y v <;> simp [hx,hy] at he ⊢ <;> omega

end BSDSupportedUnits
#print axioms BSDSupportedUnits.distinguish
