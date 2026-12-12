import BSDSplitCharacter

/-! The descent coordinate of an actual Kummer class, including the exceptional root. -/
namespace BSDSplitKummerCoordinate
open BSDSplitCharacter
open BSDTwoKummer WeierstrassCurve Affine BSDSplitCubic
open BSDQuadraticCharacters BSDSplitConic BSDContinuousCohomology CategoryTheory TopRep
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] (W : Affine K) [W.IsElliptic]
local notation "Ω" => AlgebraicClosure K
local notation "i" => (algebraMap K Ω)
local notation "G" => (Ω ≃ₐ[K] Ω)
local notation "F" => ZMod 2
local notation "B" => Multiplicative F

theorem same {u : Kˣ} {v : K} {z w : Ω} (hz : z^2 = i u.val) (hw : w^2 = i v)
    (hn : w ≠ 0) (h : ∀ g : G, g z = z ↔ g w = w) :
    ∃ t : K, t ≠ 0 ∧ u.val = v*t^2 := by
  have hfix : ∀ g : G, g (z/w) = z/w := by
    intro g
    rw [map_div₀]
    by_cases he : g z = z
    · rw [he, (h g).mp he]
    have ha : g z = -z := (sq_eq_sq_iff_eq_or_eq_neg.mp
      (show (g z)^2 = z^2 by rw [← map_pow,hz,g.commutes])).resolve_left he
    have hb : g w = -w := (sq_eq_sq_iff_eq_or_eq_neg.mp
      (show (g w)^2 = w^2 by rw [← map_pow,hw,g.commutes])).resolve_left (mt (h g).mpr he)
    rw [ha,hb,neg_div_neg_eq]
  obtain ⟨t,ht⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  have hu : u.val = v*t^2 := by
    apply (algebraMap K Ω).injective
    rw [map_mul,map_pow,ht,← hz,← hw]
    field_simp
  exact ⟨t, fun h => u.ne_zero (by rw [hu,h]; simp),hu⟩

variable {a b c : K} (hW : W = model a b c)
local notation "V" => (model (i a) (i b) (i c))

include hW in
theorem class_injective : Function.Injective (classOf W) := by
  intro C D h
  obtain ⟨P,hP⟩ := (classOf_eq_iff W C D).mp h
  exact Subtype.ext (funext fun g => sub_eq_zero.mp ((hP g).trans (sub_eq_zero.mpr (BSDSplitCharacter.fixed W hW g P))))

section
theorem half_repr [WeierstrassCurve.IsElliptic V] {x y : K} (hxy : (V).Nonsingular (i x) (i y))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (Q : (V).Point) (hQ : (2 : ℕ) • Q = Point.some _ _ hxy) :
    ∃ z : Ω, z ≠ 0 ∧ z^2 = i (coord a b c x) ∧
      ∀ g : G, g z = z ↔ tag (i a) (splitPointMap a b c g Q - Q) := by
  have hfix (g : G) : splitPointMap a b c g ((2 : ℕ) • Q) = (2 : ℕ) • Q :=
    hQ.symm ▸ splitPointMap_fixed_base_coordinates a b c g hxy
  have hn := (algebraMap K Ω).injective.ne hab
  obtain ⟨χ,hχ,hfirst⟩ := scalar (i a) (i b) (i c) hn
  let ψ := characterOfHalf a b c Q hfix χ
  have hr : ∃ (u : Kˣ) (z : Ωˣ), u.val = coord a b c x ∧ Represents ψ u z := by
    by_cases hx : x = a
    · subst x
      have hy : i y = 0 := by
        have he := (model_equation_iff _ _ _ _ _).mp hxy.1
        rw [sub_self,zero_mul,zero_mul] at he
        exact sq_eq_zero_iff.mp he
      have he : (2 : ℕ) • Q = firstRoot (i a) (i b) (i c) := by
        rw [hQ]
        unfold firstRoot rootPoint
        rw [Point.some.injEq]
        exact ⟨rfl,hy⟩
      obtain ⟨u,z,hu,hz⟩ := character_of_half_first_root_representation a b c Q he hfix hab hac χ hχ hfirst
      exact ⟨u,z,by simpa [coord,coeff,rootProduct] using hu,hz⟩
    · obtain ⟨z,hz⟩ := character_of_half_representation a b c hxy Q hQ (sub_ne_zero.mpr hx)
        hab hac hbc χ hχ hfirst ψ (fun _ => rfl)
      exact ⟨_,z,by simp [coord,hx],hz⟩
  obtain ⟨u,z,hu,hz⟩ := hr
  refine ⟨z.val,z.ne_zero,by rw [← hu]; exact hz.1,?_⟩
  intro g
  rw [fixed_iff hz,tag_iff]
  exact scalar_zero_iff_first _ _ _ hn χ hχ hfirst (displacement a b c Q g (hfix g))

end
include hW in
theorem at_zero {C : cocycles W} {u : Kˣ} (hu : Witness W a C u) (hz : classOf W C = 0) :
    ∃ t : K, t ≠ 0 ∧ u.val = 1*t^2 := by
  have he := class_injective W hW (hz.trans (map_zero (classOf W)).symm)
  subst C
  obtain ⟨z,hz',ht⟩ := hu
  exact same hz' (w := 1) (by simp) one_ne_zero (fun g =>
    (ht g).trans (iff_of_true (Or.inl rfl) (map_one g)))

include hW in
theorem at_point {C : cocycles W} {u : Kˣ} (hu : Witness W a C u)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x y : K} (hxy : W.Nonsingular x y) (he : classOf W C = pointKummer W (.some x y hxy)) :
    ∃ t : K, t ≠ 0 ∧ u.val = coord a b c x * t^2 := by
  let := (show (V).IsElliptic from (eqn W hW) ▸ (inferInstanceAs (W.map i).IsElliptic))
  obtain ⟨P,hP⟩ := halfDouble_surjective W (pointEquivFixed W (.some x y hxy))
  have hp : (2 : ℕ) • P.val = (pointEquivFixed W (.some x y hxy)).val := congrArg Subtype.val hP
  have hC := class_injective W hW (he.trans (pointKummer_half W _ P hp))
  subst C
  let e := pointModelCongr (eqn W hW)
  have hQ : ∃ h : (V).Nonsingular (i x) (i y), (2 : ℕ) • e P.val = Point.some _ _ h := by
    have hj := (map_nsmul e 2 P.val).symm.trans (congrArg e hp)
    rw [pointEquivFixed_eval] at hj
    erw [Point.map_some (W' := W) (Algebra.ofId K Ω)] at hj
    exact ⟨_,hj.trans (pointModelCongr_some (eqn W hW) _)⟩
  obtain ⟨h,hq⟩ := hQ
  obtain ⟨w,hw,hs,hf⟩ := half_repr h hab hac hbc _ hq
  obtain ⟨z,hz,ht⟩ := hu
  refine same hz hs hw (fun g => (ht g).trans (Iff.trans ?_ (hf g).symm))
  have hj : e ((halfCocycle W P).val g) = splitPointMap a b c g (e P.val) - e P.val :=
    (map_sub e _ _).trans (congrArg (· - e P.val) (equivariant W hW g _))
  exact (tag_congr (eqn W hW) (i a) ((halfCocycle W P).val g)).symm.trans
    (iff_of_eq (congrArg (tag (i a)) hj))

end BSDSplitKummerCoordinate
#print axioms BSDSplitKummerCoordinate.at_point
