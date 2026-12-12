import BSDTwistRootNumber

/-! A conic that splits on the two-descent images of a split cubic and all its twists. -/
namespace BSDSplitConic
variable {K : Type*} [Field K]

def coeff (a b c : K) := (a-b)*(a-c)
open scoped Classical in
noncomputable def coord (a b c x : K) := if x = a then coeff a b c else x-a
def norm (u v : K) := ∃ x y : K, x^2 = u + v*y^2
def test (a b c u v : K) := norm (u*coeff a b c) (v*coeff b a c)

theorem scale {u v : K} (h : norm u v) {r s : K} (hs : s ≠ 0) :
    norm (u*r^2) (v*s^2) := by
  obtain ⟨x,y,he⟩ := h
  refine ⟨x*r,y*r/s,?_⟩
  rw [mul_pow x, he]
  field_simp

theorem infinity (a b c : K) : test a b c 1 1 := by
  exact ⟨a-b,1,by unfold coeff; ring⟩

theorem affine [CharZero K] {a b c x y : K} (hab : a ≠ b) (hbc : b ≠ c)
    (he : y^2 = (x-a)*(x-b)*(x-c)) : test a b c (coord a b c x) (coord b a c x) := by
  unfold test coord
  split_ifs with ha hb hb
  · exact (hab (ha.symm.trans hb)).elim
  · exact ⟨coeff a b c,0,by ring⟩
  · have hn : coeff b a c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc)
    let u := (x-a)*coeff a b c
    refine ⟨(u+1)/2,(u-1)/(2*coeff b a c),?_⟩
    change ((u+1)/2)^2 = u + _
    field_simp
    ring
  · have hn := sub_ne_zero.mpr hb
    refine ⟨(a-b)*y/(x-b),(x-a)/(x-b),?_⟩
    rw [div_pow,mul_pow,he]
    unfold coeff
    field_simp
    ring

theorem twist {a b c d u v : K} (hd : d ≠ 0) (ht : test (d*a) (d*b) (d*c) u v) :
    test a b c u v := by
  have h := scale ht (r := d⁻¹) (inv_ne_zero hd)
  unfold test
  convert h using 1 <;> unfold coeff <;> field_simp

theorem change_reps {a b c u v r s : K} (ht : test a b c u v) (hs : s ≠ 0) :
    test a b c (u*r^2) (v*s^2) := by
  unfold test
  rw [mul_right_comm u,mul_right_comm v]
  exact scale ht hs

open BSDTwistRootNumber BSDTwistParity

noncomputable def obstruction (a b c : ℚ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (u v : ℚˣ) (w : Place) : ℤ :=
  hilbertSymbolAt w (u * Units.mk0 (coeff a b c) (mul_ne_zero (sub_ne_zero.mpr hab)
    (sub_ne_zero.mpr hac))) (v * Units.mk0 (coeff b a c) (mul_ne_zero (sub_ne_zero.mpr hab.symm)
      (sub_ne_zero.mpr hbc)))

theorem one_iff (a b c : ℚ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (u v : ℚˣ) (w : Place) :
    obstruction a b c hab hac hbc u v w = 1 ↔
      test (completionMap w a) (completionMap w b) (completionMap w c)
        (completionMap w u.val) (completionMap w v.val) := by
  rw [obstruction, hilbertSymbolAt_one_iff]
  simp only [Units.val_mul, Units.val_mk0, test, norm,
    coeff, map_mul, map_sub]

theorem product (a b c : ℚ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (u v : ℚˣ) (S : Finset Place)
    (h : ∀ w ∉ S, test (completionMap w a) (completionMap w b) (completionMap w c)
      (completionMap w u.val) (completionMap w v.val)) :
    ∏ w ∈ S, obstruction a b c hab hac hbc u v w = 1 := by
  rw [← finprod_eq_prod_of_mulSupport_subset (obstruction a b c hab hac hbc u v) (s := S)
    (fun w hw => by
      by_contra hm
      exact hw ((one_iff a b c hab hac hbc u v w).mpr (h w hm)))]
  exact hilbertSymbolAt_finprod _ _

end BSDSplitConic
#print axioms BSDSplitConic.affine
#print axioms BSDSplitConic.product
