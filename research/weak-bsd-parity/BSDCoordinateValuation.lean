import BSDSplitReduction

/-! Valuation parity on square classes and the image of the local Kummer map. -/
namespace BSDCoordinateValuation
open BSDHilbertForm BSDSplitKummerCoordinate BSDSplitCharacter BSDSplitConic BSDSplitCubic
open BSDTwoKummer BSDLocalKummerCohomology WeierstrassCurve BSDQuadraticCharacters
open WithZero Module
open scoped Classical Padic

local notation "F" => ZMod 2
variable {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))

noncomputable def logBit (x : Kˣ) : F := ((log (v x.val) : ℤ) : F)

theorem logBit_zero (x : Kˣ) : logBit v x = 0 ↔ (2 : ℤ) ∣ log (v x.val) := by
  rw [logBit,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

theorem logBit_congr {x y : Kˣ} (h : cl x = cl y) : logBit v x = logBit v y := by
  have he := (logBit_zero v x).trans
    ((even_log_iff_of_eq_square_class v (congrArg (fun z : Sq K => z.toMul) h)).trans
      (logBit_zero v y).symm)
  exact (show ∀ x y : F, (x = 0 ↔ y = 0) → x = y by decide) _ _ he

noncomputable def bit (a : Sq K) : F := logBit v (onto a).choose
theorem bit_eval (x : Kˣ) : bit v (cl x) = logBit v x := logBit_congr v (onto (cl x)).choose_spec

noncomputable def linear : Sq K →ₗ[F] F := by
  let f : Sq K →+ F := AddMonoidHom.mk' (bit v) (by
    intro x y
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    rw [← cl_mul,bit_eval,bit_eval,bit_eval]
    unfold logBit
    rw [Units.val_mul,map_mul,log_mul ((map_ne_zero v).mpr x.ne_zero)
      ((map_ne_zero v).mpr y.ne_zero),Int.cast_add])
  exact f.toZModLinearMap 2

theorem linear_eval (x : Kˣ) : linear v (cl x) = logBit v x := bit_eval v x

variable [CharZero K] (W : Affine K) [W.IsElliptic]
noncomputable local instance : Module F (H1 W) := cohomologyModule W
variable {a b c : K} (hW : W = model a b c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

def Integral (a b c : K) : Prop :=
  v a ≤ 1 ∧ v b ≤ 1 ∧ v c ≤ 1 ∧ v (b-a) = 1 ∧ v (c-a) = 1 ∧ v (c-b) = 1

omit [CharZero K] in
theorem swap (h : Integral v a b c) : Integral v b a c :=
  ⟨h.2.1,h.1,h.2.2.1,by rw [← neg_sub,v.map_neg,h.2.2.2.1],h.2.2.2.2.2,h.2.2.2.2.1⟩

omit [CharZero K] in
theorem coord_even (h : Integral v a b c) {x y : K} (he : y^2 = (x-a)*(x-b)*(x-c)) :
    (2 : ℤ) ∣ log (v (coord a b c x)) := by
  unfold coord
  split
  · rw [coeff,map_mul,← neg_sub b a,← neg_sub c a,v.map_neg,v.map_neg,h.2.2.2.1,h.2.2.2.2.1]
    simp
  rename_i hn
  exact split_cubic_nonzero_coordinate_even v a b c x y (sub_ne_zero.mpr hn) h.1 h.2.1 h.2.2.1
    h.2.2.2.1 h.2.2.2.2.1 he

include hW hab hac hbc in
theorem on_image (h : Integral v a b c) {C : cocycles W} {u : Kˣ} (hu : Witness W a C u)
    (hi : classOf W C ∈ (pointKummer W).range) : logBit v u = 0 := by
  apply (logBit_zero v u).mpr
  have hs (z t : K) (ht : t ≠ 0) (he : u.val = z*t^2) (hz : (2 : ℤ) ∣ log (v z)) :
      (2 : ℤ) ∣ log (v u.val) := by
    have hn := (mul_ne_zero_iff.mp (show z*t^2 ≠ 0 from he ▸ u.ne_zero)).1
    rw [he,map_mul,map_pow,log_mul ((map_ne_zero v).mpr hn)
      (pow_ne_zero _ ((map_ne_zero v).mpr ht)),log_pow,Int.nsmul_eq_mul,Nat.cast_ofNat]
    omega
  obtain ⟨P,hP⟩ := hi
  cases P with
  | zero =>
    obtain ⟨r,hr,he⟩ := at_zero W hW hu (hP.symm.trans (map_zero _))
    exact hs _ _ hr he (by simp)
  | some x y hxy =>
    obtain ⟨r,hr,he⟩ := at_point W hW hu hab hac hbc hxy hP.symm
    exact hs _ _ hr he (coord_even v h ((model_equation_iff _ _ _ _ _).mp (hW ▸ hxy.1)))

noncomputable def parity (hW : W = model a b c) (hab : a ≠ b) :
    H1 W →ₗ[F] F × F :=
  ((linear v).prodMap (linear v)).comp (BSDSplitDescent.equiv W hW hab).toLinearMap

theorem parity_eval {C : cocycles W} {u w : Kˣ} (hu : Witness W a C u) (hw : Witness W b C w) :
    parity v W hW hab (classOf W C) = (logBit v u,logBit v w) := by
  have he : BSDSplitDescent.equiv W hW hab (classOf W C) = (cl u,cl w) :=
    Prod.ext (BSDSplitAdditive.component_eq W hW hab hu)
      (BSDSplitAdditive.component_eq W (hW.trans (model_swap_first_two a b c)) hab.symm hw)
  change ((linear v).prodMap (linear v)) (BSDSplitDescent.equiv W hW hab (classOf W C)) = _
  rw [he]
  exact Prod.ext (linear_eval v u) (linear_eval v w)


theorem onto_parity (hp : ∃ u : Kˣ, logBit v u = 1) : Function.Surjective (parity v W hW hab) := by
  obtain ⟨u,hu⟩ := hp
  have hl : Function.Surjective (linear v) := by
    intro t
    fin_cases t
    · exact ⟨0,map_zero _⟩
    exact ⟨cl u,(linear_eval v u).trans hu⟩
  rintro ⟨x,y⟩
  obtain ⟨a',ha⟩ := hl x
  obtain ⟨b',hb⟩ := hl y
  let e := BSDSplitDescent.equiv W hW hab
  refine ⟨e.symm (a',b'),?_⟩
  change (linear v).prodMap (linear v) (e (e.symm (a',b'))) = _
  rw [e.apply_symm_apply]
  exact Prod.ext ha hb

include hW hab hac hbc in
theorem kernel [FiniteDimensional F (H1 W)] (hp : ∃ u : Kˣ, logBit v u = 1)
    (h : Integral v a b c) (hd : finrank F (H1 W) ≤ 4)
    (hk : 2 ≤ finrank F (originalSubmodule W)) :
    originalSubmodule W = (parity v W hW hab).ker := by
  have hle : originalSubmodule W ≤ (parity v W hW hab).ker := by
    intro x hx
    obtain ⟨C,rfl⟩ := classOf_surjective W x
    obtain ⟨u,hu⟩ := exists_witness W hW hab C
    have hW' := hW.trans (model_swap_first_two a b c)
    obtain ⟨w,hw⟩ := exists_witness W hW' hab.symm C
    rw [LinearMap.mem_ker,parity_eval v W hW hab hu hw,on_image v W hW hab hac hbc h hu hx,
      on_image v W hW' hab.symm hbc hac (swap v h) hw hx]
    rfl
  have he := LinearMap.finrank_range_add_finrank_ker (parity v W hW hab)
  rw [LinearMap.range_eq_top.mpr (onto_parity v W hW hab hp),finrank_top,finrank_prod,
    finrank_self] at he
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

end BSDCoordinateValuation
#print axioms BSDCoordinateValuation.kernel
