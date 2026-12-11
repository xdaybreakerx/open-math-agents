import BSDRamifiedSupport

/-! The two Selmer groups inside the same relaxed global cohomology group. -/
namespace BSDGlobalDimensions
open WeierstrassCurve BSDTwistedSelmerLocalization BSDTwistParity
open BSDTwoKummer BSDLocalKummerCohomology BSDTwoSelmerLocalization BSDQuadraticTwist
open BSDGoodComparison BSDRamifiedSupport BSDClassicalFiniteSelmer Module
open scoped Classical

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

include h hsf in
theorem intersection :
    X ⊓ Y = (finiteLocalization A S).ker := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨hx, hy⟩
    funext v
    exact (Submodule.mem_bot F).mp (by
      rw [← (inside A hr hs hd h hsf v.val v.property).eq_bot]
      exact ⟨hx v (Set.mem_univ v), hy v (Set.mem_univ v)⟩)
  · intro hx
    simp only [originalPreimage, twistedPreimage, Submodule.mem_inf, Submodule.mem_comap, hx,
      Submodule.zero_mem, and_self]

noncomputable def defect : ℕ :=
  finrank F ((relaxedSelmer A S) ⧸ (X ⊔ Y : Submodule F (relaxedSelmer A S)))

include h hsf in
theorem dimension_formula :
    classicalTwoDimension A + classicalTwoDimension (twist A (d : ℚ)) + defect A hr hs hd =
      finrank F (finiteLocalization A S).range + 2 * finrank F (finiteLocalization A S).ker := by
  let := relaxed_finite A S
  have hi := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [intersection A hr hs hd h hsf, originalPreimage_dimension,
    twistedPreimage_dimension A hr hs hd S (outside A hr hs hd h)] at hi
  have hj := Submodule.finrank_quotient_add_finrank (X ⊔ Y : Submodule F (relaxedSelmer A S))
  have hk := LinearMap.finrank_range_add_finrank_ker (finiteLocalization A S)
  unfold defect
  omega

end BSDGlobalDimensions
#print axioms BSDGlobalDimensions.intersection
#print axioms BSDGlobalDimensions.dimension_formula
