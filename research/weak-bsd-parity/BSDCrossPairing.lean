import BSDGlobalDimensions

/-! A single reciprocity identity on the relaxed group controls the mixed quotient. -/
namespace BSDCrossPairing
open Module
local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem even_mixed (a : U →ₗ[F] V) (b : U →ₗ[F] Dual F V)
    (hrec : ∀ u, b u (a u) = 0)
    (hrank : finrank F U = finrank F V + finrank F (a.ker ⊓ b.ker : Submodule F U)) :
    Even (finrank F (U ⧸ (a.ker ⊔ b.ker : Submodule F U))) := by
  let C : LinearMap.BilinForm F U := b.compl₂ a
  have ha : C.IsAlt := fun x => hrec x
  have hle : a.ker ⊔ b.ker ≤ C.ker := by
    apply sup_le
    · intro x hx
      apply LinearMap.mem_ker.mpr
      ext y
      apply ha.isRefl
      change b y (a x) = 0
      rw [LinearMap.mem_ker.mp hx, map_zero]
    · intro x hx
      apply LinearMap.mem_ker.mpr
      ext y
      change b x (a y) = 0
      rw [LinearMap.mem_ker.mp hx]
      rfl
  let g := b.domRestrict C.ker
  have hg : g.range ≤ a.range.dualAnnihilator := by
    rintro _ ⟨x, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨y, rfl⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) y
  have hk : g.ker.map C.ker.subtype ≤ b.ker := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have h₁ := Submodule.finrank_mono hg
  have h₂ := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at h₂
  have h₃ := LinearMap.finrank_range_add_finrank_ker g
  have h₄ := Subspace.finrank_add_finrank_dualAnnihilator_eq a.range
  have h₅ := LinearMap.finrank_range_add_finrank_ker a
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq a.ker b.ker
  have he : (a.ker ⊔ b.ker : Submodule F U) = C.ker :=
    Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)
  rw [he]
  have hj := Submodule.finrank_quotient_add_finrank C.ker
  rw [show finrank F (U ⧸ C.ker) = finrank F U - finrank F C.ker by omega]
  exact BSDMetabolicParity.even_rank_alternating C ha

end BSDCrossPairing
#print axioms BSDCrossPairing.even_mixed
namespace BSDCrossPairing
open WeierstrassCurve BSDTwistedSelmerLocalization BSDTwistParity
open BSDTwoKummer BSDLocalKummerCohomology BSDTwoSelmerLocalization BSDQuadraticTwist
open BSDGoodComparison BSDRamifiedSupport BSDClassicalFiniteSelmer Module
open BSDGlobalDimensions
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


noncomputable abbrev LocalPoints (A : Affine ℚ) [A.IsElliptic] (d : ℕ) :=
  ∀ v : support d, originalSubmodule (localCurve A v.val)

/-- Maps extracting the two components of a relaxed class at the ramified primes.
Their evaluation is the sum of the local pairings. -/
def Reciprocity : Prop :=
  ∃ (a : relaxedSelmer A S →ₗ[F] LocalPoints A d)
    (b : relaxedSelmer A S →ₗ[F] Dual F (LocalPoints A d)),
    a.ker = Y ∧ b.ker = X ∧ (∀ u, b u (a u) = 0) ∧
    finrank F (finiteLocalization A S).range = finrank F (LocalPoints A d)

include h hsf in
theorem finite_parity (hc : Reciprocity A hr hs hd) :
    classicalTwoDimension A % 2 = classicalTwoDimension (twist A (d : ℚ)) % 2 := by
  let (v : S) : FiniteDimensional F (H1 (localCurve A v.val)) :=
    finiteDimensional_cohomology A v.val
  let := relaxed_finite A S
  obtain ⟨a, b, ha, hb, hrec, hrank⟩ := hc
  have hp : finrank F (LocalPoints A d) % 2 = 0 := by
    unfold LocalPoints
    rw [Module.finrank_pi_fintype]
    exact even_dimension A h hsf
  have hk := LinearMap.finrank_range_add_finrank_ker (finiteLocalization A S)
  have he := even_mixed a b hrec (by
    rw [ha, hb, inf_comm, intersection A hr hs hd h hsf, ← hrank]
    exact hk.symm)
  rw [ha, hb, sup_comm] at he
  change Even (defect A hr hs hd) at he
  obtain ⟨j, hj⟩ := he
  have ht := dimension_formula A hr hs hd h hsf
  omega

end BSDCrossPairing
#print axioms BSDCrossPairing.finite_parity
