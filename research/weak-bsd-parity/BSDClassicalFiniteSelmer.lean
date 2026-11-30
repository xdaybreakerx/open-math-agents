import BSDLocalPointDensity
import BSDRegisteredSelmerGrowth

/-! The registered finite Selmer classes have the classical local conditions
over the rationals, at every dyadic level. -/

namespace BSDClassicalFiniteSelmer

open WeierstrassCurve BSDContinuousCohomology BSDDyadicSelmerLimit
open BSDClassicalSelmerComparison BSDLocalPointDensity BSDRegisteredSelmerGrowth

/-- Continuous geometric torsion cocycles that become coboundaries with
values in the geometric point groups over the completions. -/
def ClassicalCocycle (W : Affine ℚ) (n : ℕ) :=
  {d : Field.absoluteGaloisGroup ℚ → GeometricDyadicTorsion W n //
    classicalPrimaryCondition W (fun g => (d g).val)}

/-- The comparison retains the underlying finite torsion cocycle. -/
def cocycleEquiv (W : Affine ℚ) [W.IsElliptic] (n : ℕ) :
    DyadicSelmerCocycle W n ≃ ClassicalCocycle W n where
  toFun d := ⟨d.val, (rat_mem_primaryCocycles_iff_classical W _).mp
    ⟨continuous_subtype_val.comp d.property.1, fun g => ⟨n, (d.val g).property⟩,
      d.property.2⟩⟩
  invFun d := by
    have h := (rat_mem_primaryCocycles_iff_classical W _).mpr d.property
    exact ⟨d.val, h.1.subtype_mk (fun g => (d.val g).property), h.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Classical finite classes are taken modulo coboundaries with witnesses in
the same geometric torsion group. -/
def classicalSetoid (W : Affine ℚ) [W.IsElliptic] (n : ℕ) : Setoid (ClassicalCocycle W n) where
  r d e := ∃ x : GeometricDyadicTorsion W n, ∀ g,
    (d.val g).val - (e.val g).val = W.galoisRepresentation.ρ g x.val - x.val
  iseqv := (dyadicSelmerSetoid W n).iseqv.comap (cocycleEquiv W n).symm

abbrev ClassicalStage (W : Affine ℚ) [W.IsElliptic] (n : ℕ) :=
  Quotient (classicalSetoid W n)

/-- Registered and classical finite Selmer classes use the same global
coboundaries and the same local conditions. -/
def stageEquiv (W : Affine ℚ) [W.IsElliptic] (n : ℕ) : Stage W n ≃ ClassicalStage W n :=
  Quotient.congr (cocycleEquiv W n) (fun _ _ => Iff.rfl)

theorem selmerCard_eq_classical (W : Affine ℚ) [W.IsElliptic] (n : ℕ) :
    selmerCard W n = Nat.card (ClassicalStage W n) :=
  Nat.card_congr (stageEquiv W n)

private noncomputable abbrev stageOneModule (W : Affine ℚ) :
    Module (ZMod 2) (StageGroup W 1) :=
  AddCommGroup.zmodModule (fun x => by
    let D := (levelCoboundary W 1).range
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective D x
    rw [← map_nsmul, show (2 : ℕ) • y = 0 from Subtype.ext y.property, map_zero])

/-- The dimension over the field with two elements, using the group
operations transported from the quotient of additive cocycles. -/
noncomputable def classicalTwoDimension (W : Affine ℚ) : ℕ :=
  letI := stageOneModule W
  Module.finrank (ZMod 2) (StageGroup W 1)

theorem classicalTwoDimension_eq_log (W : Affine ℚ) [W.IsElliptic] :
    classicalTwoDimension W = Nat.log 2 (Nat.card (ClassicalStage W 1)) := by
  letI := stageOneModule W
  have : Finite (Stage W 1) := finite_registered_dyadic_selmer W 1
  have : Finite (StageGroup W 1) := Finite.of_equiv _ (stageEquivGroup W 1)
  rw [← selmerCard_eq_classical, show selmerCard W 1 = Nat.card (Stage W 1) from rfl,
    Nat.card_congr (stageEquivGroup W 1), Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod, Nat.log_pow (by decide)]
  rfl

end BSDClassicalFiniteSelmer

#print axioms BSDClassicalFiniteSelmer.selmerCard_eq_classical
#print axioms BSDClassicalFiniteSelmer.classicalTwoDimension_eq_log
