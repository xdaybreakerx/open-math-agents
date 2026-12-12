import BSDNearExistence
import BSDNearCompact

/-! Doubling indices over nonarchimedean local fields in characteristic zero. -/
namespace BSDLocalCount
open BSDSplitCubic BSDNearArithmetic BSDNearSubgroup BSDNearCompact BSDNearExistence
open BSDLocalDoublingIndex WeierstrassCurve Affine
open scoped Classical
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K]
variable {a b c : K} [(model a b c).IsElliptic]
local notation "W" => (model a b c)
local notation "I" => AddSubgroup.index (AddMonoidHom.range (dbl (WeierstrassCurve.Affine.Point W)))

theorem lower_bound (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hn : I ≠ 0) :
    4 ≤ I ∧ (‖(2 : K)‖ < 1 → 8 ≤ I) := by
  obtain ⟨R,hR⟩ := exists_bound a b c
  have ht := (four hab hac hbc).ge
  refine ⟨(lower (group hR) (finite_index hR) hn (torsion hR) ht).1,?_⟩
  intro h
  have hp : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr two_ne_zero
  obtain ⟨x,y,he,hx⟩ := unbounded a b c (R / ‖(2 : K)‖^2)
  let r := ‖x‖ * ‖(2 : K)‖^2
  have hr : R < r := (div_lt_iff₀ (pow_pos hp 2)).mp hx
  have hi : 0 < ‖x‖ := (div_pos (zero_lt_one.trans_le hR.one) (pow_pos hp 2)).trans hx
  have hs : r < ‖x‖ := mul_lt_of_lt_one_right hi (pow_lt_one₀ hp.le h (by decide))
  have hb : Bound a b c r :=
    ⟨hR.one.trans hr.le,hR.first.trans hr.le,hR.second.trans hr.le,hR.third.trans hr.le⟩
  exact (lower (group hb) (finite_index hb) hn (torsion hb) ht).2
    (BSDNearSubgroup.not_surjective hb he hs le_rfl)

end BSDLocalCount
#print axioms BSDLocalCount.lower_bound
