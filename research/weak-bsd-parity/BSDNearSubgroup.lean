import BSDNearArithmetic

/-! A subgroup near the identity on a split cubic. -/
namespace BSDNearSubgroup
open BSDSplitCubic BSDNearArithmetic BSDLocalDoublingIndex WeierstrassCurve Affine
open scoped Classical
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {a b c : K} [(model a b c).IsElliptic] {R : ℝ}
local notation "W" => (model a b c)

def Near (R : ℝ) : (W).Point → Prop
  | .zero => True
  | .some x _ _ => R < ‖x‖

omit [(model a b c).IsElliptic] in
theorem stable (h : Bound a b c R) {P Q : (W).Point} (hp : ¬ Near R P) (hq : Near R Q) :
    ¬ Near R (P+Q) := by
  cases P with
  | zero => exact (hp trivial).elim
  | some x y hxy =>
    cases Q with
    | zero => rw [show Point.zero = (0 : (W).Point) from rfl,add_zero]; exact hp
    | some z w hzw =>
      have hx : ‖x‖ ≤ R := le_of_not_gt hp
      have hz : R < ‖z‖ := hq
      have hne : x ≠ z := fun he => (hx.trans_lt hz).ne (congrArg norm he)
      rw [Point.add_some (fun he => hne he.1)]
      exact not_lt.mpr (add_bound h hx hz hxy.1 hzw.1)

omit [IsUltrametricDist K] [(model a b c).IsElliptic] in
theorem neg {P : (W).Point} (hp : Near R P) : Near R (-P) := by
  cases P <;> exact hp

noncomputable def group (h : Bound a b c R) : AddSubgroup (W).Point where
  carrier := {P | Near R P}
  zero_mem' := trivial
  neg_mem' := fun hp => neg hp
  add_mem' := by
    intro P Q hp hq
    by_contra hn
    exact (stable h hn (neg hq)) (by rw [add_neg_cancel_right]; exact hp)

theorem torsion [CharZero K] (h : Bound a b c R) :
    ∀ P ∈ group h, (2 : ℕ) • P = 0 → P = 0 := by
  intro P hp ht
  rcases two_torsion_cases a b c P ht with hP|rfl|rfl|rfl
  · exact hP
  · exact (h.first.not_gt hp).elim
  · exact (h.second.not_gt hp).elim
  · exact (h.third.not_gt hp).elim

theorem not_surjective [CharZero K] (h : Bound a b c R) {x y : K}
    (he : (W).Equation x y) (hx : R < ‖x‖) (hl : ‖x‖ * ‖(2 : K)‖^2 ≤ R) :
    ¬ group h ≤ (group h).map (dbl (W).Point) := by
  intro hs
  let P : (W).Point := .some x y (equation_iff_nonsingular.mp he)
  have hp : P ≠ 0 := Point.some_ne_zero _
  obtain ⟨Q,hq,hh⟩ := hs (show P ∈ group h from hx)
  change (2 : ℕ) • Q = P at hh
  cases Q with
  | zero => exact hp (hh.symm.trans (smul_zero _))
  | some z w hzw =>
    rw [two_nsmul] at hh
    have hw : w ≠ (W).negY z w := fun he => hp (hh.symm.trans (Point.add_self_of_Y_eq he))
    rw [Point.add_self_of_Y_ne hw] at hh
    have hz : R < ‖z‖ := hq
    have ht := BSDNearArithmetic.double h hz hzw.1
    rw [(Point.some.inj hh).1,sub_eq_left (h.first.trans_lt hx)] at ht
    exact hz.not_ge (ht ▸ hl)

end BSDNearSubgroup
#print axioms BSDNearSubgroup.group
#print axioms BSDNearSubgroup.not_surjective
