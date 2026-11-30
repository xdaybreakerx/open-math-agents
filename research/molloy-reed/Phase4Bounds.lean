import SaturationTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Floor

/-! Degree-independent choices for the cumulative threshold and the
eventual probability bounds used in Phase 4. -/

namespace MolloyReed.Sparsification

open Filter Topology
open scoped BigOperators

private theorem choose_le_pow_of_le_mul (d s Q : ℕ) (hQ : 0 < Q) (h : d ≤ Q * s) :
    (d.choose s : ℝ) ≤ (3 * (Q : ℝ)) ^ s := by
  let q : ℝ := (Q : ℝ)
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast hQ
  have hTilt : (d.choose s : ℝ) * (1 / q) ^ s ≤ (1 / q + 1) ^ d := by
    by_cases hs : s ≤ d
    · rw [add_pow]
      simpa only [one_pow, mul_one, one_mul, mul_comm] using
        (Finset.single_le_sum (s := Finset.range (d + 1))
          (f := fun j => (1 / q) ^ j * (1 : ℝ) ^ (d - j) * (d.choose j : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hs)))
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hs), Nat.cast_zero, zero_mul]
      positivity
  have hBlock : (1 / q + 1) ^ Q ≤ 3 := calc
    (1 / q + 1) ^ Q ≤ (Real.exp (1 / q)) ^ Q :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div, div_self hq.ne']
    _ ≤ 3 := Real.exp_one_lt_three.le
  have hUpper : (1 / q + 1) ^ d ≤ (3 : ℝ) ^ s := calc
    (1 / q + 1) ^ d ≤ (1 / q + 1) ^ (Q * s) := pow_le_pow_right₀ (by linarith [one_div_pos.mpr hq]) h
    _ = ((1 / q + 1) ^ Q) ^ s := pow_mul _ _ _
    _ ≤ 3 ^ s := pow_le_pow_left₀ (by positivity) hBlock _
  calc
    (d.choose s : ℝ) = ((d.choose s : ℝ) * (1 / q) ^ s) * q ^ s := by
      rw [mul_assoc, ← mul_pow, one_div_mul_cancel hq.ne', one_pow, mul_one]
    _ ≤ 3 ^ s * q ^ s := mul_le_mul_of_nonneg_right (hTilt.trans hUpper) (by positivity)
    _ = _ := by rw [mul_pow]

private theorem exists_critical_cost_small (R L : ℕ) (hR : 0 < R) : ∃ r : ℕ, 0 < r ∧
    (3 * (2 * L * (r + 1) : ℕ) : ℝ) * rejectWitnessCost R r ≤ 1 / 2 := by
  let C : ℝ := 1 / (1 - waitingDecayAt R)
  have hC : 0 < C := one_div_pos.mpr (sub_pos.mpr (waitingDecayAt_lt_one hR))
  let K : ℝ := 3 * (2 * (L : ℝ))
  have hLim : Tendsto (fun n : ℕ => K * ((2 * C) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * C)).const_mul K
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  let r := max 1 N
  refine ⟨r, (show 1 ≤ r from le_max_left _ _), ?_⟩
  have hPowNat : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
  have hPow : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := by exact_mod_cast hPowNat
  have hCost : (3 * (2 * L * (r + 1) : ℕ) : ℝ) * rejectWitnessCost R r =
      K * (((r : ℝ) + 1) * (C ^ r / (r.factorial : ℝ))) := by
    simp only [rejectWitnessCost, C, K, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [hCost]
  calc
    K * (((r : ℝ) + 1) * (C ^ r / (r.factorial : ℝ))) ≤
        K * ((2 : ℝ) ^ r * (C ^ r / (r.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow (by positivity)) (by positivity)
    _ = K * ((2 * C) ^ r / (r.factorial : ℝ)) := by rw [mul_pow, mul_div_assoc]
    _ ≤ 1 / 2 := (hN _ (le_max_right _ _)).le

private theorem eventually_poly_geom_le_half (q : ℝ) (hq : 0 < q) (hq₁ : q < 1) (A : ℝ) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, A * ((n : ℝ) + 1) ^ m * q ^ n ≤ 1 / 2 := by
  let u (n : ℕ) : ℝ := (↑(n + 1 : ℕ) : ℝ)
  have hU : Tendsto u atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hPos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq₁)
  have hLim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) (-Real.log q) hPos).comp hU).const_mul (A / q)
  have hFun (n : ℕ) : (A / q) * (u n ^ (m : ℝ) * Real.exp (-(-Real.log q) * u n)) =
      A * ((n : ℝ) + 1) ^ m * q ^ n := by
    have he : Real.exp (-(-Real.log q) * u n) = q ^ (n + 1) := by
      dsimp only [u]
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hq]
    rw [he, Real.rpow_natCast, pow_succ]
    simp only [u, Nat.cast_add, Nat.cast_one]
    field_simp
  have hLimit : Tendsto (fun n : ℕ => A * ((n : ℝ) + 1) ^ m * q ^ n) atTop (𝓝 0) := by
    exact (by simpa only [mul_zero, Function.comp_apply] using hLim : Tendsto
      (fun n : ℕ => (A / q) * (u n ^ (m : ℝ) * Real.exp (-(-Real.log q) * u n))) atTop (𝓝 0)).congr hFun
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLimit.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  exact ⟨N, fun _ hn => (hN _ hn).le⟩

def freezeDependencyCount (d t : ℕ) : ℕ :=
  (d + 1) ^ ((2 * t + 4) + (2 * t + 4))

noncomputable def freezeSurvivorBound (R d t : ℕ) : ℝ :=
  (((d + 1) ^ 2).choose (d.sqrt + 1) : ℝ) * (6 * waitingDecayAt R ^ (d.sqrt + 1)) ^ t

noncomputable def freezeSaturationBound (R d critical t cap : ℕ) : ℝ :=
  (d.choose (cap + 1) : ℝ) * (6 ^ t * rejectWitnessCost R critical ^ (cap + 1))

private theorem survivor_dependency_le (R d : ℕ) (hR : 0 < R) (ht : 8 ≤ d.sqrt)
    (smallBase : 6 * ((d.sqrt : ℝ) + 1) ^ 18 * waitingDecayAt R ^ d.sqrt ≤ 1 / 2) :
    (freezeDependencyCount d d.sqrt : ℝ) * freezeSurvivorBound R d d.sqrt ≤ 1 / 16 := by
  let t := d.sqrt
  let x : ℝ := (d : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hUpper : x ≤ ((t : ℝ) + 1) ^ 2 := by
    dsimp only [x, t]
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' d))
  have hDep : (freezeDependencyCount d t : ℝ) ≤ x ^ (5 * t) := by
    rw [freezeDependencyCount, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_right₀ hx (by change 8 ≤ t at ht; omega)
  have hChoose : (((d + 1) ^ 2).choose (t + 1) : ℝ) ≤ x ^ (4 * t) := by
    have hNatural := Nat.choose_le_pow ((d + 1) ^ 2) (t + 1)
    have hChoose' : (((d + 1) ^ 2).choose (t + 1) : ℝ) ≤ (x ^ 2) ^ (t + 1) := by
      dsimp only [x]
      exact_mod_cast hNatural
    rw [← pow_mul] at hChoose'
    exact hChoose'.trans (pow_le_pow_right₀ hx (by change 8 ≤ t at ht; omega))
  have hWait : (6 * waitingDecayAt R ^ (t + 1)) ^ t ≤ (6 * waitingDecayAt R ^ t) ^ t :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg (waitingDecayAt_pos hR).le _))
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (waitingDecayAt_pos hR).le (waitingDecayAt_lt_one hR).le (Nat.le_succ _)) (by norm_num)) _
  have hBase : 6 * x ^ 9 * waitingDecayAt R ^ t ≤ 1 / 2 := by
    have hPow := pow_le_pow_left₀ (by positivity) hUpper 9
    rw [← pow_mul] at hPow
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num))
      (pow_nonneg (waitingDecayAt_pos hR).le _)).trans smallBase
  have hSmall : (1 / 2 : ℝ) ^ t ≤ 1 / 16 := by
    calc
      (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by change 8 ≤ t at ht; omega)
      _ = 1 / 16 := by norm_num
  change (freezeDependencyCount d t : ℝ) * freezeSurvivorBound R d t ≤ _
  calc
    _ ≤ x ^ (5 * t) * (x ^ (4 * t) * (6 * waitingDecayAt R ^ t) ^ t) := by
      refine mul_le_mul hDep ?_ ?_ (by positivity)
      · change (((d + 1) ^ 2).choose (t + 1) : ℝ) * (6 * waitingDecayAt R ^ (t + 1)) ^ t ≤ _
        exact mul_le_mul hChoose hWait (pow_nonneg (mul_nonneg (by norm_num)
          (pow_nonneg (waitingDecayAt_pos hR).le _)) _) (by positivity)
      · unfold freezeSurvivorBound
        exact mul_nonneg (by positivity)
          (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (waitingDecayAt_pos hR).le _)) _)
    _ = (6 * x ^ 9 * waitingDecayAt R ^ t) ^ t := by
      rw [pow_mul _ 5, pow_mul _ 4, ← mul_pow, ← mul_pow]
      ring
    _ ≤ _ := (pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg (waitingDecayAt_pos hR).le _)) hBase _).trans hSmall

private theorem saturation_dependency_le (R d critical Q : ℕ) (hR : 0 < R) (hQ : 0 < Q) (ht : 8 ≤ d.sqrt)
    (cost : (3 * (Q : ℝ)) * rejectWitnessCost R critical ≤ 1 / 2)
    (smallBase : 6 * (Q : ℝ) ^ 10 * (((d.sqrt / Q : ℕ) : ℝ) + 1) ^ 10 *
      (1 / 2 : ℝ) ^ (d.sqrt / Q) ≤ 1 / 2) :
    (freezeDependencyCount d d.sqrt : ℝ) * freezeSaturationBound R d critical d.sqrt (d / Q) ≤ 1 / 16 := by
  let t := d.sqrt
  let s := d / Q + 1
  let m := t / Q
  let x : ℝ := (d : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hUpper : x ≤ ((t : ℝ) + 1) ^ 2 := by
    dsimp only [x, t]
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' d)
  have hDep : (freezeDependencyCount d t : ℝ) ≤ x ^ (5 * t) := by
    rw [freezeDependencyCount, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_right₀ hx (by change 8 ≤ t at ht; omega)
  have hDs : d ≤ Q * s := by
    rw [Nat.mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self (d / Q))).le
  have hMs : m * t ≤ s := by
    have hM : m * Q ≤ t := Nat.div_mul_le_self _ _
    have hD : (m * t) * Q ≤ d := calc
      (m * t) * Q = t * (m * Q) := by ac_rfl
      _ ≤ t * t := Nat.mul_le_mul_left t hM
      _ ≤ d := Nat.sqrt_le d
    exact ((Nat.le_div_iff_mul_le hQ).mpr hD).trans (Nat.le_succ _)
  have hQm : t + 1 ≤ Q * (m + 1) := by
    rw [Nat.mul_comm]
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self (t / Q)))
  have hQm' : (t : ℝ) + 1 ≤ (Q : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hQm
  have hChoose := choose_le_pow_of_le_mul d s Q hQ hDs
  have hSat : freezeSaturationBound R d critical t (d / Q) ≤ 6 ^ t * (1 / 2 : ℝ) ^ s := by
    have hCost := rejectWitnessCost_nonneg R critical hR
    change (d.choose s : ℝ) * (6 ^ t * rejectWitnessCost R critical ^ s) ≤ _
    calc
      _ ≤ (3 * (Q : ℝ)) ^ s * (6 ^ t * rejectWitnessCost R critical ^ s) :=
        mul_le_mul_of_nonneg_right hChoose (mul_nonneg (by positivity) (pow_nonneg hCost _))
      _ = 6 ^ t * ((3 * (Q : ℝ)) * rejectWitnessCost R critical) ^ s := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) hCost) cost _)
        (by positivity)
  have hExp : (1 / 2 : ℝ) ^ s ≤ ((1 / 2 : ℝ) ^ m) ^ t := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hMs
  have hPow : x ^ 5 ≤ (Q : ℝ) ^ 10 * ((m : ℝ) + 1) ^ 10 := by
    calc
      x ^ 5 ≤ (((t : ℝ) + 1) ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) hUpper _
      _ = ((t : ℝ) + 1) ^ 10 := (pow_mul _ 2 5).symm
      _ ≤ ((Q : ℝ) * ((m : ℝ) + 1)) ^ 10 := pow_le_pow_left₀ (by positivity) hQm' _
      _ = _ := mul_pow _ _ _
  have hBase : 6 * x ^ 5 * (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num))
      (by positivity)).trans ?_
    simpa only [mul_assoc] using smallBase
  have hSmall : (1 / 2 : ℝ) ^ t ≤ 1 / 16 := by
    calc
      (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by change 8 ≤ t at ht; omega)
      _ = 1 / 16 := by norm_num
  change (freezeDependencyCount d t : ℝ) * freezeSaturationBound R d critical t (d / Q) ≤ _
  calc
    _ ≤ x ^ (5 * t) * (6 ^ t * ((1 / 2 : ℝ) ^ m) ^ t) := by
      refine mul_le_mul hDep (hSat.trans (mul_le_mul_of_nonneg_left hExp (by positivity))) ?_
        (by positivity)
      unfold freezeSaturationBound
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (pow_nonneg (rejectWitnessCost_nonneg R critical hR) _))
    _ = (6 * x ^ 5 * (1 / 2 : ℝ) ^ m) ^ t := by
      rw [pow_mul _ 5, ← mul_pow, ← mul_pow]
      ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hBase _).trans hSmall

/-- The size and probability bounds needed for the freezing process. -/
structure FreezeNumericalBoundsAt (R d critical t cap : ℕ) : Prop where
  degree_large : 4 * R ≤ d
  positive_time : 0 < t
  small_cap : cap ≤ d / waitingScale R
  small_witnesses : (cap + 1) * critical ≤ d / waitingScale R
  small_group : d.sqrt + 1 ≤ d / waitingScale R
  probability_bound : freezeSurvivorBound R d t + freezeSaturationBound R d critical t cap ≤
    1 / (4 * ((freezeDependencyCount d t : ℝ) + 1))

/-- The cumulative reject threshold and both tail bounds can be chosen for
every fixed positive reserve divisor. -/
theorem exists_freezeNumericalBoundsAt (R : ℕ) (hR : 0 < R) :
    ∃ critical D : ℕ, ∀ d ≥ D, ∃ cap : ℕ, FreezeNumericalBoundsAt R d critical d.sqrt cap := by
  let L := waitingScale R
  have hL : 0 < L := by dsimp [L, waitingScale]; positivity
  obtain ⟨r, hr, hCost⟩ := exists_critical_cost_small R L hR
  let Q : ℕ := 2 * L * (r + 1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨N₁, hN₁⟩ := eventually_poly_geom_le_half (waitingDecayAt R) (waitingDecayAt_pos hR) (waitingDecayAt_lt_one hR) 6 18
  obtain ⟨N₂, hN₂⟩ := eventually_poly_geom_le_half (1 / 2) (by norm_num) (by norm_num)
    (6 * (Q : ℝ) ^ 10) 10
  let T : ℕ := N₁ + (Q * (N₂ + 1) + (Q + (2 * L + 8)))
  refine ⟨r, T ^ 2, ?_⟩
  intro d hDegree
  let t := d.sqrt
  let cap := d / Q
  have hT : T ≤ t := Nat.le_sqrt'.mpr hDegree
  have hT₁ : Q * (N₂ + 1) + (Q + (2 * L + 8)) ≤ t := (Nat.le_add_left _ _).trans hT
  have hT₂ : Q + (2 * L + 8) ≤ t := (Nat.le_add_left _ _).trans hT₁
  have hT₃ : 2 * L + 8 ≤ t := (Nat.le_add_left _ _).trans hT₂
  have ht₀ : 8 ≤ t := (Nat.le_add_left _ _).trans hT₃
  have ht₁ : N₁ ≤ t := (Nat.le_add_right _ _).trans hT
  have ht₂ : N₂ ≤ t / Q := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    calc
      N₂ * Q ≤ (N₂ + 1) * Q := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = Q * (N₂ + 1) := Nat.mul_comm _ _
      _ ≤ t := (Nat.le_add_right _ _).trans hT₁
  have htLarge : 2 * L ≤ t := (Nat.le_add_right _ _).trans hT₃
  have htQ : Q ≤ t := (Nat.le_add_right _ _).trans hT₂
  have hQd : Q ≤ d := htQ.trans (Nat.sqrt_le_self d)
  have hCapPos : 1 ≤ cap := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    simpa using hQd
  have h₂ : L ≤ 2 * L := by rw [two_mul]; exact Nat.le_add_right _ _
  have hLarge : 4 * R ≤ d := by
    have hScale : 4 * R ≤ L := Nat.mul_le_mul_right _ (by decide)
    exact (hScale.trans (h₂.trans htLarge)).trans (Nat.sqrt_le_self d)
  have hQL : L ≤ Q := by
    exact h₂.trans (Nat.le_mul_of_pos_right (2 * L) (Nat.succ_pos r))
  have hCap : cap ≤ d / L := (Nat.le_div_iff_mul_le hL).mpr <|
    (Nat.mul_le_mul_left _ hQL).trans (Nat.div_mul_le_self d Q)
  have hWitness : (cap + 1) * r ≤ d / L := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    calc
      (cap + 1) * r * L ≤ (2 * cap) * r * L := by
        rw [two_mul]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hCapPos _))
      _ = cap * (2 * L * r) := by ring
      _ ≤ cap * Q := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2 * L) (Nat.le_succ r))
      _ ≤ d := Nat.div_mul_le_self d Q
  have hGroup : t + 1 ≤ d / L := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    calc
      (t + 1) * L ≤ (t + t) * L := Nat.mul_le_mul_right _
        (Nat.add_le_add_left ((by decide : 1 ≤ 8).trans ht₀) _)
      _ = t * (2 * L) := by ring
      _ ≤ t * t := Nat.mul_le_mul_left _ htLarge
      _ ≤ d := Nat.sqrt_le d
  have hs := survivor_dependency_le R d hR ht₀ (hN₁ t ht₁)
  have hc := saturation_dependency_le R d r Q hR hQ ht₀ hCost (hN₂ (t / Q) ht₂)
  refine ⟨cap, hLarge, (by decide : 0 < 8).trans_le ht₀, hCap, hWitness, hGroup, ?_⟩
  let dep : ℝ := (freezeDependencyCount d t : ℝ)
  let total := freezeSurvivorBound R d t + freezeSaturationBound R d r t cap
  have hDep : 1 ≤ dep := by
    have hNat : 1 ≤ freezeDependencyCount d t := Nat.one_le_pow _ _ (Nat.succ_pos d)
    dsimp only [dep]
    exact_mod_cast hNat
  have hTotal : 0 ≤ total := by
    unfold total freezeSaturationBound freezeSurvivorBound
    exact add_nonneg
      (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (waitingDecayAt_pos hR).le _)) _))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg (rejectWitnessCost_nonneg R r hR) _)))
  have hSum : total * dep ≤ 1 / 8 := by
    dsimp only [total, dep]
    rw [add_mul, mul_comm (freezeSurvivorBound R d t), mul_comm (freezeSaturationBound R d r t cap)]
    change (freezeDependencyCount d t : ℝ) * freezeSurvivorBound R d t +
      (freezeDependencyCount d t : ℝ) * freezeSaturationBound R d r t cap ≤ _
    linarith [add_le_add hs hc]
  change total ≤ 1 / (4 * (dep + 1))
  apply (le_div_iff₀ (by linarith : 0 < 4 * (dep + 1))).mpr
  calc
    total * (4 * (dep + 1)) ≤ total * (8 * dep) := mul_le_mul_of_nonneg_left (by linarith) hTotal
    _ = 8 * (total * dep) := by ring
    _ ≤ 1 := by linarith

end MolloyReed.Sparsification
