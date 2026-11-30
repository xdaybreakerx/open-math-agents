import AdaptiveTrials

/-! Explicit constants for the one-round survival estimate. -/

namespace MolloyReed.Sparsification

open MeasureTheory SimpleGraph

/-- The per-vertex decay factor when the color reserve has size `d / divisor`. -/
noncomputable def waitingDecayAt (divisor : ℕ) : ℝ := 1 - 1 / (8192 * (divisor : ℝ))

theorem waitingDecayAt_pos {divisor : ℕ} (h : 0 < divisor) : 0 < waitingDecayAt divisor := by
  have hD : (1 : ℝ) ≤ (divisor : ℝ) := by exact_mod_cast h
  apply sub_pos.mpr
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

theorem waitingDecayAt_lt_one {divisor : ℕ} (h : 0 < divisor) : waitingDecayAt divisor < 1 := by
  have hD : (0 : ℝ) < (divisor : ℝ) := by exact_mod_cast h
  exact sub_lt_self _ (by positivity)

noncomputable abbrev waitingDecay : ℝ := waitingDecayAt 1024

theorem waitingDecay_pos : 0 < waitingDecay := waitingDecayAt_pos (by decide)
theorem waitingDecay_lt_one : waitingDecay < 1 := waitingDecayAt_lt_one (by decide)

/-- The denominator for the bounds on exposed groups, waiting groups and frozen neighbors. -/
def waitingScale (divisor : ℕ) : ℕ := 1048576 * divisor

private theorem sub_pow_le_reciprocal (a : ℝ) (n : ℕ) (ha : 0 ≤ a) (ha₁ : a < 1) :
    (1 - a) ^ n ≤ 1 / (1 + (n : ℝ) * a) := by
  have hPos : 0 < 1 - a := sub_pos.mpr ha₁
  have hDen : 0 < 1 + (n : ℝ) * a := by positivity
  have hBase : 1 + a ≤ 1 / (1 - a) := (le_div_iff₀ hPos).mpr (by nlinarith [sq_nonneg a])
  have hInv : 1 + (n : ℝ) * a ≤ (1 / (1 - a)) ^ n :=
    (one_add_mul_le_pow (by linarith : -2 ≤ a) n).trans
      (pow_le_pow_left₀ (by positivity) hBase n)
  rw [one_div_pow] at hInv
  apply (le_div_iff₀ hDen).mpr
  simpa only [mul_comm] using (le_div_iff₀ (pow_pos hPos n)).mp hInv

private theorem waiting_terms_le (R : ℕ) (hR : 0 < R) (n : ℕ) :
    (1 - (1 / (4 * (R : ℝ))) / 2) ^ n / (1 / 2 : ℝ) ^ (3 * (n / (64 * R))) +
        (1 + (1 / (16384 * (R : ℝ)))) ^ n / (2 : ℝ) ^ (n / (64 * R)) +
        2 * (49 / 50 : ℝ) ^ (n / (64 * R)) ≤ 6 * waitingDecayAt R ^ n := by
  let block := 64 * R
  let q := n / block
  have hBlock : 0 < block := by dsimp [block]; positivity
  have hlo : block * q ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hhi : n ≤ block * (q + 1) := by
    rw [Nat.mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hBlock).mp (Nat.lt_succ_self q)).le
  have hR₁ : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRn := hRpos.ne'
  let a : ℝ := 1 / (8 * (R : ℝ))
  let b : ℝ := 1 / (16384 * (R : ℝ))
  let c : ℝ := 1 / (8192 * (R : ℝ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha₁ : a < 1 := by dsimp [a]; exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hb₁ : b < 1 := by dsimp [b]; exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hc₁ : c < 1 := sub_pos.mp (waitingDecayAt_pos hR)
  have haBlock : (block : ℝ) * a = 8 := by
    simp only [block, a, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  have hbBlock : (block : ℝ) * b = 1 / 256 := by
    simp only [block, b, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  have hcBlock : (block : ℝ) * c = 1 / 128 := by
    simp only [block, c, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  have freshBlock : (1 - a) ^ block ≤ 1 / 9 := by
    have h := sub_pow_le_reciprocal a block ha ha₁
    rw [haBlock] at h
    convert h using 1
    norm_num
  have repeatBlock : (1 + b) ^ block ≤ 3 / 2 := by
    have hBern : (255 / 256 : ℝ) ≤ (1 - b) ^ block := calc
      _ = 1 + (block : ℝ) * (-b) := by rw [mul_neg, hbBlock]; norm_num
      _ ≤ (1 + -b) ^ block := one_add_mul_le_pow (by linarith) _
      _ = _ := by rw [sub_eq_add_neg]
    have hInv : 1 + b ≤ 1 / (1 - b) :=
      (le_div_iff₀ (sub_pos.mpr hb₁)).mpr (by nlinarith [sq_nonneg b])
    calc
      _ ≤ (1 / (1 - b)) ^ block := pow_le_pow_left₀ (by linarith) hInv _
      _ = 1 / (1 - b) ^ block := by rw [one_div_pow]
      _ ≤ 1 / (255 / 256 : ℝ) := one_div_le_one_div_of_le (by norm_num) hBern
      _ ≤ 3 / 2 := by norm_num
  have decayBlock : (49 / 50 : ℝ) ≤ waitingDecayAt R ^ block := calc
    _ ≤ (127 / 128 : ℝ) := by norm_num
    _ = 1 + (block : ℝ) * (-c) := by rw [mul_neg, hcBlock]; norm_num
    _ ≤ (1 + -c) ^ block := one_add_mul_le_pow (by linarith) _
    _ = _ := by rw [waitingDecayAt, sub_eq_add_neg]
  have hFresh : (1 - a) ^ n / (1 / 2 : ℝ) ^ (3 * q) ≤ (8 / 9 : ℝ) ^ q := by
    apply (div_le_iff₀ (by positivity : 0 < (1 / 2 : ℝ) ^ (3 * q))).mpr
    calc
      (1 - a) ^ n ≤ (1 - a) ^ (block * q) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hlo
      _ = ((1 - a) ^ block) ^ q := pow_mul _ _ _
      _ ≤ (1 / 9 : ℝ) ^ q := pow_le_pow_left₀ (by positivity) freshBlock _
      _ = (8 / 9 : ℝ) ^ q * (1 / 2 : ℝ) ^ (3 * q) := by
        rw [pow_mul _ 3, ← mul_pow]
        norm_num
  have hRepeated : (1 + b) ^ n / (2 : ℝ) ^ q ≤ (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ q := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ q)).mpr
    calc
      (1 + b) ^ n ≤ (1 + b) ^ (block * (q + 1)) := pow_le_pow_right₀ (by linarith) hhi
      _ = ((1 + b) ^ block) ^ (q + 1) := pow_mul _ _ _
      _ ≤ (3 / 2 : ℝ) ^ (q + 1) := pow_le_pow_left₀ (by positivity) repeatBlock _
      _ = (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ q * (2 : ℝ) ^ q := by
        rw [mul_assoc, ← mul_pow, pow_succ']
        norm_num
  have hFresh' : (1 - a) ^ n / (1 / 2 : ℝ) ^ (3 * q) ≤ (49 / 50 : ℝ) ^ q :=
    hFresh.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have hRepeated' : (1 + b) ^ n / (2 : ℝ) ^ q ≤ (3 / 2 : ℝ) * (49 / 50 : ℝ) ^ q :=
    hRepeated.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num))
  have hScaled : (49 / 50 : ℝ) ^ q * (49 / 50) ≤ waitingDecayAt R ^ n := calc
    _ = (49 / 50 : ℝ) ^ (q + 1) := (pow_succ _ _).symm
    _ ≤ (waitingDecayAt R ^ block) ^ (q + 1) := pow_le_pow_left₀ (by norm_num) decayBlock _
    _ = waitingDecayAt R ^ (block * (q + 1)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_of_le_one (waitingDecayAt_pos hR).le (waitingDecayAt_lt_one hR).le hhi
  rw [show 1 - (1 / (4 * (R : ℝ))) / 2 = 1 - a by dsimp [a]; ring_nf]
  change (1 - a) ^ n / (1 / 2 : ℝ) ^ (3 * q) + (1 + b) ^ n / (2 : ℝ) ^ q +
    2 * (49 / 50 : ℝ) ^ q ≤ _
  nlinarith only [hFresh', hRepeated', hScaled, pow_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 50) q]

/-- A degree-independent geometric bound for one round for any fixed positive
reserve divisor. -/
theorem measureReal_waiting_group_uncolored_le_geometric_at
    {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (label : V → V → Fin (d + 1))
    (seed c : V → Option (Fin (d + 1))) (fixed group : Finset V) (known : V → Fin (d + 1))
    (critical batch R : ℕ) (hR : 0 < R) (large : 4 * R ≤ d) (enoughBatch : 10 ≤ batch)
    (apart : Disjoint fixed group) (fewFixed : fixed.card ≤ d / waitingScale R)
    (smallGroup : group.card ≤ d / waitingScale R) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (uncolored : ∀ v ∈ group, c v = none)
    (available : ∀ v ∈ group, d / R ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (saturated : ∀ v ∈ group, ((G.neighborFinset v).filter
      fun u => critical ≤ (newRejects G label seed c u).card).card ≤ d / waitingScale R) :
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known ∩
      {x | ∀ v ∈ group, round G label seed c x critical batch v = none}) ≤
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known) *
      (6 * waitingDecayAt R ^ group.card) := by
  have hR₁ : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hSmallDiv : d / waitingScale R = (d / R) / 1048576 := by
    rw [Nat.div_div_eq_div_mul, waitingScale, Nat.mul_comm R]
  have hHalfDiv : d / (2 * R) = (d / R) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm R]
  have hSlack : d / (2 * R) + 2 * fixed.card + d / waitingScale R + 2 * group.card ≤ d / R := by
    rw [hHalfDiv, hSmallDiv]
    rw [hSmallDiv] at fewFixed smallGroup
    omega
  let lower := d / (2 * R)
  have hTwoR : 0 < 2 * R := by positivity
  have hLower : 1 ≤ lower := (Nat.le_div_iff_mul_le hTwoR).mpr (by
    simp only [Nat.one_mul]
    calc
      2 * R ≤ 4 * R := Nat.mul_le_mul_right _ (by decide)
      _ ≤ d := large)
  have hFreshNat : d + 1 ≤ 4 * R * lower := calc
    _ ≤ (lower + 1) * (2 * R) := Nat.succ_le_of_lt <|
      (Nat.div_lt_iff_lt_mul hTwoR).mp (Nat.lt_succ_self lower)
    _ ≤ (2 * lower) * (2 * R) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hFreshCast : (d : ℝ) + 1 ≤ 4 * (R : ℝ) * (lower : ℝ) := by exact_mod_cast hFreshNat
  have hFresh : (1 / (4 * (R : ℝ))) * (d + 1 : ℝ) ≤ (lower : ℝ) := by
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hFreshCast)
  have hScale : 0 < waitingScale R := by dsimp [waitingScale]; positivity
  have hRepeatNat : 32768 * R * group.card ≤ d + 1 := calc
    _ ≤ waitingScale R * group.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ d := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hScale).mp smallGroup
    _ ≤ _ := Nat.le_succ _
  have hRepeatCast : 32768 * (R : ℝ) * (group.card : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast hRepeatNat
  have hRepeat : 2 * (group.card : ℝ) ≤ (1 / (16384 * (R : ℝ))) * (d + 1 : ℝ) := by
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 32768 * (R : ℝ) * (group.card : ℝ) := by ring
      _ ≤ _ := hRepeatCast
  let q := group.card / (64 * R)
  refine (measureReal_waiting_group_uncolored_le G d label seed c fixed group known critical 1 batch
    q (3 * q) q apart (1 / (4 * (R : ℝ))) (1 / (16384 * (R : ℝ)))
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by positivity)
    (by decide) (by omega) lower (d / R) (d / waitingScale R)
    maxDegree uniqueLabel uncolored available saturated hSlack hFresh hRepeat (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_left (waiting_terms_le R hR group.card) measureReal_nonneg

theorem measureReal_waiting_group_uncolored_le_geometric {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (label : V → V → Fin (d + 1))
    (seed c : V → Option (Fin (d + 1))) (fixed group : Finset V) (known : V → Fin (d + 1))
    (critical batch : ℕ) (large : 4096 ≤ d) (enoughBatch : 10 ≤ batch)
    (apart : Disjoint fixed group) (fewFixed : fixed.card ≤ d / 1073741824)
    (smallGroup : group.card ≤ d / 1073741824) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (uncolored : ∀ v ∈ group, c v = none)
    (available : ∀ v ∈ group, d / 1024 ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (saturated : ∀ v ∈ group, ((G.neighborFinset v).filter
      fun u => critical ≤ (newRejects G label seed c u).card).card ≤ d / 1073741824) :
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known ∩
      {x | ∀ v ∈ group, round G label seed c x critical batch v = none}) ≤
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known) *
      (6 * waitingDecay ^ group.card) :=
  measureReal_waiting_group_uncolored_le_geometric_at G d label seed c fixed group known
    critical batch 1024 (by decide) large enoughBatch apart fewFixed smallGroup maxDegree
    uniqueLabel uncolored available saturated

end MolloyReed.Sparsification
