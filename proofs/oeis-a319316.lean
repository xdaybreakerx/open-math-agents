import OMAStatements.S_oeis_a319316

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a319316

private def s2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + s2 ((n + 1) / 2)

private def s3 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 3 + s3 ((n + 1) / 3)

private lemma s2_zero : s2 0 = 0 := by simp [s2]

private lemma s2_two_mul (n : ℕ) : s2 (2 * n) = s2 n := by
  cases n with
  | zero => rfl
  | succ k =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h, s2]
    have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2, zero_add]

private lemma s2_two_mul_add_one (n : ℕ) : s2 (2 * n + 1) = s2 n + 1 := by
  rw [s2]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2, add_comm]

private lemma s3_zero : s3 0 = 0 := by simp [s3]

private lemma s3_three_mul (n : ℕ) : s3 (3 * n) = s3 n := by
  cases n with
  | zero => rfl
  | succ k =>
    have h : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
    rw [h, s3]
    have h1 : (3 * k + 2 + 1) % 3 = 0 := by omega
    have h2 : (3 * k + 2 + 1) / 3 = k + 1 := by omega
    rw [h1, h2, zero_add]

private lemma s3_three_mul_add_one (n : ℕ) : s3 (3 * n + 1) = s3 n + 1 := by
  rw [s3]
  have h1 : (3 * n + 1) % 3 = 1 := by omega
  have h2 : (3 * n + 1) / 3 = n := by omega
  rw [h1, h2, add_comm]

private lemma s3_three_mul_add_two (n : ℕ) : s3 (3 * n + 2) = s3 n + 2 := by
  have h : 3 * n + 2 = (3 * n + 1) + 1 := by omega
  rw [h, s3]
  have h1 : (3 * n + 1 + 1) % 3 = 2 := by omega
  have h2 : (3 * n + 1 + 1) / 3 = n := by omega
  rw [h1, h2, add_comm]

private lemma s2_step : ∀ n, s2 n + 1 = s2 (n + 1) + (n + 1).factorization 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hq : q + q = 2 * q := by omega
      rw [hq, s2_two_mul, s2_two_mul_add_one]
      have hndvd : ¬ (2 ∣ 2 * q + 1) := by omega
      have hfac : (2 * q + 1).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      omega
    · have h1 : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
      rw [s2_two_mul_add_one, h1, s2_two_mul]
      have hfac : (2 * (q + 1)).factorization 2 = 1 + (q + 1).factorization 2 := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two]
      have hih := ih q (by omega)
      omega

private lemma s3_step : ∀ n, s3 n + 1 = s3 (n + 1) + 2 * (n + 1).factorization 3 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    set q := n / 3
    rcases hmod with h0 | h1 | h2
    · have hn : n = 3 * q := by omega
      rw [hn, s3_three_mul, s3_three_mul_add_one]
      have hndvd : ¬ (3 ∣ 3 * q + 1) := by omega
      have hfac : (3 * q + 1).factorization 3 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      omega
    · have hn : n = 3 * q + 1 := by omega
      have hsucc : 3 * q + 1 + 1 = 3 * q + 2 := by omega
      rw [hn, s3_three_mul_add_one, hsucc, s3_three_mul_add_two]
      have hndvd : ¬ (3 ∣ 3 * q + 2) := by omega
      have hfac : (3 * q + 2).factorization 3 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      omega
    · have hn : n = 3 * q + 2 := by omega
      have hsucc : 3 * q + 2 + 1 = 3 * (q + 1) := by omega
      rw [hn, s3_three_mul_add_two, hsucc, s3_three_mul]
      have hfac : (3 * (q + 1)).factorization 3 = 1 + (q + 1).factorization 3 := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_three]
      have hih := ih q (by omega)
      omega

private lemma v2_factorial : ∀ n, n.factorial.factorization 2 + s2 n = n := by
  intro n
  induction n with
  | zero => simp [s2_zero]
  | succ n ih =>
    rw [Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, Nat.succ_eq_add_one]
    have hs := s2_step n
    omega

private lemma v3_factorial : ∀ n, 2 * n.factorial.factorization 3 + s3 n = n := by
  intro n
  induction n with
  | zero => simp [s3_zero]
  | succ n ih =>
    rw [Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, Nat.succ_eq_add_one]
    have hs := s3_step n
    omega

private lemma threes_lt_fours_of_s2_lt_s3 {n : ℕ} (h : s2 n + 1 < s3 n) :
    threes n < fours n := by
  unfold fours threes
  have h2 := v2_factorial n
  have h3 := v3_factorial n
  omega

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ M, ∑ n ∈ Finset.range (2 * M), f n = ∑ n ∈ Finset.range M, (f (2 * n) + f (2 * n + 1)) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    have h : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma sum_range_three_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ M, ∑ n ∈ Finset.range (3 * M), f n =
      ∑ n ∈ Finset.range M, (f (3 * n) + f (3 * n + 1) + f (3 * n + 2)) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : 3 * (M + 1) = (3 * M + 2) + 1 := by omega
    have h2 : ∑ n ∈ Finset.range (3 * M + 2), f n =
        ∑ n ∈ Finset.range (3 * M), f n + f (3 * M) + f (3 * M + 1) := by
      rw [show 3 * M + 2 = (3 * M + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    rw [h1, Finset.sum_range_succ, h2, ih, Finset.sum_range_succ]
    ac_rfl

private lemma sum_sq_s2 :
    ∀ k : ℕ, ∑ n ∈ Finset.range (2 ^ k), (2 * (s2 n : ℤ) - (k : ℤ)) ^ 2 = (k : ℤ) * 2 ^ k := by
  intro k
  induction k with
  | zero => simp [s2_zero]
  | succ k ih =>
    rw [pow_succ', sum_range_two_mul]
    have hterm : ∀ n,
        (2 * (s2 (2 * n) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 +
        (2 * (s2 (2 * n + 1) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 =
        2 * (2 * (s2 n : ℤ) - (k : ℤ)) ^ 2 + 2 := by
      intro n
      rw [s2_two_mul, s2_two_mul_add_one]
      push_cast
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

private lemma sum_sq_s3 :
    ∀ r : ℕ, 3 * ∑ n ∈ Finset.range (3 ^ r), ((s3 n : ℤ) - (r : ℤ)) ^ 2 =
      2 * (r : ℤ) * 3 ^ r := by
  intro r
  induction r with
  | zero => simp [s3_zero]
  | succ r ih =>
    rw [pow_succ', sum_range_three_mul]
    have hterm : ∀ n,
        ((s3 (3 * n) : ℤ) - ((r + 1 : ℕ) : ℤ)) ^ 2 +
        ((s3 (3 * n + 1) : ℤ) - ((r + 1 : ℕ) : ℤ)) ^ 2 +
        ((s3 (3 * n + 2) : ℤ) - ((r + 1 : ℕ) : ℤ)) ^ 2 =
        3 * ((s3 n : ℤ) - (r : ℤ)) ^ 2 + 2 := by
      intro n
      rw [s3_three_mul, s3_three_mul_add_one, s3_three_mul_add_two]
      push_cast
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have : 3 * (3 * ∑ n ∈ Finset.range (3 ^ r), ((s3 n : ℤ) - (r : ℤ)) ^ 2 + (3 ^ r : ℕ) * 2) =
        3 * (2 * (r : ℤ) * 3 ^ r) + 3 * ((3 ^ r : ℕ) * 2) := by
      rw [ih]
      ring
    rw [this]
    push_cast
    ring

private lemma bad_card_bound {N : ℕ} (hN : 2 ^ 48 ≤ N) :
    (((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card : ℝ) / (N : ℝ) ≤
      2176 / ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
  set k := Nat.log 2 N + 1 with hk_def
  set m := Nat.log 3 N with hm_def
  set r := m + 1 with hr_def
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hNne : N ≠ 0 := Nat.ne_of_gt hNpos
  have hk_ge : 49 ≤ k := by
    have hlog : 48 ≤ Nat.log 2 N := by
      rw [Nat.le_log_iff_pow_le (by omega) hNne]
      exact hN
    omega
  have hk_pos : 0 < k := by omega
  have h2_le : 2 ^ (k - 1) ≤ N := by
    have : k - 1 = Nat.log 2 N := by omega
    rw [this]
    exact Nat.pow_log_le_self 2 hNne
  have h2_lt : N < 2 ^ k := Nat.lt_pow_succ_log_self (by omega) N
  have h2k_le : 2 ^ k ≤ 2 * N := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  have h3_le : 3 ^ m ≤ N := Nat.pow_log_le_self 3 hNne
  have h3_lt : N < 3 ^ r := Nat.lt_pow_succ_log_self (by omega) N
  have h3r_le : 3 ^ r ≤ 3 * N := by
    rw [hr_def, pow_succ']
    omega
  have hr_le_k : r ≤ k := by
    have h2m_lt : 2 ^ m < 2 ^ k := calc
      2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by omega) m
      _ ≤ N := h3_le
      _ < 2 ^ k := h2_lt
    have hm_lt : m < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2m_lt
    omega
  have h5k_le : 5 * k ≤ 8 * r + 4 := by
    have hpow : 2 ^ (5 * (k - 1)) < 2 ^ (8 * r) := calc
      2 ^ (5 * (k - 1)) = (2 ^ (k - 1)) ^ 5 := by rw [← pow_mul, mul_comm]
      _ ≤ N ^ 5 := Nat.pow_le_pow_left h2_le 5
      _ < (3 ^ r) ^ 5 := Nat.pow_lt_pow_left h3_lt (by omega)
      _ = (3 ^ 5) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ 8) ^ r := by
        apply Nat.pow_lt_pow_left (by norm_num : 3 ^ 5 < 2 ^ 8)
        omega
      _ = 2 ^ (8 * r) := by rw [← pow_mul]
    have hlt : 5 * (k - 1) < 8 * r := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
    omega
  -- Split bad set into B1 and B2
  set Bad := (Finset.range N).filter (fun n => ¬ (threes n < fours n))
  set B1 := (Finset.range N).filter (fun n => 9 * k ≤ 16 * s2 n)
  set B2 := (Finset.range N).filter (fun n => 16 * s3 n ≤ 9 * k + 16)
  have hBad_sub : Bad ⊆ B1 ∪ B2 := by
    intro n hn
    simp only [Bad, B1, B2, Finset.mem_union, Finset.mem_filter] at hn ⊢
    rcases hn with ⟨hnN, hnot⟩
    have hle : s3 n ≤ s2 n + 1 :=
      Nat.le_of_not_lt (fun hlt => hnot (threes_lt_fours_of_s2_lt_s3 hlt))
    by_cases h1 : 9 * k ≤ 16 * s2 n
    · exact Or.inl ⟨hnN, h1⟩
    · exact Or.inr ⟨hnN, by omega⟩
  have hBad_card : Bad.card ≤ B1.card + B2.card :=
    le_trans (Finset.card_le_card hBad_sub) (Finset.card_union_le B1 B2)
  -- Bound B1.card * k ≤ 128 * N
  have hB1 : B1.card * k ≤ 128 * N := by
    have hB1_sub : B1 ⊆ Finset.range (2 ^ k) := by
      intro n hn
      simp only [B1, Finset.mem_filter, Finset.mem_range] at hn ⊢
      omega
    have hmarkov1 : (B1.card : ℤ) * (k : ℤ) ^ 2 ≤
        ∑ n ∈ B1, (64 : ℤ) * (2 * (s2 n : ℤ) - (k : ℤ)) ^ 2 := by
      have hpoint : ∀ n ∈ B1, (k : ℤ) ^ 2 ≤ (64 : ℤ) * (2 * (s2 n : ℤ) - (k : ℤ)) ^ 2 := by
        intro n hn
        simp only [B1, Finset.mem_filter] at hn
        have hlin : (k : ℤ) ≤ 8 * (2 * (s2 n : ℤ) - (k : ℤ)) := by omega
        have hsq : (k : ℤ) ^ 2 ≤ (8 * (2 * (s2 n : ℤ) - (k : ℤ))) ^ 2 := by nlinarith
        linarith
      calc (B1.card : ℤ) * (k : ℤ) ^ 2
          = ∑ _n ∈ B1, (k : ℤ) ^ 2 := by simp [Finset.sum_const]
        _ ≤ ∑ n ∈ B1, (64 : ℤ) * (2 * (s2 n : ℤ) - (k : ℤ)) ^ 2 :=
            Finset.sum_le_sum hpoint
    have hsum1 : ∑ n ∈ B1, (64 : ℤ) * (2 * (s2 n : ℤ) - (k : ℤ)) ^ 2 ≤
        64 * ((k : ℤ) * 2 ^ k) := by
      rw [← Finset.mul_sum, ← sum_sq_s2 k]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg hB1_sub (fun _ _ _ => sq_nonneg _)
    have hZ : (B1.card : ℤ) * (k : ℤ) * (k : ℤ) ≤ (128 * (N : ℤ)) * (k : ℤ) := by
      have h2kZ : (2 ^ k : ℤ) ≤ 2 * (N : ℤ) := by exact_mod_cast h2k_le
      nlinarith
    have hZ2 : (B1.card : ℤ) * (k : ℤ) ≤ 128 * (N : ℤ) :=
      le_of_mul_le_mul_right hZ (by exact_mod_cast hk_pos)
    exact_mod_cast hZ2
  -- Bound B2.card * k ≤ 2048 * N
  have hB2 : B2.card * k ≤ 2048 * N := by
    have hB2_sub : B2 ⊆ Finset.range (3 ^ r) := by
      intro n hn
      simp only [B2, Finset.mem_filter, Finset.mem_range] at hn ⊢
      omega
    have hmarkov2 : (B2.card : ℤ) * (3 * (k : ℤ) ^ 2) ≤
        ∑ n ∈ B2, (3072 : ℤ) * ((s3 n : ℤ) - (r : ℤ)) ^ 2 := by
      have hpoint : ∀ n ∈ B2, 3 * (k : ℤ) ^ 2 ≤ (3072 : ℤ) * ((s3 n : ℤ) - (r : ℤ)) ^ 2 := by
        intro n hn
        simp only [B2, Finset.mem_filter] at hn
        have hlin : (k : ℤ) ≤ 32 * ((r : ℤ) - (s3 n : ℤ)) := by omega
        have hsq : (k : ℤ) ^ 2 ≤ (32 * ((r : ℤ) - (s3 n : ℤ))) ^ 2 := by nlinarith
        linarith
      calc (B2.card : ℤ) * (3 * (k : ℤ) ^ 2)
          = ∑ _n ∈ B2, (3 * (k : ℤ) ^ 2) := by simp [Finset.sum_const]
        _ ≤ ∑ n ∈ B2, (3072 : ℤ) * ((s3 n : ℤ) - (r : ℤ)) ^ 2 :=
            Finset.sum_le_sum hpoint
    have hsum2 : ∑ n ∈ B2, (3072 : ℤ) * ((s3 n : ℤ) - (r : ℤ)) ^ 2 ≤
        1024 * (2 * (r : ℤ) * 3 ^ r) := by
      have : ∑ n ∈ B2, (3072 : ℤ) * ((s3 n : ℤ) - (r : ℤ)) ^ 2 =
          1024 * (3 * ∑ n ∈ B2, ((s3 n : ℤ) - (r : ℤ)) ^ 2) := by
        rw [← Finset.mul_sum]
        ring
      rw [this, ← sum_sq_s3 r]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg hB2_sub (fun _ _ _ => sq_nonneg _)
    have hZ : (B2.card : ℤ) * (k : ℤ) * (3 * (k : ℤ)) ≤ (2048 * (N : ℤ)) * (3 * (k : ℤ)) := by
      have h3rZ : (3 ^ r : ℤ) ≤ 3 * (N : ℤ) := by exact_mod_cast h3r_le
      have hrZ : (r : ℤ) ≤ (k : ℤ) := by exact_mod_cast hr_le_k
      have h3r_nonneg : (0 : ℤ) ≤ 3 ^ r := by positivity
      have hr3r : (r : ℤ) * 3 ^ r ≤ (k : ℤ) * (3 * (N : ℤ)) := by nlinarith
      nlinarith
    have hZ2 : (B2.card : ℤ) * (k : ℤ) ≤ 2048 * (N : ℤ) :=
      le_of_mul_le_mul_right hZ (by positivity)
    exact_mod_cast hZ2
  have hBad_mul : Bad.card * k ≤ 2176 * N := by
    calc Bad.card * k ≤ (B1.card + B2.card) * k := Nat.mul_le_mul_right k hBad_card
      _ = B1.card * k + B2.card * k := add_mul _ _ _
      _ ≤ 128 * N + 2048 * N := add_le_add hB1 hB2
      _ = 2176 * N := by ring
  have hBad_mulR : (Bad.card : ℝ) * (k : ℝ) ≤ 2176 * (N : ℝ) := by exact_mod_cast hBad_mul
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  rw [div_le_div_iff₀ hNR hkR]
  exact hBad_mulR

private lemma tendsto_bad_proportion :
    Filter.Tendsto (proportion (fun n => ¬ (threes n < fours n))) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2176 / ε)
  refine ⟨max (2 ^ 48) (2 ^ M), fun N hN => ?_⟩
  have hN48 : 2 ^ 48 ≤ N := le_trans (le_max_left _ _) hN
  have hNM : 2 ^ M ≤ N := le_trans (le_max_right _ _) hN
  have hNne : N ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hN48)
  have hbound := bad_card_bound hN48
  have hlog : M ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by omega) hNne).mpr hNM
  have hk_gt : (2176 / ε) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    have : (M : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ Nat.log 2 N + 1)
    linarith
  have hk_pos : (0 : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
  have hsmall : 2176 / ((Nat.log 2 N + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ hk_pos]
    have := (div_lt_iff₀ hε).mp hk_gt
    linarith
  have hnonneg : 0 ≤ proportion (fun n => ¬ (threes n < fours n)) N := by
    unfold proportion
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hbound hsmall

private lemma proportion_le_of_imp {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ n, P n → Q n) (N : ℕ) : proportion P N ≤ proportion Q N := by
  unfold proportion
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hsub : (Finset.range N).filter P ⊆ (Finset.range N).filter Q := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, h n hn.2⟩
  exact_mod_cast Finset.card_le_card hsub

end OMA.S_oeis_a319316

theorem OMA.solution : type_of% @OMA.S_oeis_a319316.main := by
  open OMA.S_oeis_a319316 in
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Filter.Tendsto
        (fun N => 1 - proportion (fun n => ¬ (threes n < fours n)) N)
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_bad_proportion
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    unfold proportion
    have hcard :
        ((Finset.range N).filter (fun n => threes n < fours n)).card +
        ((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card = N := by
      rw [← Finset.card_union_of_disjoint]
      · convert Finset.card_range N
        ext n
        simp
        omega
      · rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact h2.2 h1.2
    have hcardR :
        (((Finset.range N).filter (fun n => threes n < fours n)).card : ℝ) +
        (((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hcard
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
    linarith
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_bad_proportion
      (fun N => by unfold proportion; positivity)
      (fun N => proportion_le_of_imp (fun n hn => by omega) N)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_bad_proportion
      (fun N => by unfold proportion; positivity)
      (fun N => proportion_le_of_imp (fun n hn => by omega) N)
