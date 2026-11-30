import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1

open Finset

namespace OMATplA6de


theorem mod_of_dvd_succ {P n : ℕ} (hP : 0 < P) (hd : P ∣ n + 1) : n % P = P - 1 := by
  have h0 := Nat.mod_eq_zero_of_dvd hd
  have hdm := Nat.mod_add_div n P
  have hr := Nat.mod_lt n hP
  by_contra hne
  have hlt : n % P + 1 < P := by omega
  have heq : n + 1 = P * (n / P) + (n % P + 1) := by omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at h0
  omega

theorem f2 : ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  intro p a n hp hn hd
  calc a = (Icc 1 a).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
      have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hja).trans hd
      have hpj : 2 ≤ p ^ j :=
        le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hj1)
      have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdj
      have hmod := mod_of_dvd_succ (by omega) hdj
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, Nat.le_log_of_pow_le hp.one_lt (by omega)⟩, by omega⟩

theorem sumVal (p L : ℕ) [Fact p.Prime] :
    ∑ i ∈ range L, padicValNat p (i + 1) = padicValNat p L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero L) (Nat.factorial_ne_zero L), add_comm]

theorem padicValNat_sub_le_of_dvd_succ {p n i L : ℕ} (hp : p.Prime) (hi : i < n)
    (hdvd : p ^ L ∣ n + 1) (hlt : padicValNat p (i + 1) < L) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (i + 1)
  by_contra hgt
  have hv1 : v + 1 ≤ padicValNat p (n - i) := by omega
  have hdvd_sub : p ^ (v + 1) ∣ n - i := by
    rw [padicValNat_dvd_iff_le (by omega : n - i ≠ 0)]
    exact hv1
  have hdvd_n1 : p ^ (v + 1) ∣ n + 1 :=
    (Nat.pow_dvd_pow p (by omega : v + 1 ≤ L)).trans hdvd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_i1 : p ^ (v + 1) ∣ i + 1 :=
    (Nat.dvd_add_right hdvd_sub).mp (hsum.symm ▸ hdvd_n1)
  have hle : v + 1 ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mp hdvd_i1
  omega

theorem f5 : ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  intro p k n hp hkn hd
  have : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hlt : padicValNat p (i + 1) < k + 1 := by
      have h1 : p ^ padicValNat p (i + 1) ≤ i + 1 :=
        Nat.le_of_dvd (Nat.succ_pos i) pow_padicValNat_dvd
      have h2 : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
      by_contra hc
      push_neg at hc
      have := Nat.pow_le_pow_right hp.pos hc
      omega
    exact padicValNat_sub_le_of_dvd_succ hp (by omega) hd hlt
  calc ∑ i ∈ range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := sum_le_sum hterm
    _ = padicValNat p (k + 1).factorial := sumVal p (k + 1)
    _ ≤ k + 1 := by
      have h := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have : padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
        Nat.le_mul_of_pos_left _ hp1
      omega

section SqSieve
open scoped Classical
theorem sq_step (T m : ℕ) (hm : 1 ≤ m) : T / (m+1)^2 + T / (m+1) ≤ T / m := by
  rw [Nat.le_div_iff_mul_le hm]
  have hb : T / (m+1) * (m+1) ≤ T := Nat.div_mul_le_self T (m+1)
  have ha : T / (m+1)^2 * (m+1) ≤ T / (m+1) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ (m+1)
  generalize T / (m+1)^2 = a at *
  generalize T / (m+1) = b at *
  have e1 : a * (m+1) = a*m + a := by ring
  have e2 : b * (m+1) = b*m + b := by ring
  have e3 : (a + b) * m = a*m + b*m := by ring
  omega

theorem sq_tele (T B : ℕ) (hB : 1 ≤ B) :
    ∀ M, B ≤ M → (∑ m ∈ Ioc B M, T / m^2) + T / M ≤ T / B := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hBM ih =>
    rw [Finset.sum_Ioc_succ_top hBM]
    have := sq_step T M (le_trans hB hBM)
    omega

theorem sq_key (A p i u d : ℕ) (hp : p.Prime) (hcop : Nat.Coprime (p^2) A) (hA : i + 1 ≤ A)
    (hu : p^2 ∣ A*(u+1)-1-i) (hv : p^2 ∣ A*(u+d+1)-1-i) (h : u/p^2 = (u+d)/p^2) : d = 0 := by
  have hq : 0 < p^2 := pow_pos hp.pos 2
  have e1 : A*(u+d+1) = A*(u+1) + A*d := by ring
  have h1 : A ≤ A*(u+1) := Nat.le_mul_of_pos_right A (by omega)
  have e : A*(u+d+1)-1-i - (A*(u+1)-1-i) = A*d := by omega
  have hd : p^2 ∣ A*d := e ▸ Nat.dvd_sub hv hu
  have hd2 : p^2 ∣ d := hcop.dvd_of_dvd_mul_left hd
  obtain ⟨e', rfl⟩ := hd2
  rw [Nat.add_mul_div_left _ _ hq] at h
  have : e' = 0 := by omega
  simp [this]

theorem sq_card_res (T A p i : ℕ) (hp : p.Prime) (hcop : Nat.Coprime (p^2) A) (hA : i + 1 ≤ A) :
    ((range T).filter (fun u => p^2 ∣ A*(u+1)-1-i)).card ≤ T / p^2 + 1 := by
  have hq : 0 < p^2 := pow_pos hp.pos 2
  calc ((range T).filter (fun u => p^2 ∣ A*(u+1)-1-i)).card
      ≤ (range (T / p^2 + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun u => u / p^2)
        · intro u hu
          simp only [coe_filter, Set.mem_setOf_eq, mem_range, coe_range, Set.mem_Iio] at hu ⊢
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hu.1.le)
        · intro u hu v hv huv
          simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hu hv
          simp only at huv
          rcases le_total u v with huv' | huv'
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv'
            have := sq_key A p i u d hp hcop hA hu.2 (by simpa [Nat.add_assoc] using hv.2) huv
            simp [this]
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv'
            have := sq_key A p i v d hp hcop hA hv.2 (by simpa [Nat.add_assoc] using hu.2) huv.symm
            simp [this]
    _ = T / p^2 + 1 := card_range _

theorem sq_bound (k C B A T : ℕ) (hBA : B ≤ A) (hBk : 2*C*(k+1)+k+2 ≤ B)
    (hcop : ∀ p, p.Prime → B < p → Nat.Coprime p A) (hT : 4*C^2*(k+1)^2*A ≤ T) :
    C * ((range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ A*(u+1)-1-i)).card ≤ T := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (A*T) := ⟨_, rfl⟩
  have hsub : (range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ A*(u+1)-1-i) ⊆
      (range (k+1)).biUnion (fun i => ((Ioc B s).filter Nat.Prime).biUnion
        (fun p => (range T).filter (fun u => p^2 ∣ A*(u+1)-1-i))) := by
    intro u hu
    simp only [mem_filter, mem_range] at hu
    obtain ⟨huT, i, hik, p, hp, hBp, hdvd⟩ := hu
    simp only [mem_biUnion, mem_filter, mem_range, mem_Ioc]
    refine ⟨i, by omega, p, ⟨⟨hBp, ?_⟩, hp⟩, huT, hdvd⟩
    have h1 : A ≤ A*(u+1) := Nat.le_mul_of_pos_right A (by omega)
    have hm : 1 ≤ A*(u+1)-1-i := by omega
    have hle : p^2 ≤ A*(u+1)-1-i := Nat.le_of_dvd (by omega) hdvd
    have hle2 : A*(u+1) ≤ A*T := Nat.mul_le_mul_left _ huT
    have hsq : p^2 = p*p := sq p
    rw [hs, Nat.le_sqrt]
    omega
  have hsum : ∑ p ∈ Ioc B s, (T / p^2) + (s - B) ≤ T / B + s := by
    by_cases hBs : B ≤ s
    · have h1 := sq_tele T B (by omega) s hBs
      have h2 : s - B ≤ s := Nat.sub_le s B
      generalize (∑ p ∈ Ioc B s, (T / p^2)) = X at *
      generalize s - B = Y at *
      generalize T / s = Z at *
      generalize T / B = W at *
      omega
    · rw [Finset.Ioc_eq_empty_of_le (by omega)]
      simp only [sum_empty]
      have h3 : s - B = 0 := by omega
      rw [h3]
      exact Nat.zero_le _
  have hcard : ((range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ A*(u+1)-1-i)).card
      ≤ (k+1) * (T / B + s) := by
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ i ∈ range (k+1), ∑ p ∈ (Ioc B s).filter Nat.Prime,
            ((range T).filter (fun u => p^2 ∣ A*(u+1)-1-i)).card :=
          card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)
      _ ≤ ∑ i ∈ range (k+1), ∑ p ∈ Ioc B s, (T / p^2 + 1) := by
          apply sum_le_sum
          intro i hi
          rw [mem_range] at hi
          refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
          intro p hp
          rw [mem_filter, mem_Ioc] at hp
          exact sq_card_res T A p i hp.2 (Nat.Coprime.pow_left 2 (hcop p hp.2 hp.1.1)) (by omega)
      _ = (k+1) * (∑ p ∈ Ioc B s, (T / p^2) + (s - B)) := by
          rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_const, Nat.card_Ioc,
            smul_eq_mul, mul_one]
      _ ≤ (k+1) * (T / B + s) := Nat.mul_le_mul_left _ hsum
  have h1 : 2*C*(k+1)*(T/B) ≤ T := by
    calc 2*C*(k+1)*(T/B) ≤ B*(T/B) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ T := by rw [mul_comm]; exact Nat.div_mul_le_self T B
  have h2 : 2*C*(k+1)*s ≤ T := by
    have hs2 : s*s ≤ A*T := hs ▸ Nat.sqrt_le (A*T)
    have hsq : (2*C*(k+1)*s)*(2*C*(k+1)*s) ≤ T*T := by
      calc (2*C*(k+1)*s)*(2*C*(k+1)*s) = 4*C^2*(k+1)^2*(s*s) := by ring
        _ ≤ 4*C^2*(k+1)^2*(A*T) := Nat.mul_le_mul_left _ hs2
        _ = (4*C^2*(k+1)^2*A)*T := by ring
        _ ≤ T*T := Nat.mul_le_mul_right _ hT
    exact Nat.mul_self_le_mul_self_iff.mp hsq
  calc C * _ ≤ C * ((k+1) * (T / B + s)) := Nat.mul_le_mul_left _ hcard
    _ ≤ T := by nlinarith [h1, h2]


theorem f6 : ∀ k : ℕ, 1 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T := by
  intro k _ C _
  refine ⟨2*C*(k+1) + k + 2, fun B hB => ?_⟩
  have hB1 : 2*C*(k+1) + k + 2 ≤ B := le_of_max_le_left hB
  refine ⟨4*C^2*(k+1)^2*(B.factorial ^ (k+1)), fun T hT => ?_⟩
  have hBA : B ≤ B.factorial ^ (k+1) :=
    (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega) _)
  have hcop : ∀ p, p.Prime → B < p → Nat.Coprime p (B.factorial ^ (k+1)) := by
    intro p hp hBp
    apply Nat.Coprime.pow_right
    rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
    omega
  exact sq_bound k C B (B.factorial ^ (k+1)) T hBA hB1 hcop hT

end SqSieve

theorem f11 : ∀ p n : ℕ, p.Prime → (∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)) →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  intro p n _ ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p = p * p ^ r := by ring
    _ ≤ 2 * (n / p ^ r % p) * p ^ r := Nat.mul_le_mul_right _ hr
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)


end OMATplA6de

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1.H2 := OMATplA6de.f6
