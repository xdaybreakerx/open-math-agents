import OMAStatements.S_mo_504014
import Mathlib

open Filter Finset OMA.S_mo_504014
open scoped BigOperators Topology

private def a (n : ℕ) : ℕ := if n = 0 then 2 else 6

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504014.main) := by
  intro H
  have hG : tailGcd a 0 = 2 := by
    apply IsGreatest.csSup_eq
    refine ⟨?_, fun d hd => Nat.le_of_dvd (by decide : 0 < a 0) (hd 0 (by decide))⟩
    intro n _
    cases n <;> norm_num [a]
  have ev : ∀ᶠ n : ℕ in atTop, n ≠ 0 := eventually_ne_atTop 0
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)
  have hL : Tendsto (fun n : ℕ => (a n : ℝ) / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (hp.const_div_atTop 6).congr' (ev.mono fun n hn => by simp [a, hn])
  have hR : Tendsto (fun n : ℕ => (a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (ev.mono fun n hn => by norm_num [a, hn])
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (H a (fun n => by cases n <;> norm_num [a]) hL ⟨1, by norm_num, hR⟩ (Or.inr (by rw [hG]; decide)))
  let m := 2 * N + 1
  have hm := (hN (m + 1) (by dsimp [m]; omega)).1
  have hr : (∑ i ∈ range (m + 1), a i) % (2 * tailGcd a 0) = 0 := by
    rw [hG, sum_range_succ']
    simp [a]
    dsimp [m]
    omega
  rw [hr] at hm
  obtain ⟨_, e, he⟩ := hm
  rw [sum_range_succ'] at he
  have h6 : (6 : ℤ) ∣ ∑ i ∈ range m, if e (i + 1) then (a (i + 1) : ℤ) else -(a (i + 1) : ℤ) :=
    dvd_sum fun i _ => by cases h : e (i + 1) <;> norm_num [a, h]
  rw [show (a 0 : ℤ) = 2 by decide] at he
  cases h : e 0 <;> simp [h] at he <;> omega
