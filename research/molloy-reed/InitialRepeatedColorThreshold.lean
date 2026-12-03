import InitialExternalColorSelection
import InitialTruePaintProperties
import PersistentReserve
import PhaseTwoRawCompletion

/-! A fixed linear repeated-color target is compatible with the
Phase 1 expectations and with the local-lemma failure bound. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

private theorem eventually_exp_below_localLemma (a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, 7 * Real.exp (-(a * (d : ℝ))) ≤
      1 / (16 * ((((d + 1) ^ m : ℕ) : ℝ) + 1)) := by
  let c := a ^ (m + 1) / ((m + 1).factorial : ℝ)
  let B := (2 : ℝ) ^ m + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (112 * B / c)
  refine ⟨max N 1, ?_⟩
  intro d hd
  have hdNat : 1 ≤ d := (le_max_right _ _).trans hd
  have hdReal : (1 : ℝ) ≤ d := by exact_mod_cast hdNat
  have hScale : 112 * B ≤ c * (d : ℝ) := by
    have hCast : (N : ℝ) ≤ d := by exact_mod_cast (le_max_left N 1).trans hd
    exact (mul_comm (d : ℝ) c) ▸ (div_le_iff₀ hc).mp (hN.le.trans hCast)
  have hPolynomial : (((d + 1) ^ m : ℕ) : ℝ) + 1 ≤ B * (d : ℝ) ^ m := by
    have hSum : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith
    have hPow := pow_le_pow_left₀ (by positivity) hSum m
    have hOne : (1 : ℝ) ≤ (d : ℝ) ^ m := one_le_pow₀ hdReal
    push_cast
    calc
      ((d : ℝ) + 1) ^ m + 1 ≤ (2 * (d : ℝ)) ^ m + (d : ℝ) ^ m := add_le_add hPow hOne
      _ = _ := by rw [mul_pow]; dsimp only [B]; ring
  have hExp : (c * (d : ℝ)) * (d : ℝ) ^ m ≤ Real.exp (a * d) := by
    calc
      _ = (a * (d : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        rw [mul_pow, pow_succ (d : ℝ) m]
        dsimp only [c]
        ring
      _ ≤ _ := Real.pow_div_factorial_le_exp (a * (d : ℝ)) (by positivity) (m + 1)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
  calc
    _ ≤ 112 * B * (d : ℝ) ^ m := by linarith [mul_le_mul_of_nonneg_left hPolynomial (by norm_num : (0 : ℝ) ≤ 112)]
    _ ≤ (c * (d : ℝ)) * (d : ℝ) ^ m := mul_le_mul_of_nonneg_right hScale (by positivity)
    _ ≤ _ := by rw [one_mul]; exact hExp

private theorem repeatedColor_parameters :
    ∃ K D : ℕ, 0 < K ∧ 4000000 ≤ D ∧ 2 * K ≤ D ∧
      ∀ d ≥ D, let n := d / K; let t := 2 * n
        d + 1 ≤ (4 * K) * n ∧
        4 * (t : ℝ) ≤ ((d : ℝ) ^ 2 / 144000000) *
          (((d / 2 : ℕ) : ℝ) * (Real.exp (20 * Real.log (1 / 10000)) / ((d + 1 : ℕ) : ℝ) ^ 2)) / 2 ∧
        3 * (n : ℝ) ≤ ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ) ∧
        initialPhaseFailureBound d n t ≤ 1 / (16 * ((((d + 1) ^ 12 : ℕ) : ℝ) + 1)) := by
  let p := Real.exp (20 * Real.log (1 / 10000))
  have hp : 0 < p := Real.exp_pos _
  obtain ⟨K, hK⟩ := exists_nat_gt (max (192 * 144000000 / p) (300000000 : ℝ))
  have hKBig : (300000000 : ℝ) ≤ K := (le_max_right _ _).trans hK.le
  have hKR : (0 : ℝ) < K := lt_of_lt_of_le (by norm_num) hKBig
  have hKN : 0 < K := by exact_mod_cast hKR
  have hCoeff : 8 / (K : ℝ) ≤ p / (24 * 144000000) := by
    apply (div_le_div_iff₀ hKR (by norm_num)).mpr
    have h := (div_le_iff₀ hp).mp ((le_max_left _ _).trans hK.le)
    linarith
  let a : ℝ := 1 / (512 * (144000000 : ℝ) ^ 2)
  let b : ℝ := 1 / (131144 * (K : ℝ) ^ 2)
  let c : ℝ := -Real.log (3 / 4) / (2 * (K : ℝ))
  let e : ℝ := 1 / 32000000000000
  let γ := min a (min b (min c e))
  have hLog : 0 < -Real.log (3 / 4) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hγ : 0 < γ := by dsimp only [γ, a, b, c, e]; positivity
  have hγa : γ ≤ a := min_le_left _ _
  have hγb : γ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hγc : γ ≤ c := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγe : γ ≤ e := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N, hN⟩ := eventually_exp_below_localLemma γ hγ 12
  let D := max (max 4000000 (2 * K)) N
  refine ⟨K, D, hKN, (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro d hd
  let n := d / K
  let t := 2 * n
  have hLarge : 4000000 ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have hBig : 2 * K ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hFloorHigh : K * n ≤ d := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self d K
  have hFloorLow : d ≤ 2 * (K * n) := by
    have hNPos : 0 < n := Nat.div_pos (by omega) hKN
    have hRem := Nat.mod_lt d hKN
    have hSplit : d % K + K * n = d := Nat.mod_add_div d K
    have hKLe : K ≤ K * n := by
      simpa using Nat.mul_le_mul_left K (show 1 ≤ n from hNPos)
    omega
  have hAbove : (n : ℝ) ≤ (d : ℝ) / K := by
    apply (le_div_iff₀ hKR).mpr
    rw [mul_comm]
    exact_mod_cast hFloorHigh
  have hBelow : (d : ℝ) / (2 * (K : ℝ)) ≤ n := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ 2 * ((K : ℝ) * (n : ℝ)) := by exact_mod_cast hFloorLow
      _ = _ := by ring
  have hFraction : d + 1 ≤ (4 * K) * n := by
    rw [Nat.mul_assoc]
    omega
  have hHalf : (d : ℝ) / 3 ≤ ((d / 2 : ℕ) : ℝ) := by
    have h : d ≤ 3 * (d / 2) := by omega
    have hr : (d : ℝ) ≤ 3 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hRatio : (1 / 4 : ℝ) ≤ (d : ℝ) ^ 2 / ((d + 1 : ℕ) : ℝ) ^ 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hTwo : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
      push_cast
      have hOne : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      linarith
    nlinarith [pow_le_pow_left₀ (by positivity) hTwo 2]
  have hTarget : 4 * (t : ℝ) ≤ ((d : ℝ) ^ 2 / 144000000) *
      (((d / 2 : ℕ) : ℝ) * (p / ((d + 1 : ℕ) : ℝ) ^ 2)) / 2 := calc
    _ = 8 * (n : ℝ) := by simp only [t, Nat.cast_mul, Nat.cast_ofNat]; ring
    _ ≤ 8 * ((d : ℝ) / K) := mul_le_mul_of_nonneg_left hAbove (by norm_num)
    _ = (d : ℝ) * (8 / (K : ℝ)) := by ring
    _ ≤ (d : ℝ) * (p / (24 * 144000000)) := mul_le_mul_of_nonneg_left hCoeff hdR.le
    _ = (1 / 4 : ℝ) * ((d : ℝ) / 3) * p / (2 * 144000000) := by ring
    _ ≤ ((d : ℝ) ^ 2 / ((d + 1 : ℕ) : ℝ) ^ 2) *
        ((d / 2 : ℕ) : ℝ) * p / (2 * 144000000) := by gcongr
    _ = _ := by ring
  have hTBelow : (d : ℝ) / K ≤ (t : ℝ) := calc
    _ = 2 * ((d : ℝ) / (2 * (K : ℝ))) := by ring
    _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hBelow (by norm_num)
    _ = _ := by simp only [t, Nat.cast_mul, Nat.cast_ofNat]
  have hLoss : 3 * (n : ℝ) ≤ ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ) := by
    have hBudget : 3 / (K : ℝ) ≤ 1 / 100000000 := by
      apply (div_le_div_iff₀ hKR (by norm_num)).mpr
      linarith
    have hOmission : (d : ℝ) / 10000 ≤ ((d / 5000 : ℕ) : ℝ) := by
      have hn : d ≤ 10000 * (d / 5000) := by omega
      have hr : (d : ℝ) ≤ 10000 * ((d / 5000 : ℕ) : ℝ) := by exact_mod_cast hn
      linarith
    calc
      _ ≤ 3 * ((d : ℝ) / K) := mul_le_mul_of_nonneg_left hAbove (by norm_num)
      _ = (d : ℝ) * (3 / K) := by ring
      _ ≤ (d : ℝ) * (1 / 100000000) := mul_le_mul_of_nonneg_left hBudget hdR.le
      _ = ((d : ℝ) / 10000) ^ 2 / (d : ℝ) := by
        field_simp [hdR.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hOmission 2) hdR.le
  have hFirst : Real.exp (-(d : ℝ) / (512 * (144000000 : ℝ) ^ 2)) ≤ Real.exp (-(γ * (d : ℝ))) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = -(a * (d : ℝ)) := by dsimp only [a]; ring
      _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_right hγa hdR.le)
  have hSecond : Real.exp (-((t : ℝ) ^ 2) / (131144 * (d : ℝ))) ≤ Real.exp (-(γ * (d : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    apply neg_le_neg
    calc
      _ ≤ b * (d : ℝ) := mul_le_mul_of_nonneg_right hγb hdR.le
      _ = ((d : ℝ) / K) ^ 2 / (131144 * (d : ℝ)) := by
        dsimp only [b]
        field_simp [hdR.ne', hKR.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hTBelow 2) (by positivity)
  have hThird : (3 / 4 : ℝ) ^ n ≤ Real.exp (-(γ * (d : ℝ))) := by
    rw [← Real.exp_log (show (0 : ℝ) < 3 / 4 by norm_num), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hLower := mul_le_mul_of_nonneg_left hBelow hLog.le
    have hCEq : c * (d : ℝ) = -Real.log (3 / 4) * ((d : ℝ) / (2 * (K : ℝ))) := by
      dsimp only [c]
      ring
    linarith [mul_le_mul_of_nonneg_right hγc hdR.le]
  have hFourth : Real.exp (-(d : ℝ) / 32000000000000) ≤ Real.exp (-(γ * (d : ℝ))) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = -(e * (d : ℝ)) := by dsimp only [e]; ring
      _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_right hγe hdR.le)
  refine ⟨hFraction, hTarget, hLoss, ?_⟩
  unfold initialPhaseFailureBound
  refine (show _ ≤ 7 * Real.exp (-(γ * (d : ℝ))) by linarith).trans ?_
  exact hN d ((le_max_right _ _).trans hd)

open scoped Classical in
/-- For all sufficiently large degrees, a single Phase 1 sample
supplies at least `⌊d/K⌋` repeated true colors at every eligible vertex.
The true colors form a proper partial coloring with bounded incoming
rejects. The same colors certify a reserve of unused colors in every
extension. Each dense group loses fewer than `⌊d/K⌋` classes beyond its
initial omissions and meets the potential-reject cap for Phase 2.
The same sample controls external color coverage and the vertex-level
temporary counts for all cutoffs at least `Nat.clog 2 (d + 1)`.
The constants are independent of the graph and of the allowed palette
parameters. -/
theorem exists_uniform_repeatedColors_and_externalColorBounds :
    ∃ K D C : ℕ, 0 < K ∧ 2 * K ≤ D ∧ 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), D ≤ d → G.IsRegularOfDegree d →
        ∀ (label : V → V → Fin (d + 1)) (gap limit : ℕ),
          2000000 * gap ≤ d → 2 * limit ≤ d → 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d →
          (∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w) →
          (∀ v u, G.Adj v u → label v u = label u v) →
          ∀ (b : V → ℕ), (∀ x, 0 < b x) →
          ∃ (P : InitialClassPartition G d) (seed : ∀ j, Finset (P.Slot j)),
            (∀ j, (seed j).card = if P.dense j then d / 5000 else 0) ∧
            ∃ sample : P.InitialSample label gap limit,
              let paint := P.initialTruePaint label gap limit (4 * K) seed sample
              Proper G paint ∧ (∀ v, (incomingRejects G label paint v).card < C) ∧
              (∀ x, P.needsRepeatedColors x →
                d / K ≤ (InitialRejects.repeatedColorsIn paint (G.neighborFinset x) Finset.univ).card) ∧
              (∀ p : V → Option (Fin (d + 1)), Extends paint p → ∀ x, P.needsRepeatedColors x →
                d / K ≤ {a : Fin (d + 1) | ∀ v, G.Adj x v → p v ≠ some a}.ncard) ∧
              (∀ j, P.dense j →
                (P.uncoloredGroupClasses label gap limit (4 * K) seed sample j).card < d / 5000 + d / K) ∧
              (∀ x, P.dense (P.classOf x).1 →
                ((P.initialPotentialRejects label gap limit (4 * K) seed sample (P.classOf x).1 x).card : ℝ) <
                  3 * ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ)) ∧
              (∀ x c,
                let target := P.block (P.classOf x).1
                let sources := (Finset.univ \ target).filter (fun w => insideDegree G target w ≤ b x)
                ((externalColorNeighbors G target sources paint c).card : ℝ) <
                  initialBlockExternalAllowance G d (b x) target) ∧
              (∀ x c,
                let target := P.block (P.classOf x).1
                let sources := (Finset.univ \ target).filter (fun w => insideDegree G target w ≤ b x)
                ((externalColorNeighbors G target sources
                  (P.initialVertexTruePaint label gap limit (4 * K) seed sample) c).card : ℝ) <
                    initialBlockExternalAllowance G d (b x) target) ∧
              ∀ x a, Nat.clog 2 (d + 1) ≤ a → a ≤ d →
                (P.initialVertexTemporary label gap limit (4 * K) seed sample (P.classOf x).1 a).card <
                  144 * a := by
  obtain ⟨K, D, hK, hD, hDK, hParameters⟩ := repeatedColor_parameters
  let C := 2 * (101 + 4 * K) * (20000 * (4 * K) ^ 2)
  refine ⟨K, D, C, hK, hDK, by dsimp only [C]; positivity, ?_⟩
  intro V _ _ G _ d hd reg label gap limit smallGap smallLimit enough proper symmetric b hb
  have hLarge := hD.trans hd
  have hPos : 0 < d := by omega
  obtain ⟨P⟩ := InitialClassPartition.exists_of_regular (G := G) d hPos reg
  have h := hParameters d hd
  dsimp only at h
  obtain ⟨hFraction, hTarget, hLoss, hSmall⟩ := h
  obtain ⟨seed, hSeed, sample, hSample, hClasses, hPotential, hExternal, hVertexExternal, hTemporary⟩ :=
    P.exists_seed_and_sample_with_externalColorBounds label gap limit reg hLarge hPos
      smallGap smallLimit enough proper symmetric (4 * K) (d / K) (2 * (d / K)) (by omega)
      hFraction hTarget hLoss hSmall b hb
  obtain ⟨hProper, hRejects⟩ := P.initialTruePaint_proper_and_bounded label gap limit (4 * K) (by omega)
    symmetric seed sample
  let paint := P.initialTruePaint label gap limit (4 * K) seed sample
  have hRepeats (x : V) (hx : P.needsRepeatedColors x) :
      d / K ≤ (InitialRejects.repeatedColorsIn paint (G.neighborFinset x) Finset.univ).card := by
    simpa only [paint, show 2 * (d / K) - d / K = d / K by omega] using hSample x hx
  refine ⟨P, seed, hSeed, sample, hProper, hRejects, hRepeats, ?_, ?_, hPotential,
    hExternal, hVertexExternal, hTemporary⟩
  · intro p extension x hx
    let repeated := InitialRejects.repeatedColorsIn paint (G.neighborFinset x) Finset.univ
    have hSize : (G.neighborFinset x).card ≤ Fintype.card (Fin (d + 1)) := by
      rw [G.card_neighborFinset_eq_degree, reg.degree_eq, Fintype.card_fin]
      exact Nat.le_succ d
    have hReserve := persistent_reserve_of_repeated_colors (G.neighborFinset x) paint p repeated extension hSize
      (fun _ ha => (Finset.mem_filter.mp ha).2)
    exact (hRepeats x hx).trans (by simpa only [G.mem_neighborFinset] using hReserve)
  · intro j hj
    simpa only [hSeed j, if_pos hj] using hClasses j hj

open scoped Classical in
/-- The uniform Phase 1 reserve and reject guarantees. -/
theorem exists_uniform_repeatedColors :
    ∃ K D C : ℕ, 0 < K ∧ 2 * K ≤ D ∧ 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), D ≤ d → G.IsRegularOfDegree d →
        ∀ (label : V → V → Fin (d + 1)) (gap limit : ℕ),
          2000000 * gap ≤ d → 2 * limit ≤ d → 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d →
          (∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w) →
          (∀ v u, G.Adj v u → label v u = label u v) →
          ∃ (P : InitialClassPartition G d) (seed : ∀ j, Finset (P.Slot j)),
            (∀ j, (seed j).card = if P.dense j then d / 5000 else 0) ∧
            ∃ sample : P.InitialSample label gap limit,
              let paint := P.initialTruePaint label gap limit (4 * K) seed sample
              Proper G paint ∧ (∀ v, (incomingRejects G label paint v).card < C) ∧
              (∀ x, P.needsRepeatedColors x →
                d / K ≤ (InitialRejects.repeatedColorsIn paint (G.neighborFinset x) Finset.univ).card) ∧
              (∀ p : V → Option (Fin (d + 1)), Extends paint p → ∀ x, P.needsRepeatedColors x →
                d / K ≤ {a : Fin (d + 1) | ∀ v, G.Adj x v → p v ≠ some a}.ncard) ∧
              (∀ j, P.dense j →
                (P.uncoloredGroupClasses label gap limit (4 * K) seed sample j).card < d / 5000 + d / K) ∧
              ∀ x, P.dense (P.classOf x).1 →
                ((P.initialPotentialRejects label gap limit (4 * K) seed sample (P.classOf x).1 x).card : ℝ) <
                  3 * ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ) := by
  obtain ⟨K, D, C, hK, hD, hC, hSelect⟩ := exists_uniform_repeatedColors_and_externalColorBounds
  refine ⟨K, D, C, hK, hD, hC, ?_⟩
  intro V _ _ G _ d hd reg label gap limit smallGap smallLimit enough proper symmetric
  obtain ⟨P, seed, hSeed, sample, hProper, hRejects, hRepeats, hReserve, hClasses, hPotential, _⟩ :=
    hSelect G d hd reg label gap limit smallGap smallLimit enough proper symmetric (fun _ => 1) (by simp)
  exact ⟨P, seed, hSeed, sample, hProper, hRejects, hRepeats, hReserve, hClasses, hPotential⟩

open scoped Classical MolloyReed.DenseColoring in
/-- Phase 2 can preserve the Phase 1 reserve and bound coverage by each
external color in every near-full dense block. The source cutoff is on
the number of neighbors a source has inside the block. -/
theorem exists_uniform_phaseTwo_nearFull_externalColorBounds :
    ∃ K D C : ℕ, 0 < K ∧ 2 * K ≤ D ∧ 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), D ≤ d → G.IsRegularOfDegree d →
        ∀ (label : V → V → Fin (d + 1)) (gap limit b : ℕ),
          2000000 * gap ≤ d → 2 * limit ≤ d → 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d →
          (gap : ℝ) ≤ Real.log (d + 1 : ℝ) ^ 7 → 0 < b → (b : ℝ) ≤ (d : ℝ) ^ (7 / 8 : ℝ) →
          (∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w) →
          (∀ v u, G.Adj v u → label v u = label u v) →
          ∃ (P : InitialClassPartition G d) (seed : ∀ j, Finset (P.Slot j))
            (sample : P.InitialSample label gap limit) (state : ∀ j, P.DenseState j),
            let before := P.initialPrunedVertexPaint label gap limit (4 * K) seed sample
            let oldTrue := P.initialTruePaint label gap limit (4 * K) seed sample
            let paint := phaseTwoTruePaint G (fun v => (P.classOf v).1) label oldTrue before
              (P.assembledDensePaint state)
            (∀ j, P.PhaseTwoGroupOutcome label gap limit (4 * K) seed sample 1601 j (state j)) ∧
            Extends oldTrue paint ∧ Proper G paint ∧
            (∀ v, (incomingRejects G label paint v).card < C) ∧
            (∀ p : V → Option (Fin (d + 1)), Extends paint p → ∀ x, P.needsRepeatedColors x →
              d / K ≤ {a : Fin (d + 1) | ∀ v, G.Adj x v → p v ≠ some a}.ncard) ∧
            (∀ x, P.dense (P.classOf x).1 → d + 1 ≤ (P.classes (P.classOf x).1).card + gap →
              ∀ c,
                let target := P.block (P.classOf x).1
                let sources := (Finset.univ \ target).filter (fun w => insideDegree G target w ≤ b)
                ((externalColorNeighbors G target sources paint c).card : ℝ) < (d : ℝ) ^ (31 / 32 : ℝ)) ∧
            ∃ full : ∀ j, P.Slot j ↪ Fin (d + 1),
              Extends paint (some ∘ P.classAssignmentVertexColor full) ∧
              ∀ j w, full j w ∈ P.allowedColors label gap limit j := by
  obtain ⟨K, D₁, _, hK, hD₁, _, hSelect⟩ := exists_uniform_repeatedColors_and_externalColorBounds
  obtain ⟨D₂, hAsymptotic⟩ := exists_degree_threshold_for_externalAllowances
  let D := max (max D₁ D₂) 10000
  let C := 2 * (101 + 4 * K) * (20000 * (4 * K) ^ 2) + 1601
  refine ⟨K, D, C, hK, by omega, by dsimp only [C]; omega, ?_⟩
  intro V _ _ G _ d hd reg label gap limit b smallGap smallLimit enough hGap hb hbSize proper symmetric
  obtain ⟨P, seed, hSeed, sample, _, _, _, hReserve, _, hPotential, hBaseline, _, _⟩ :=
    hSelect G d (by omega) reg label gap limit smallGap smallLimit enough proper symmetric
      (fun _ => b) (fun _ => hb)
  have hSeed' (j : P.Group) (hj : P.dense j) : (seed j).card = d / 5000 := by
    simpa only [if_pos hj] using hSeed j
  have hCap (j : P.Group) (hj : P.dense j) (v : V) (hv : v ∈ P.block j) :
      ((P.initialPotentialRejects label gap limit (4 * K) seed sample j v).card : ℝ) <
        3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) := by
    have hGroup := (P.memBlock j v).mp hv
    have h := hPotential v (hGroup.symm ▸ hj)
    rwa [hGroup, ← hSeed' j hj] at h
  obtain ⟨state, hOutcome, hExtends, hProper, hRejects, hExternal⟩ :=
    P.exists_phaseTwo_absolute_externalColorBounds label gap limit (4 * K) seed sample 1601
      proper symmetric (by rfl) (by omega) (by omega) (fun v => (reg.degree_eq v).le)
      hSeed' hCap (fun _ => b) (fun _ => hb) hBaseline
  refine ⟨P, seed, sample, state, hOutcome, hExtends, hProper, hRejects, ?_, ?_, ?_⟩
  · intro p hExt x hx
    exact hReserve p (fun v c hc => hExt v c (hExtends v c hc)) x hx
  · intro x hx hFull c
    exact (hExternal x c).trans_le <|
      (P.externalAllowances_le_of_nearFullBlock (by omega) reg (P.classOf x).1 hx gap b smallGap hFull).trans
        (hAsymptotic d (by omega) b gap hbSize hGap)
  · let before := P.initialPrunedVertexPaint label gap limit (4 * K) seed sample
    let oldTrue := P.initialTruePaint label gap limit (4 * K) seed sample
    let after := P.assembledDensePaint state
    let groups := fun v => (P.classOf v).1
    let paint := phaseTwoTruePaint G groups label oldTrue before after
    have hBefore : Extends oldTrue before :=
      P.initialTruePaint_extends_to_initialPrunedVertexPaint label gap limit (4 * K) seed sample
    have hAfter : Extends before after :=
      fun v c h => (hOutcome (groups v)).2.1 (P.classOf v).2 c h
    have hRaw : Extends paint after :=
      fun _ _ h => phaseTwoTruePaint_assigns G groups label oldTrue before after hBefore hAfter h
    obtain ⟨full, hFull, _, hAllowed⟩ :=
      P.exists_phaseTwoRawCompletion label gap limit (4 * K) seed sample 1601 state hOutcome paint hRaw
    exact ⟨full, hFull, hAllowed⟩

end MolloyReed.RandomClassColors.InitialClassPartition
