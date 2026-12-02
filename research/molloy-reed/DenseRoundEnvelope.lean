import DenseRoundIteration
import Mathlib.Analysis.Real.Sqrt

/-! Numerical invariants for iterating the dense-group rounds. Combining
the two degree caps absorbs the contribution of newly activated targets. -/

namespace MolloyReed.DenseColoring

noncomputable def densePoolSurvival (n : ℕ) : ℝ :=
  1 - ((n - 2 * (n / 32) : ℕ) : ℝ) * ((199 / 200 : ℝ) / n)

theorem densePoolSurvival_mul_card (n : ℕ) (hn : 0 < n) :
    densePoolSurvival n * (n : ℝ) =
      (n : ℝ) - (199 / 200 : ℝ) * ((n - 2 * (n / 32) : ℕ) : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold densePoolSurvival
  field_simp [hn'.ne']

theorem densePoolSurvival_bounds (n : ℕ) (hSize : 10000 ≤ n) :
    (1 / 15 : ℝ) ≤ densePoolSurvival n ∧ densePoolSurvival n ≤ (7 / 100 : ℝ) := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnBig : (10000 : ℝ) ≤ n := by exact_mod_cast hSize
  have hSub : 2 * (n / 32) ≤ n := by omega
  have hFloor : (n : ℝ) ≤ 32 * ((n / 32 : ℕ) : ℝ) + 32 := by
    exact_mod_cast (show n ≤ 32 * (n / 32) + 32 by omega)
  have hCap : 32 * ((n / 32 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 32 * (n / 32) ≤ n by omega)
  have hMul := densePoolSurvival_mul_card n hn
  rw [Nat.cast_sub hSub, Nat.cast_mul, Nat.cast_ofNat] at hMul
  constructor
  · apply le_of_mul_le_mul_right _ hn'
    rw [hMul]
    linarith
  · apply le_of_mul_le_mul_right _ hn'
    rw [hMul]
    linarith

/-- A round with a long enough pool has room for the balancing padding
whenever the combined cap invariant holds. -/
theorem denseForbiddenCap_le_padding (n f p : ℕ) (κ : ℝ)
    (hSize : 10000 ≤ n) (hScale : 400000 * κ ≤ Real.sqrt n)
    (hInvariant : (f : ℝ) + 50 * p ≤ (3 / 100 : ℝ) * n + 400 * κ * Real.sqrt n) :
    f ≤ n / 32 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hRoot : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hSquare : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt hn
  have hSlack : 400 * κ * Real.sqrt n ≤ (n : ℝ) / 1000 := by
    nlinarith [mul_le_mul_of_nonneg_right hScale hRoot]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hSize' : (10000 : ℝ) ≤ n := by exact_mod_cast hSize
  have hFloor : (n : ℝ) ≤ 32 * ((n / 32 : ℕ) : ℝ) + 32 := by
    exact_mod_cast (show n ≤ 32 * (n / 32) + 32 by omega)
  have hResult : (f : ℝ) ≤ ((n / 32 : ℕ) : ℝ) := by linarith
  exact_mod_cast hResult

/-- The combined cap remains valid as the pool shrinks. The square-root
term pays for the deviations incurred in every successful round. -/
theorem denseCombinedCaps_step (n k f g p q κ δ : ℝ)
    (hn : 0 ≤ n) (hk : 0 ≤ k) (hp : 0 ≤ p) (hκ : 0 ≤ κ)
    (hScale : 400000 * κ ≤ Real.sqrt n)
    (hδLower : 1 / 15 ≤ δ) (hδUpper : δ ≤ 7 / 100)
    (hSizeLow : δ * n - κ * Real.sqrt n ≤ k)
    (hSizeHigh : k ≤ δ * n + κ * Real.sqrt n)
    (hReject : q ≤ p / 70 + κ * Real.sqrt n)
    (hForbidden : g ≤ δ * f + (199 / 100) * p + 2 * (κ * Real.sqrt n))
    (hInvariant : f + 50 * p ≤ (3 / 100) * n + 400 * κ * Real.sqrt n) :
    n / 16 ≤ k ∧ k ≤ n / 8 ∧
      g + 50 * q ≤ (3 / 100) * k + 400 * κ * Real.sqrt k := by
  let error := κ * Real.sqrt n
  have hRoot : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hError : 0 ≤ error := mul_nonneg hκ hRoot
  have hSquare : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn
  have hSmall : error ≤ n / 1000 := by
    change κ * Real.sqrt n ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hScale hRoot]
  have hδnLower := mul_le_mul_of_nonneg_right hδLower hn
  have hδnUpper := mul_le_mul_of_nonneg_right hδUpper hn
  have hLower : n / 16 ≤ k := by
    change δ * n - error ≤ k at hSizeLow
    linarith
  have hUpper : k ≤ n / 8 := by
    change k ≤ δ * n + error at hSizeHigh
    linarith
  have hRootK : Real.sqrt n / 4 ≤ Real.sqrt k := by
    apply (Real.le_sqrt (by positivity) hk).mpr
    nlinarith
  have hδ0 : 0 ≤ δ := by linarith
  have hδp := mul_le_mul_of_nonneg_right hδLower hp
  have hδError := mul_le_mul_of_nonneg_right hδUpper hError
  have hRootError := mul_le_mul_of_nonneg_left hRootK (show 0 ≤ 400 * κ by positivity)
  refine ⟨hLower, hUpper, ?_⟩
  change q ≤ p / 70 + error at hReject
  change g ≤ δ * f + (199 / 100) * p + 2 * error at hForbidden
  have hInv : f + 50 * p ≤ (3 / 100) * n + 400 * error := by
    dsimp only [error]
    linarith
  change δ * n - error ≤ k at hSizeLow
  calc
    g + 50 * q ≤ δ * (f + 50 * p) + 52 * error := by nlinarith
    _ ≤ δ * ((3 / 100) * n + 400 * error) + 52 * error :=
      add_le_add (mul_le_mul_of_nonneg_left hInv hδ0) (le_refl _)
    _ ≤ (3 / 100) * k + 400 * κ * Real.sqrt k := by
      change 400 * κ * (Real.sqrt n / 4) ≤ _ at hRootError
      have hEnough : 100 * error ≤ 400 * κ * Real.sqrt k := by
        dsimp only [error]
        linarith
      nlinarith

end MolloyReed.DenseColoring

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring

attribute [local instance] InitialClassPartition.groupDecidableEq

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

def denseStatePotentialCap (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) (s : P.DenseState j) : ℕ :=
  (P.block j).sup fun v => (P.potentialRejectNeighbors label s.slots s.colors v).card

def denseStateForbiddenCap (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) (s : P.DenseState j) : ℕ :=
  max ((Finset.univ : Finset s.slots).sup fun w =>
    (roundForbiddenColors (U := s.colors) (P.denseStateForbidden label j s) w).card)
    ((Finset.univ : Finset s.colors).sup fun c =>
      (roundForbiddenSlots (W := s.slots) (P.denseStateForbidden label j s) c).card)

private theorem real_finset_sup_le {I : Type*} (s : Finset I) (f : I → ℕ) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i ∈ s, (f i : ℝ) ≤ b) : ((s.sup f : ℕ) : ℝ) ≤ b := by
  have hNat : s.sup f ≤ ⌊b⌋₊ := Finset.sup_le fun i hi => (Nat.le_floor_iff hb).mpr (h i hi)
  exact (Nat.cast_le.mpr hNat).trans (Nat.floor_le hb)

theorem roundForbiddenColors_le_denseStateForbiddenCap (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) (s : P.DenseState j) (w : s.slots) :
    (roundForbiddenColors (U := s.colors) (P.denseStateForbidden label j s) w).card ≤
      P.denseStateForbiddenCap label j s :=
  (Finset.le_sup (f := fun w => (roundForbiddenColors (U := s.colors)
    (P.denseStateForbidden label j s) w).card) (Finset.mem_univ w)).trans (le_max_left _ _)

theorem roundForbiddenSlots_le_denseStateForbiddenCap (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) (s : P.DenseState j) (c : s.colors) :
    (roundForbiddenSlots (W := s.slots) (P.denseStateForbidden label j s) c).card ≤
      P.denseStateForbiddenCap label j s :=
  (Finset.le_sup (f := fun c => (roundForbiddenSlots (W := s.slots)
    (P.denseStateForbidden label j s) c).card) (Finset.mem_univ c)).trans (le_max_right _ _)

noncomputable def DenseStateEnvelope (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) (s : P.DenseState j) (κ : ℝ) : Prop :=
  (P.denseStateForbiddenCap label j s : ℝ) + 50 * (P.denseStatePotentialCap label j s : ℝ) ≤
    (3 / 100 : ℝ) * s.colors.card + 400 * κ * Real.sqrt s.colors.card

/-- Any good balanced outcome preserves the combined envelope and
the two-sided bounds on the unused pool. -/
theorem denseState_goodAdvance_preserves_envelope (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) (s : P.DenseState j)
    (baseline : Finset (P.InternalArc j)) (threshold : ℕ) (κ : ℝ)
    (valid : s.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hSize : 10000 ≤ s.colors.card) (hκ : 0 ≤ κ)
    (hScale : 400000 * κ ≤ Real.sqrt s.colors.card)
    (hInvariant : P.DenseStateEnvelope label j s κ)
    (adjusted : P.Slot j → Finset (Fin (d + 1))) (out : RoundOutcome s.slots s.colors)
    (hGood : P.DenseStateGoodAdvance label j s baseline threshold (s.colors.card / 32)
      (P.denseStatePotentialCap label j s) (κ * Real.sqrt s.colors.card / 2)
      (κ * Real.sqrt s.colors.card / 2) adjusted out) :
    let next := s.advance (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
      (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold adjusted out
    next.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold ∧
    (∀ w c, s.paint w = some c → next.paint w = some c) ∧
    ((s.colors.card : ℝ) / 16 ≤ (next.colors.card : ℝ)) ∧
    ((next.colors.card : ℝ) ≤ (s.colors.card : ℝ) / 8) ∧
    P.DenseStateEnvelope label j next κ := by
  obtain ⟨hValid, hPaint, hLow, hHigh, hNextPot, hNextRows, hNextCols⟩ := hGood
  let n := s.colors.card
  let f := P.denseStateForbiddenCap label j s
  let p := P.denseStatePotentialCap label j s
  let deviation := κ * Real.sqrt n / 2
  let δ := densePoolSurvival n
  have hPot (v : V) (hv : v ∈ P.block j) :
      (P.potentialRejectNeighbors label s.slots s.colors v).card ≤ p :=
    Finset.le_sup (f := fun x => (P.potentialRejectNeighbors label s.slots s.colors x).card) hv
  let next := s.advance (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
    (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold adjusted out
  let k := next.colors.card
  let g := P.denseStateForbiddenCap label j next
  let q := P.denseStatePotentialCap label j next
  have hN : 0 < n := by omega
  have hMeasure := densePoolSurvival_mul_card n hN
  obtain ⟨hδLower, hδUpper⟩ := densePoolSurvival_bounds n hSize
  have hδ0 : 0 ≤ δ := by change (1 / 15 : ℝ) ≤ δ at hδLower; linarith
  have hSizeLow : δ * (n : ℝ) - κ * Real.sqrt n ≤ (k : ℝ) := by
    change (s.slots.card : ℝ) - (199 / 200 : ℝ) * ((n - 2 * (n / 32) : ℕ) : ℝ) -
      (deviation + deviation) < (next.slots.card : ℝ) at hLow
    rw [valid.card_eq, hValid.card_eq] at hLow
    change δ * (n : ℝ) = (n : ℝ) - (199 / 200 : ℝ) * ((n - 2 * (n / 32) : ℕ) : ℝ) at hMeasure
    rw [hMeasure]
    dsimp only [deviation] at hLow
    change _ ≤ (next.colors.card : ℝ)
    linarith
  have hSizeHigh : (k : ℝ) ≤ δ * (n : ℝ) + κ * Real.sqrt n := by
    change (next.slots.card : ℝ) < (s.slots.card : ℝ) - (199 / 200 : ℝ) *
      ((n - 2 * (n / 32) : ℕ) : ℝ) + (deviation + deviation) at hHigh
    rw [valid.card_eq, hValid.card_eq] at hHigh
    change δ * (n : ℝ) = (n : ℝ) - (199 / 200 : ℝ) * ((n - 2 * (n / 32) : ℕ) : ℝ) at hMeasure
    rw [hMeasure]
    dsimp only [deviation] at hHigh
    change (next.colors.card : ℝ) ≤ _
    linarith
  have hq : (q : ℝ) ≤ (p : ℝ) / 70 + κ * Real.sqrt n := by
    apply real_finset_sup_le _ _ (by positivity)
    intro v hv
    have h := hNextPot v hv
    have hCap : ((P.potentialRejectNeighbors label s.slots s.colors v).card : ℝ) ≤ p :=
      Nat.cast_le.mpr (hPot v hv)
    change ((P.potentialRejectNeighbors label next.slots next.colors v).card : ℝ) <
      ((P.potentialRejectNeighbors label s.slots s.colors v).card : ℝ) / 70 +
        (deviation + deviation) at h
    dsimp only [deviation] at h
    linarith
  let rhs := δ * (f : ℝ) + (199 / 100 : ℝ) * (p : ℝ) + 2 * (κ * Real.sqrt n)
  have hRhs : 0 ≤ rhs := by dsimp only [rhs]; positivity
  have hg : (g : ℝ) ≤ rhs := by
    dsimp only [g, denseStateForbiddenCap]
    rw [Nat.cast_max]
    apply max_le
    · apply real_finset_sup_le _ _ hRhs
      intro w _
      obtain ⟨old, _, h⟩ := hNextRows w
      have hDegree : ((roundForbiddenColors (U := s.colors) (P.denseStateForbidden label j s) old).card : ℝ) ≤ f :=
        Nat.cast_le.mpr (P.roundForbiddenColors_le_denseStateForbiddenCap label j s old)
      have hProduct := mul_le_mul_of_nonneg_right hDegree hδ0
      change ((roundForbiddenColors (U := next.colors) (P.denseStateForbidden label j next) w).card : ℝ) <
        ((roundForbiddenColors (U := s.colors) (P.denseStateForbidden label j s) old).card : ℝ) *
          δ + (deviation + deviation) + ((199 / 100 : ℝ) * p + (deviation + deviation)) at h
      dsimp only [rhs, deviation]
      dsimp only [deviation] at h
      linarith
    · apply real_finset_sup_le _ _ hRhs
      intro c _
      obtain ⟨old, _, h⟩ := hNextCols c
      have hDegree : ((roundForbiddenSlots (W := s.slots) (P.denseStateForbidden label j s) old).card : ℝ) ≤ f :=
        Nat.cast_le.mpr (P.roundForbiddenSlots_le_denseStateForbiddenCap label j s old)
      have hProduct := mul_le_mul_of_nonneg_right hDegree hδ0
      change ((roundForbiddenSlots (W := next.slots) (P.denseStateForbidden label j next) c).card : ℝ) <
        ((roundForbiddenSlots (W := s.slots) (P.denseStateForbidden label j s) old).card : ℝ) *
          δ + (deviation + deviation) + ((199 / 100 : ℝ) * p + (deviation + deviation)) at h
      dsimp only [rhs, deviation]
      dsimp only [deviation] at h
      linarith
  obtain ⟨hLeft, hRight, hNext⟩ := denseCombinedCaps_step n k f g p q κ δ
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hκ hScale hδLower hδUpper hSizeLow hSizeHigh
    hq hg hInvariant
  exact ⟨hValid, hPaint, hLeft, hRight, hNext⟩

/-- One good round preserves the combined envelope and removes at
least seven eighths of the unused colors. -/
theorem exists_denseState_advance_with_envelope (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) (s : P.DenseState j)
    (baseline : Finset (P.InternalArc j)) (threshold : ℕ) (κ : ℝ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (valid : s.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hThreshold : 1601 ≤ threshold) (hSize : 10000 ≤ s.colors.card)
    (hκ : 0 ≤ κ) (hScale : 400000 * κ ≤ Real.sqrt s.colors.card)
    (hInvariant : P.DenseStateEnvelope label j s κ)
    (hBudget : denseRoundFailureBudget s.slots.card (P.block j).card threshold
      (κ * Real.sqrt s.colors.card / 2) (κ * Real.sqrt s.colors.card / 2) < 1) :
    ∃ next : P.DenseState j, (next.Valid Finset.univ baseline (P.internalArcSource j)
      (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold) ∧
      (∀ w c, s.paint w = some c → next.paint w = some c) ∧
      ((s.colors.card : ℝ) / 16 ≤ (next.colors.card : ℝ)) ∧
      ((next.colors.card : ℝ) ≤ (s.colors.card : ℝ) / 8) ∧
      P.DenseStateEnvelope label j next κ := by
  let n := s.colors.card
  let f := P.denseStateForbiddenCap label j s
  let p := P.denseStatePotentialCap label j s
  let deviation := κ * Real.sqrt n / 2
  have hDev : 0 ≤ deviation := by dsimp [deviation]; positivity
  have hTime : denseRoundPaddingAdmissible n (n / 32) := Or.inr ⟨hSize, by omega⟩
  have hForbidden : f ≤ n / 32 := denseForbiddenCap_le_padding n f p κ hSize hScale hInvariant
  have hRows (w : s.slots) :
      (roundForbiddenColors (U := s.colors) (P.denseStateForbidden label j s) w).card ≤ n / 32 :=
    (P.roundForbiddenColors_le_denseStateForbiddenCap label j s w).trans hForbidden
  have hCols (c : s.colors) :
      (roundForbiddenSlots (W := s.slots) (P.denseStateForbidden label j s) c).card ≤ n / 32 :=
    (P.roundForbiddenSlots_le_denseStateForbiddenCap label j s c).trans hForbidden
  have hPot (v : V) (hv : v ∈ P.block j) :
      (P.potentialRejectNeighbors label s.slots s.colors v).card ≤ p :=
    Finset.le_sup (f := fun x => (P.potentialRejectNeighbors label s.slots s.colors x).card) hv
  obtain ⟨adjusted, out, hGood⟩ := P.exists_denseState_advance_good label j s baseline threshold (n / 32) p
    proper symmetric valid hThreshold hTime hRows hCols hPot deviation deviation hDev hDev hBudget
  exact ⟨_, P.denseState_goodAdvance_preserves_envelope label j s baseline threshold κ valid
    hSize hκ hScale hInvariant adjusted out hGood⟩

/-- A uniform error budget above the cutoff gives a finite sequence of
valid advances ending below the cutoff, with the original paint intact. -/
theorem exists_denseState_below_cutoff (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) (initial : P.DenseState j)
    (baseline : Finset (P.InternalArc j)) (threshold cutoff : ℕ) (κ : ℝ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (valid : initial.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hThreshold : 1601 ≤ threshold) (hCutoff : 10000 ≤ cutoff)
    (hκ : 0 ≤ κ) (hScale : 400000 * κ ≤ Real.sqrt cutoff)
    (hInvariant : P.DenseStateEnvelope label j initial κ)
    (hBudget : ∀ n, cutoff ≤ n → n ≤ initial.colors.card →
      denseRoundFailureBudget n (P.block j).card threshold (κ * Real.sqrt n / 2) (κ * Real.sqrt n / 2) < 1) :
    ∃ final : P.DenseState j, (final.Valid Finset.univ baseline (P.internalArcSource j)
      (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold) ∧
      (∀ w c, initial.paint w = some c → final.paint w = some c) ∧
      final.colors.card < cutoff ∧ P.DenseStateEnvelope label j final κ := by
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  have iterate (n : ℕ) : ∀ s : P.DenseState j, s.colors.card = n → n ≤ initial.colors.card →
      s.Valid arcs baseline source target arcColor threshold → P.DenseStateEnvelope label j s κ →
      ∃ final : P.DenseState j, final.Valid arcs baseline source target arcColor threshold ∧
        (∀ w c, s.paint w = some c → final.paint w = some c) ∧
        final.colors.card < cutoff ∧ P.DenseStateEnvelope label j final κ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs hUpper hsValid hsInvariant
      by_cases hStop : n < cutoff
      · exact ⟨s, hsValid, fun _ _ h => h, by omega, hsInvariant⟩
      have hn : cutoff ≤ s.colors.card := by omega
      have hSize : 10000 ≤ s.colors.card := hCutoff.trans hn
      have hS : 400000 * κ ≤ Real.sqrt s.colors.card :=
        hScale.trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn))
      have hB : denseRoundFailureBudget s.slots.card (P.block j).card threshold
          (κ * Real.sqrt s.colors.card / 2) (κ * Real.sqrt s.colors.card / 2) < 1 := by
        rw [hsValid.card_eq, hs]
        exact hBudget n (by omega) hUpper
      obtain ⟨next, nextValid, hPaint, _, hShrinks, nextInv⟩ := P.exists_denseState_advance_with_envelope
        label j s baseline threshold κ proper symmetric hsValid hThreshold hSize hκ hS hsInvariant hB
      have hStrict : next.colors.card < s.colors.card := by
        have hSize' : (0 : ℝ) < s.colors.card := by exact_mod_cast (show 0 < s.colors.card by omega)
        exact_mod_cast (show (next.colors.card : ℝ) < (s.colors.card : ℝ) by linarith)
      obtain ⟨final, hFinal, hExtends, hFinalSize, hFinalInv⟩ :=
        ih next.colors.card (hStrict.trans_le hs.le) next rfl
          (hStrict.le.trans (hs.le.trans hUpper)) nextValid nextInv
      exact ⟨final, hFinal, fun w c h => hExtends w c (hPaint w c h), hFinalSize, hFinalInv⟩
  exact iterate initial.colors.card initial rfl le_rfl valid hInvariant

noncomputable def denseRoundLogScale (pool vertices threshold : ℕ) : ℝ :=
  32 * (threshold : ℝ) * Real.sqrt (2 * Real.log (8 * (2 + (vertices : ℝ) + 4 * (pool : ℝ))))

noncomputable def denseRoundStoppingSize (pool vertices threshold : ℕ) : ℕ :=
  max 10000 ⌈(400000 * denseRoundLogScale pool vertices threshold) ^ 2⌉₊

/-- The logarithmic scale leaves at least three quarters of the
round law available for the internal success event. -/
theorem denseRoundFailureBudget_le_quarter (n pool vertices threshold : ℕ)
    (hn : 0 < n) (hPool : n ≤ pool) (hThreshold : 0 < threshold) :
    let κ := denseRoundLogScale pool vertices threshold
    denseRoundFailureBudget n vertices threshold
      (κ * Real.sqrt n / 2) (κ * Real.sqrt n / 2) ≤ 1 / 4 := by
  let count := 2 + (vertices : ℝ) + 4 * (pool : ℝ)
  let L := Real.log (8 * count)
  let κ := denseRoundLogScale pool vertices threshold
  have hCount : 0 < count := by dsimp [count]; positivity
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    dsimp only [count]
    linarith [Nat.cast_nonneg (α := ℝ) vertices, Nat.cast_nonneg (α := ℝ) pool]
  have hX : (κ * Real.sqrt (n : ℝ) / 2) ^ 2 = 2 * (n : ℝ) * (16 * (threshold : ℝ)) ^ 2 * L := by
    change (32 * (threshold : ℝ) * Real.sqrt (2 * L) * Real.sqrt (n : ℝ) / 2) ^ 2 = _
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * L),
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hCost : (4 : ℝ) ≤ (16 * (threshold : ℝ)) ^ 2 := by
    have hT : (1 : ℝ) ≤ threshold := by exact_mod_cast hThreshold
    nlinarith [sq_nonneg ((threshold : ℝ) - 1)]
  have hY : 8 * (n : ℝ) * L ≤ (κ * Real.sqrt (n : ℝ) / 2) ^ 2 := by
    rw [hX]
    calc
      _ = 2 * (n : ℝ) * 4 * L := by ring
      _ ≤ _ := by gcongr
  have hTail := denseRoundFailureBudget_le_exp n vertices threshold _ _ L hn hThreshold hL hX.ge hY
  have hExp : Real.exp (-L) = (8 * count)⁻¹ := by
    dsimp only [L]
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 8 * count)]
  rw [hExp] at hTail
  refine hTail.trans ?_
  calc
    _ ≤ 2 * count * ((8 * count)⁻¹) := by
      have hnP : (n : ℝ) ≤ pool := Nat.cast_le.mpr hPool
      dsimp only [count]
      gcongr
    _ = _ := by
      field_simp [hCount.ne']
      norm_num

/-- With an explicit logarithmic cutoff, the iteration terminates and
keeps both the original paint and the internal reject bound. -/
theorem exists_denseState_below_logarithmic_cutoff (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) (initial : P.DenseState j)
    (baseline : Finset (P.InternalArc j)) (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (valid : initial.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hThreshold : 1601 ≤ threshold)
    (hInitial : (P.denseStateForbiddenCap label j initial : ℝ) +
      50 * (P.denseStatePotentialCap label j initial : ℝ) ≤ (3 / 100 : ℝ) * initial.colors.card) :
    ∃ final : P.DenseState j, (final.Valid Finset.univ baseline (P.internalArcSource j)
      (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold) ∧
      (∀ w c, initial.paint w = some c → final.paint w = some c) ∧
      final.colors.card < denseRoundStoppingSize initial.colors.card (P.block j).card threshold := by
  let pool := initial.colors.card
  let vertices := (P.block j).card
  let κ := denseRoundLogScale pool vertices threshold
  let cutoff := denseRoundStoppingSize pool vertices threshold
  have hκ : 0 ≤ κ := by dsimp [κ, denseRoundLogScale]; positivity
  have hCutoff : 10000 ≤ cutoff := le_max_left _ _
  have hScale : 400000 * κ ≤ Real.sqrt cutoff := by
    apply Real.le_sqrt_of_sq_le
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 10000 _))
  have hInvariant : P.DenseStateEnvelope label j initial κ :=
    hInitial.trans (le_add_of_nonneg_right (by positivity))
  have hBudget (n : ℕ) (hn : cutoff ≤ n) (hnPool : n ≤ pool) :
      denseRoundFailureBudget n vertices threshold (κ * Real.sqrt n / 2) (κ * Real.sqrt n / 2) < 1 :=
    (denseRoundFailureBudget_le_quarter n pool vertices threshold (by omega) hnPool (by omega)).trans_lt
      (by norm_num)
  obtain ⟨final, hValid, hPaint, hSize, _⟩ :=
    P.exists_denseState_below_cutoff label j initial baseline threshold cutoff κ proper symmetric valid
      hThreshold hCutoff hκ hScale hInvariant hBudget
  exact ⟨final, hValid, hPaint, hSize⟩

/-- The Phase 1 potential-reject cap supplies the combined initial cap. -/
theorem initialDenseState_cap_le_pool (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (j : P.Group) (hd : 0 < d)
    (hSeed : (seed j).card = d / 5000)
    (hCap : ∀ v ∈ P.block j, ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
      3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ)) :
    let initial := P.initialDenseState label gap limit F seed sample j
    (P.denseStateForbiddenCap label j initial : ℝ) + 50 * (P.denseStatePotentialCap label j initial : ℝ) ≤
      (3 / 100 : ℝ) * initial.colors.card := by
  let initial := P.initialDenseState label gap limit F seed sample j
  have hCard : initial.slots.card = initial.colors.card :=
    (P.initialDenseState_valid label gap limit F seed sample j 1 (by decide)).card_eq
  have hForbidden : P.denseStateForbiddenCap label j initial = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold denseStateForbiddenCap
    apply max_le
    · apply Finset.sup_le
      intro w _
      simp [initial, P.initialDenseState_forbidden_empty, roundForbiddenColors]
    · apply Finset.sup_le
      intro c _
      simp [initial, P.initialDenseState_forbidden_empty, roundForbiddenSlots]
  have hp : (P.denseStatePotentialCap label j initial : ℝ) ≤ 3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) := by
    apply real_finset_sup_le _ _ (by positivity)
    intro v hv
    exact (hCap v hv).le
  have hOmissionCap : (5000 : ℝ) * ((seed j).card : ℝ) ≤ d := by
    exact_mod_cast (show 5000 * (seed j).card ≤ d by rw [hSeed]; omega)
  have hLower : ((seed j).card : ℝ) ≤ initial.colors.card := by
    rw [← hCard]
    change ((seed j).card : ℝ) ≤ ((P.uncoloredGroupClasses label gap limit F seed sample j).card : ℝ)
    exact_mod_cast (show (seed j).card ≤ (P.uncoloredGroupClasses label gap limit F seed sample j).card by
      rw [P.card_uncoloredGroupClasses_eq_add_pruned]
      omega)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hRatio : ((seed j).card : ℝ) / (d : ℝ) ≤ (1 / 5000 : ℝ) :=
    (div_le_iff₀ hd').mpr (by linarith)
  have hPadded : (P.denseStatePotentialCap label j initial : ℝ) ≤
      (3 / 5000 : ℝ) * initial.colors.card := by
    calc
      _ ≤ 3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) := hp
      _ = 3 * ((seed j).card : ℝ) * (((seed j).card : ℝ) / (d : ℝ)) := by ring
      _ ≤ 3 * (initial.colors.card : ℝ) * (1 / 5000) := by gcongr
      _ = _ := by ring
  change (P.denseStateForbiddenCap label j initial : ℝ) + 50 * (P.denseStatePotentialCap label j initial : ℝ) ≤ _
  rw [hForbidden, Nat.cast_zero, zero_add]
  linarith

/-- The phase-one potential-reject bound starts the iteration with an
empty forbidden relation and suffices to reach the logarithmic cutoff. -/
theorem exists_denseState_from_initial_below_logarithmic_cutoff (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (j : P.Group) (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 0 < d) (hSeed : (seed j).card = d / 5000)
    (hCap : ∀ v ∈ P.block j, ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
      3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ)) :
    let initial := P.initialDenseState label gap limit F seed sample j
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let source := P.internalArcSource j
    let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
    let baseline := arcs.filter fun e => initial.paint (source e) = some (arcColor e)
    ∃ final : P.DenseState j, final.Valid arcs baseline source (fun e => e.val.2) arcColor threshold ∧
      (∀ w c, initial.paint w = some c → final.paint w = some c) ∧
      final.colors.card < denseRoundStoppingSize initial.colors.card (P.block j).card threshold := by
  let initial := P.initialDenseState label gap limit F seed sample j
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  let baseline := arcs.filter fun e => initial.paint (source e) = some (arcColor e)
  have valid : initial.Valid arcs baseline source (fun e => e.val.2) arcColor threshold :=
    P.initialDenseState_valid label gap limit F seed sample j threshold (by omega)
  exact P.exists_denseState_below_logarithmic_cutoff label j initial baseline threshold
    proper symmetric valid hThreshold (P.initialDenseState_cap_le_pool label gap limit F seed sample j hd hSeed hCap)

end MolloyReed.RandomClassColors.InitialClassPartition
