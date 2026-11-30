import FreezingRounds
import WaitingConstants
import TrialWitnesses

/-! The product law by rounds and the one-round estimate for the freezing
process. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph

/-- The joint trial law can be read in round order. -/
theorem map_uniformTrials_transpose {V P : Type*} [Fintype V] [Fintype P] [Nonempty P]
    [MeasurableSpace P] [MeasurableSingletonClass P] (t : ℕ) :
    (uniformTrials V P t).map (fun x (i : Fin t) v => x v i) =
      Measure.pi (fun _ : Fin t => Occupancy.uniformRows V P) := by
  apply Measure.ext_of_singleton
  intro y
  have hMeas : Measurable (fun (x : V → Fin t → P) (i : Fin t) (v : V) => x v i) :=
    measurable_pi_lambda _ fun i =>
      measurable_pi_lambda _ fun v => (measurable_pi_apply i).comp (measurable_pi_apply v)
  have hPre : (fun (x : V → Fin t → P) (i : Fin t) (v : V) => x v i) ⁻¹' {y} =
      {fun v i => y i v} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact funext fun v => funext fun i => congrFun (congrFun h i) v
    · intro h
      exact funext fun i => funext fun v => congrFun (congrFun h v) i
  rw [Measure.map_apply hMeas (measurableSet_singleton _), hPre]
  unfold uniformTrials Occupancy.uniformRows
  simp_rw [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, ← pow_mul]
  rw [Nat.mul_comm]

/-- The ordinary one-round estimate also applies to the waiting group in
the freezing process whenever its vertices are below the threshold. -/
theorem measureReal_freeze_waiting_group_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : ℕ) (hR : 0 < R) (d : ℕ) (label : V → V → Fin (d + 1))
    (seed c : V → Option (Fin (d + 1))) (fixed group : Finset V) (known : V → Fin (d + 1))
    (critical batch cap : ℕ) (large : 4 * R ≤ d) (enoughBatch : 10 ≤ batch)
    (apart : Disjoint fixed group) (fewFixed : fixed.card ≤ d / waitingScale R)
    (smallGroup : group.card ≤ d / waitingScale R) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (uncolored : ∀ v ∈ group, c v = none)
    (available : ∀ v ∈ group, d / R ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (smallCap : cap ≤ d / waitingScale R)
    (safe : ∀ v ∈ group, (saturatedNeighbors G label seed c critical v).card ≤ cap) :
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known ∩
      {x | ∀ v ∈ group, freezeRound G label seed c x critical batch cap v = none}) ≤
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known) *
      (6 * waitingDecayAt R ^ group.card) := by
  have hEvent : {x | ∀ v ∈ group, freezeRound G label seed c x critical batch cap v = none} =
      {x | ∀ v ∈ group, round G label seed c x critical batch v = none} := by
    ext x
    constructor <;> intro h v hv
    · exact (freezeRound_eq_round G label seed c x critical batch cap v (safe v hv)).symm.trans (h v hv)
    · exact (freezeRound_eq_round G label seed c x critical batch cap v (safe v hv)).trans (h v hv)
  rw [hEvent]
  exact measureReal_waiting_group_uncolored_le_geometric_at G d label seed c fixed group known
    critical batch R hR large enoughBatch apart fewFixed smallGroup maxDegree uniqueLabel uncolored
    available (fun v hv => (safe v hv).trans smallCap)

end MolloyReed.Sparsification
