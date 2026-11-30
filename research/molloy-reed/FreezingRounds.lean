import SparsificationRounds

/-! Rounds that leave an uncolored vertex fixed when too many of its
neighbors have reached their reject budget. A vertex that later contributes
a reject must have stayed below the threshold throughout its wait. -/

namespace MolloyReed.Sparsification

open SimpleGraph

variable {V P : Type*} [Fintype V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- The neighbors which have reached the cumulative reject threshold. -/
def saturatedNeighbors (seed c : V → Option P) (critical : ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u => critical ≤ (newRejects G label seed c u).card

theorem newRejects_mono (seed c p : V → Option P) (ext : Extends c p) (u : V) :
    newRejects G label seed c u ⊆ newRejects G label seed p u := by
  intro v hv
  obtain ⟨hit, hSeed⟩ := Finset.mem_filter.mp hv
  obtain ⟨adj, color⟩ := Finset.mem_filter.mp hit
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨adj, ext v _ color⟩, hSeed⟩

theorem saturatedNeighbors_mono (seed c p : V → Option P) (ext : Extends c p)
    (critical : ℕ) (v : V) :
    saturatedNeighbors G label seed c critical v ⊆ saturatedNeighbors G label seed p critical v := by
  intro u hu
  obtain ⟨adj, count⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨adj, count.trans (Finset.card_le_card (newRejects_mono G label seed c p ext u))⟩

noncomputable def freezeRound (seed c : V → Option P) (trial : V → P)
    (critical batch cap : ℕ) (v : V) : Option P :=
  if cap < (saturatedNeighbors G label seed c critical v).card then c v
  else round G label seed c trial critical batch v

theorem freezeRound_eq_round (seed c : V → Option P) (trial : V → P)
    (critical batch cap : ℕ) (v : V)
    (safe : (saturatedNeighbors G label seed c critical v).card ≤ cap) :
    freezeRound G label seed c trial critical batch cap v = round G label seed c trial critical batch v := by
  exact if_neg safe.not_gt

theorem freezeRound_extends (seed c : V → Option P) (trial : V → P) (critical batch cap : ℕ) :
    Extends c (freezeRound G label seed c trial critical batch cap) := by
  intro v a color
  by_cases hv : cap < (saturatedNeighbors G label seed c critical v).card
  · simpa [freezeRound, hv] using color
  · simpa [freezeRound, hv] using round_extends G label seed c trial critical batch v a color

private theorem round_extends_freezeRound (seed c : V → Option P) (trial : V → P)
    (critical batch cap : ℕ) :
    Extends (freezeRound G label seed c trial critical batch cap) (round G label seed c trial critical batch) := by
  intro v a color
  by_cases hv : cap < (saturatedNeighbors G label seed c critical v).card
  · exact round_extends G label seed c trial critical batch v a (by simpa [freezeRound, hv] using color)
  · simpa [freezeRound, hv] using color

theorem freezeRound_proper (seed c : V → Option P) (trial : V → P) (critical batch cap : ℕ)
    (proper : Proper G c) : Proper G (freezeRound G label seed c trial critical batch cap) := by
  intro v w a adj hv hw
  have hExt := round_extends_freezeRound G label seed c trial critical batch cap
  exact round_proper G label seed c trial critical batch proper v w a adj (hExt v a hv) (hExt w a hw)

noncomputable def freezeRun (seed c : V → Option P) (trials : List (V → P))
    (critical batch cap : ℕ) : V → Option P :=
  trials.foldl (fun state trial => freezeRound G label seed state trial critical batch cap) c

theorem freezeRun_extends (seed c : V → Option P) (trials : List (V → P)) (critical batch cap : ℕ) :
    Extends c (freezeRun G label seed c trials critical batch cap) := by
  induction trials generalizing c with
  | nil => exact fun _ _ h => h
  | cons trial trials ih =>
    exact fun v a h => ih _ v a (freezeRound_extends G label seed c trial critical batch cap v a h)

theorem freezeRun_append (seed c : V → Option P) (before after : List (V → P))
    (critical batch cap : ℕ) :
    freezeRun G label seed c (before ++ after) critical batch cap =
      freezeRun G label seed (freezeRun G label seed c before critical batch cap) after critical batch cap := by
  simp only [freezeRun, List.foldl_append]

theorem freezeRun_proper (seed c : V → Option P) (trials : List (V → P)) (critical batch cap : ℕ)
    (proper : Proper G c) : Proper G (freezeRun G label seed c trials critical batch cap) := by
  induction trials generalizing c with
  | nil => exact proper
  | cons trial trials ih =>
    exact ih _ (freezeRound_proper G label seed c trial critical batch cap proper)

theorem freezeRun_newRejects_card_le (seed c : V → Option P) (trials : List (V → P))
    (critical batch cap : ℕ) (u : V) (initial : (newRejects G label seed c u).card ≤ critical + batch) :
    (newRejects G label seed (freezeRun G label seed c trials critical batch cap) u).card ≤ critical + batch := by
  induction trials generalizing c with
  | nil => exact initial
  | cons trial trials ih =>
    apply ih
    refine (Finset.card_le_card (newRejects_mono G label seed _ _
      (round_extends_freezeRound G label seed c trial critical batch cap) u)).trans ?_
    exact (newRejects_round_card_le G label seed c trial critical batch u).trans (max_le initial le_rfl)

theorem freezeRun_incomingRejects_card_le (seed : V → Option P) (trials : List (V → P))
    (critical batch cap : ℕ) (u : V) :
    (incomingRejects G label (freezeRun G label seed seed trials critical batch cap) u).card ≤
      (incomingRejects G label seed u).card + (critical + batch) := by
  classical
  let final := freezeRun G label seed seed trials critical batch cap
  have hEmpty : newRejects G label seed seed u = ∅ := by
    ext v
    cases hv : seed v <;> simp [newRejects, incomingRejects, hv]
  have hNew : (newRejects G label seed final u).card ≤ critical + batch :=
    freezeRun_newRejects_card_le G label seed seed trials critical batch cap u (by simp [hEmpty])
  have hSub : incomingRejects G label final u ⊆
      incomingRejects G label seed u ∪ newRejects G label seed final u := by
    intro v hv
    obtain ⟨adj, hColor⟩ := Finset.mem_filter.mp hv
    cases hSeed : seed v with
    | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hSeed⟩)
    | some a =>
      have hExt := freezeRun_extends G label seed seed trials critical batch cap v a hSeed
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨adj, hSeed.trans (hExt.symm.trans hColor)⟩)
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hNew _))

/-- A frozen uncolored vertex can never acquire a color, because its set
of saturated neighbors only grows. -/
theorem freezeRun_none_of_frozen (seed c : V → Option P) (trials : List (V → P))
    (critical batch cap : ℕ) (v : V) (uncolored : c v = none)
    (frozen : cap < (saturatedNeighbors G label seed c critical v).card) :
    freezeRun G label seed c trials critical batch cap v = none := by
  induction trials generalizing c with
  | nil => exact uncolored
  | cons trial trials ih =>
    apply ih
    · simpa [freezeRound, frozen] using uncolored
    · exact frozen.trans_le (Finset.card_le_card (saturatedNeighbors_mono G label seed c _
        (freezeRound_extends G label seed c trial critical batch cap) critical v))

/-- Any vertex that gets a color later was below the frozen threshold at
every prefix where it was still uncolored. -/
theorem safe_of_later_color (seed c : V → Option P) (before after : List (V → P))
    (critical batch cap : ℕ) (v : V) (a : P)
    (uncolored : freezeRun G label seed c before critical batch cap v = none)
    (colored : freezeRun G label seed c (before ++ after) critical batch cap v = some a) :
    (saturatedNeighbors G label seed (freezeRun G label seed c before critical batch cap) critical v).card ≤ cap := by
  apply le_of_not_gt
  intro frozen
  rw [freezeRun_append, freezeRun_none_of_frozen G label _ _ _ _ _ _ _ uncolored frozen] at colored
  cases colored

/-- Every new color has a witness at the round in which it was retained. -/
theorem exists_round_of_new_color (seed c : V → Option P) (trials : List (V → P))
    (critical batch cap : ℕ) (v : V) (a : P) (initial : c v = none)
    (final : freezeRun G label seed c trials critical batch cap v = some a) :
    ∃ (before : List (V → P)) (trial : V → P) (after : List (V → P)),
      trials = before ++ trial :: after ∧
      Retains G label seed (freezeRun G label seed c before critical batch cap) trial critical batch v ∧
      trial v = a ∧
      (saturatedNeighbors G label seed (freezeRun G label seed c before critical batch cap) critical v).card ≤ cap := by
  classical
  induction trials generalizing c with
  | nil =>
    change c v = some a at final
    simp [initial] at final
  | cons trial after ih =>
    let next := freezeRound G label seed c trial critical batch cap
    change freezeRun G label seed next after critical batch cap v = some a at final
    cases hNext : next v with
    | none =>
      obtain ⟨before, used, later, hList, hRetained, hColor, hSafe⟩ := ih next hNext final
      exact ⟨trial :: before, used, later, congrArg (List.cons trial) hList, hRetained, hColor, hSafe⟩
    | some b =>
      have hEq : b = a := Option.some.inj
        ((freezeRun_extends G label seed next after critical batch cap v b hNext).symm.trans final)
      have hSafe : (saturatedNeighbors G label seed c critical v).card ≤ cap := by
        apply le_of_not_gt
        intro hFrozen
        simp [next, freezeRound, hFrozen, initial] at hNext
      have hRound : round G label seed c trial critical batch v = some b :=
        (freezeRound_eq_round G label seed c trial critical batch cap v hSafe).symm.trans hNext
      have hKeep : Retains G label seed c trial critical batch v := by
        by_contra h
        simp [round, h, initial] at hRound
      have hColor : trial v = b := by simpa [round, hKeep] using hRound
      exact ⟨[], trial, after, rfl, hKeep, hColor.trans hEq, hSafe⟩

private theorem saturatedNeighbors_local (seed c₁ c₂ : V → Option P) (critical : ℕ) (v : V)
    (agree : ∀ w, G.edist v w ≤ 2 → c₁ w = c₂ w) :
    saturatedNeighbors G label seed c₁ critical v = saturatedNeighbors G label seed c₂ critical v := by
  ext u
  by_cases hu : G.Adj v u
  · have hCount : newRejects G label seed c₁ u = newRejects G label seed c₂ u := by
      ext w
      by_cases hw : G.Adj u w
      · have near : G.edist v w ≤ 2 := by
          simpa [G.edist_eq_one_iff_adj.mpr hu, G.edist_eq_one_iff_adj.mpr hw, one_add_one_eq_two] using
            (G.edist_triangle (u := v) (v := u) (w := w))
        simp [newRejects, incomingRejects, hw, agree w near]
      · simp [newRejects, incomingRejects, hw]
    simp [saturatedNeighbors, hu, hCount]
  · simp [saturatedNeighbors, hu]

/-- A freeze round still has locality radius two. -/
theorem freezeRound_local (seed c₁ c₂ : V → Option P) (trial₁ trial₂ : V → P)
    (critical batch cap : ℕ) (v : V)
    (agree : ∀ w, G.edist v w ≤ 2 → c₁ w = c₂ w)
    (trials : ∀ w, G.edist v w ≤ 2 → trial₁ w = trial₂ w) :
    freezeRound G label seed c₁ trial₁ critical batch cap v =
      freezeRound G label seed c₂ trial₂ critical batch cap v := by
  unfold freezeRound
  rw [saturatedNeighbors_local G label seed c₁ c₂ critical v agree, agree v (by simp),
    round_local G label seed seed c₁ c₂ trial₁ trial₂ critical batch v (fun _ _ => rfl) agree trials]

/-- After `t` freeze rounds, the final color is determined by trials
within distance `2t`. -/
theorem freezeRun_local (seed c₁ c₂ : V → Option P) (trials₁ trials₂ : List (V → P))
    (critical batch cap : ℕ) (v : V)
    (hColor : ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) → c₁ w = c₂ w)
    (hTrials : List.Forall₂
      (fun f g => ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) → f w = g w) trials₁ trials₂) :
    freezeRun G label seed c₁ trials₁ critical batch cap v =
      freezeRun G label seed c₂ trials₂ critical batch cap v := by
  induction trials₁ generalizing trials₂ c₁ c₂ with
  | nil =>
    cases hTrials
    exact hColor v (by simp)
  | cons f fs ih =>
    cases hTrials with
    | @cons _ g _ gs hfg hRest =>
      have narrow (w : V) (hw : G.edist v w ≤ (↑(2 * fs.length) : ℕ∞)) :
          G.edist v w ≤ (↑(2 * (f :: fs).length) : ℕ∞) :=
        hw.trans (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_succ fs.length))
      change freezeRun G label seed (freezeRound G label seed c₁ f critical batch cap)
        fs critical batch cap v =
        freezeRun G label seed (freezeRound G label seed c₂ g critical batch cap)
          gs critical batch cap v
      apply ih
      · intro w hw
        have around (x : V) (hx : G.edist w x ≤ 2) :
            G.edist v x ≤ (↑(2 * (f :: fs).length) : ℕ∞) := by
          have hDist := (G.edist_triangle (u := v) (v := w) (w := x)).trans (add_le_add hw hx)
          simpa [List.length_cons, Nat.mul_succ, Nat.cast_add] using hDist
        exact freezeRound_local G label seed c₁ c₂ f g critical batch cap w
          (fun x hx => hColor x (around x hx)) (fun x hx => hfg x (around x hx))
      · exact hRest.imp (fun _ _ h w hw => h w (narrow w hw))

/-- The two final events used in the local lemma both read only trials
within distance `2t + 2` of the center. -/
theorem freezeRun_neighborhood_local (seed : V → Option P)
    (trials₁ trials₂ : List (V → P)) (critical batch cap : ℕ) (v : V)
    (hTrials : List.Forall₂
      (fun f g => ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) + 2 → f w = g w)
      trials₁ trials₂) :
    uncoloredNear G (freezeRun G label seed seed trials₁ critical batch cap) v =
      uncoloredNear G (freezeRun G label seed seed trials₂ critical batch cap) v ∧
    saturatedNeighbors G label seed (freezeRun G label seed seed trials₁ critical batch cap) critical v =
      saturatedNeighbors G label seed (freezeRun G label seed seed trials₂ critical batch cap) critical v := by
  have hAgree (w : V) (hw : G.edist v w ≤ 2) :
      freezeRun G label seed seed trials₁ critical batch cap w =
        freezeRun G label seed seed trials₂ critical batch cap w := by
    apply freezeRun_local G label seed seed seed trials₁ trials₂ critical batch cap w
      (fun _ _ => rfl)
    refine hTrials.imp (fun _ _ h x hx => h x ?_)
    exact (G.edist_triangle (u := v) (v := w) (w := x)).trans
      ((add_le_add hw hx).trans_eq (add_comm _ _))
  refine ⟨?_, saturatedNeighbors_local G label seed _ _ critical v hAgree⟩
  ext w
  by_cases hw : G.edist v w ≤ 2
  · simp [uncoloredNear, hw, hAgree w hw]
  · simp [uncoloredNear, hw]

end MolloyReed.Sparsification
