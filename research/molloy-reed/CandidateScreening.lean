import RoundRetention

/-! Turning good first occurrences in a trial exposure order into screened
candidates for the Molloy–Reed retention estimate. -/

namespace MolloyReed.Sparsification

open SimpleGraph

section Repetitions

variable {V K L : Type*} [LinearOrder V]

/-- A vertex repeats a nonempty key already seen in the exposure order. -/
def earlierMatch (group : Finset V) (key : V → Option K) (v : V) : Prop :=
  ∃ w ∈ group, w < v ∧ ∃ k, key v = some k ∧ key w = some k

/-- A nonempty key at the vertex also occurs at a different vertex. -/
def otherMatch (group : Finset V) (key : V → Option K) (v : V) : Prop :=
  ∃ w ∈ group, w ≠ v ∧ ∃ k, key v = some k ∧ key w = some k

noncomputable def repeatCount (group : Finset V) (key : V → Option K) : ℕ :=
  open Classical in
  (group.filter (earlierMatch group key)).card

noncomputable def firstCandidates (group : Finset V) (good : V → Prop)
    (first : V → Option K) (second : V → Option L) : Finset V :=
  open Classical in
  group.filter fun v => good v ∧ ¬ earlierMatch group first v ∧ ¬ earlierMatch group second v

noncomputable def screenCandidates (group : Finset V) (good : V → Prop)
    (first : V → Option K) (second : V → Option L) : Finset V :=
  open Classical in
  (firstCandidates group good first second).filter fun v =>
    ¬ otherMatch group first v ∧ ¬ otherMatch group second v

private theorem card_le_without_matches_add_repeats (group selected : Finset V)
    (key : V → Option K) (subset : selected ⊆ group)
    (fresh : ∀ v ∈ selected, ¬ earlierMatch group key v) :
    selected.card ≤
      (open Classical in (selected.filter fun v => ¬ otherMatch group key v).card) +
        repeatCount group key := by
  classical
  let kept := selected.filter fun v => ¬ otherMatch group key v
  let removed := selected.filter (otherMatch group key)
  let repeats := group.filter (earlierMatch group key)
  have hFind (v : V) (hv : v ∈ removed) :
      ∃ w ∈ repeats, ∃ k, key v = some k ∧ key w = some k := by
    obtain ⟨hvS, w, hw, hne, k, hvKey, hwKey⟩ := Finset.mem_filter.mp hv
    have hLater : v < w := lt_of_le_of_ne
      (le_of_not_gt fun hBefore => fresh v hvS ⟨w, hw, hBefore, k, hvKey, hwKey⟩) hne.symm
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, v, subset hvS, hLater, k, hwKey, hvKey⟩,
      k, hvKey, hwKey⟩
  let witness (v : V) := if h : v ∈ removed then Classical.choose (hFind v h) else v
  have hWitness (v : V) (hv : v ∈ removed) :
      witness v ∈ repeats ∧ ∃ k, key v = some k ∧ key (witness v) = some k := by
    simpa only [witness, dif_pos hv] using (Classical.choose_spec (hFind v hv))
  have hCount : removed.card ≤ repeats.card := by
    apply Finset.card_le_card_of_injOn witness (fun v hv => (hWitness v hv).1)
    intro v hv w hw heq
    obtain ⟨a, hVa, hWa⟩ := (hWitness v hv).2
    obtain ⟨b, hWb, hWib⟩ := (hWitness w hw).2
    have hab : a = b := Option.some.inj (hWa.symm.trans ((congrArg key heq).trans hWib))
    subst b
    have hvS := (Finset.mem_filter.mp hv).1
    have hwS := (Finset.mem_filter.mp hw).1
    rcases lt_trichotomy v w with hlt | hEq | hgt
    · exact (fresh w hwS ⟨v, subset hvS, hlt, a, hWb, hVa⟩).elim
    · exact hEq
    · exact (fresh v hvS ⟨w, subset hwS, hgt, a, hVa, hWb⟩).elim
  have hPartition : removed.card + kept.card = selected.card :=
    Finset.card_filter_add_card_filter_not (otherMatch group key)
  change selected.card ≤ kept.card + repeats.card
  rw [← hPartition, Nat.add_comm removed.card]
  exact Nat.add_le_add_left hCount _

/-- A later repetition can invalidate at most one fresh candidate under
each key. Repetitions of the empty key are ignored. -/
theorem firstCandidates_card_le_screen_add_repeats (group : Finset V) (good : V → Prop)
    (first : V → Option K) (second : V → Option L) :
    (firstCandidates group good first second).card ≤
      (screenCandidates group good first second).card + repeatCount group first + repeatCount group second := by
  classical
  let initial := firstCandidates group good first second
  let afterFirst := initial.filter fun v => ¬ otherMatch group first v
  have hInitial : initial ⊆ group := Finset.filter_subset _ _
  have hf : initial.card ≤ afterFirst.card + repeatCount group first :=
    card_le_without_matches_add_repeats group initial first hInitial
      (fun _ hv => (Finset.mem_filter.mp hv).2.2.1)
  have hs := card_le_without_matches_add_repeats group afterFirst second
    ((Finset.filter_subset _ _).trans hInitial) (fun _ hv =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.2)
  have hSame : (afterFirst.filter fun v => ¬ otherMatch group second v) =
      screenCandidates group good first second := by
    ext v
    simp [afterFirst, screenCandidates, initial, and_assoc]
  rw [hSame] at hs
  change initial.card ≤ _
  omega

end Repetitions

section Graph

variable {V P : Type*} [Fintype V] [LinearOrder V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- The center targeted by a color that matches an incident edge. -/
noncomputable def trialTarget (v : V) (a : P) : Option V :=
  open Classical in
  if h : ∃ u, G.Adj u v ∧ a = label u v then some (Classical.choose h) else none

theorem trialTarget_eq_some_iff
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (v u : V) (a : P) :
    trialTarget G label v a = some u ↔ G.Adj u v ∧ a = label u v := by
  classical
  by_cases h : ∃ w, G.Adj w v ∧ a = label w v
  · have hChosen := Classical.choose_spec h
    rw [trialTarget, dif_pos h, Option.some.injEq]
    constructor
    · rintro rfl
      exact hChosen
    · rintro ⟨adj, color⟩
      by_contra hne
      exact uniqueLabel v _ u hChosen.1 adj hne (hChosen.2.symm.trans color)
  · simp only [trialTarget, dif_neg h, reduceCtorEq, false_iff]
    exact fun matchAt => h ⟨u, matchAt⟩

/-- A color acceptable before the other members of the group are exposed.
The fixed hits leave room for one more hit at the trial's target. -/
def goodTrialAfterFixed (seed c : V → Option P) (fixed : Finset V) (known : V → P)
    (critical knownBudget : ℕ) (v : V) : Prop :=
  c v = none ∧
    (∀ w, G.Adj v w → c w ≠ some (known v)) ∧
    (∀ w ∈ fixed, G.Adj v w → c w = none → known w ≠ known v) ∧
    ∀ u, trialTarget G label v (known v) = some u →
      (newRejects G label seed c u).card < critical ∧
        (trialHits G label c known u ∩ fixed).card < knownBudget

/-- Pruning repeated colors and targets gives candidates satisfying all the
conditions for the one-round retention bound. -/
theorem screened_screenCandidates (seed c : V → Option P) (fixed group : Finset V) (known : V → P)
    (critical knownBudget : ℕ)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v) :
    ScreenedCandidates G label seed c (fixed ∪ group)
      (screenCandidates group (goodTrialAfterFixed G label seed c fixed known critical knownBudget)
        (some ∘ known) (fun v => trialTarget G label v (known v))) known
      (fun v => trialTarget G label v (known v)) critical knownBudget := by
  classical
  let good := goodTrialAfterFixed G label seed c fixed known critical knownBudget
  let target (v : V) := trialTarget G label v (known v)
  let candidates := screenCandidates group good (some ∘ known) target
  have hData (v : V) (hv : v ∈ candidates) :
      v ∈ group ∧ good v ∧ ¬ otherMatch group (some ∘ known) v ∧ ¬ otherMatch group target v := by
    obtain ⟨hvFirst, hColor, hTarget⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvG, hvGood, _⟩ := Finset.mem_filter.mp hvFirst
    exact ⟨hvG, hvGood, hColor, hTarget⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v hv => Finset.mem_union_right _ (hData v hv).1
  · exact fun v hv => (hData v hv).2.1.1
  · exact fun v hv => (hData v hv).2.1.2.1
  · intro v hv w hw heq
    by_contra hne
    exact (hData v hv).2.2.1
      ⟨w, (hData w hw).1, (fun h => hne h.symm), known v, rfl, congrArg some heq.symm⟩
  · intro v hv w hw hAdj hNone
    rcases Finset.mem_union.mp hw with hwFixed | hwGroup
    · exact (hData v hv).2.1.2.2.1 w hwFixed hAdj hNone
    · intro heq
      exact (hData v hv).2.2.1 ⟨w, hwGroup, hAdj.ne.symm, known v, rfl, congrArg some heq⟩
  · intro v _ u hAdj hMatch
    exact (trialTarget_eq_some_iff G label uniqueLabel v u (known v)).mpr ⟨hAdj, hMatch⟩
  · intro v hv w hw u hV hW
    by_contra hne
    exact (hData v hv).2.2.2 ⟨w, (hData w hw).1, (fun h => hne h.symm), u, hV, hW⟩
  · intro v hv u hTarget
    obtain ⟨hSafe, hFixed⟩ := (hData v hv).2.1.2.2.2 u hTarget
    refine ⟨hSafe, ?_⟩
    have hSub : trialHits G label c known u ∩ (fixed ∪ group) ⊆
        (trialHits G label c known u ∩ fixed) ∪ {v} := by
      intro w hw
      obtain ⟨hit, member⟩ := Finset.mem_inter.mp hw
      rcases Finset.mem_union.mp member with fixedW | groupW
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hit, fixedW⟩)
      · obtain ⟨adj, _, color⟩ := Finset.mem_filter.mp hit
        have hwTarget : target w = some u :=
          (trialTarget_eq_some_iff G label uniqueLabel w u (known w)).mpr
            ⟨(G.mem_neighborFinset _ _).mp adj, color⟩
        have hEq : w = v := by
          by_contra hne
          exact (hData v hv).2.2.2 ⟨w, groupW, hne, u, hTarget, hwTarget⟩
        exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hEq)
    exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (by simpa using hFixed))

def earlierVertices (group : Finset V) (v : V) : Finset V :=
  group.filter fun w => w < v

/-- Centers whose cap or already exposed hits rule out one choice at the
next vertex. -/
def unsafeTargets (seed c : V → Option P) (fixed : Finset V) (known : V → P)
    (critical knownBudget : ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u => critical ≤ (newRejects G label seed c u).card ∨
    knownBudget ≤ (trialHits G label c known u ∩ fixed).card

/-- Exposed hits can rule out at most one center per exposed vertex. -/
theorem unsafeTargets_card_le (seed c : V → Option P) (fixed : Finset V) (known : V → P)
    (critical knownBudget : ℕ) (v : V) (positiveBudget : 0 < knownBudget)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v) :
    (unsafeTargets G label seed c fixed known critical knownBudget v).card ≤
      ((G.neighborFinset v).filter fun u => critical ≤ (newRejects G label seed c u).card).card +
      fixed.card := by
  classical
  let saturated := (G.neighborFinset v).filter fun u => critical ≤ (newRejects G label seed c u).card
  let full := (G.neighborFinset v).filter fun u => knownBudget ≤ (trialHits G label c known u ∩ fixed).card
  have hSub : unsafeTargets G label seed c fixed known critical knownBudget v ⊆ saturated ∪ full := by
    intro u hu
    obtain ⟨adj, hSat | hFull⟩ := Finset.mem_filter.mp hu
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨adj, hSat⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨adj, hFull⟩)
  have hPick (u : V) (hu : u ∈ full) : ∃ w ∈ fixed, G.Adj u w ∧ known w = label u w := by
    have hPos := positiveBudget.trans_le (Finset.mem_filter.mp hu).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hPos
    obtain ⟨hit, hFixed⟩ := Finset.mem_inter.mp hw
    obtain ⟨hAdj, _, hColor⟩ := Finset.mem_filter.mp hit
    exact ⟨w, hFixed, (G.mem_neighborFinset _ _).mp hAdj, hColor⟩
  let witness (u : V) := if h : u ∈ full then Classical.choose (hPick u h) else u
  have hWitness (u : V) (hu : u ∈ full) :
      witness u ∈ fixed ∧ G.Adj u (witness u) ∧ known (witness u) = label u (witness u) := by
    simpa only [witness, dif_pos hu] using (Classical.choose_spec (hPick u hu))
  have hCard : full.card ≤ fixed.card := by
    refine Finset.card_le_card_of_injOn witness (fun u hu => (hWitness u hu).1) ?_
    intro u hu w hw heq
    have hU := (hWitness u hu).2
    have hW := (hWitness w hw).2
    rw [← heq] at hW
    by_contra hne
    exact uniqueLabel (witness u) u w hU.1 hW.1 hne (hU.2.symm.trans hW.2)
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hCard _))

/-- Colors which repeat an earlier color or an earlier nonempty target. -/
noncomputable def repeatedChoices (group : Finset V) (known : V → P) (v : V) : Finset P :=
  let prior := earlierVertices group v
  prior.image known ∪
    (candidateTargets prior (fun w => trialTarget G label w (known w))).image fun u => label u v

theorem repeatedChoices_card_le (group : Finset V) (known : V → P) (v : V) :
    (repeatedChoices G label group known v).card ≤ 2 * (earlierVertices group v).card := by
  let prior := earlierVertices group v
  let centers := candidateTargets prior (fun w => trialTarget G label w (known w))
  change (prior.image known ∪ centers.image (fun u => label u v)).card ≤ 2 * prior.card
  have hCenters : centers.card ≤ prior.card :=
    candidateTargets_card_le prior (fun w => trialTarget G label w (known w))
  have hBound := (Finset.card_union_le (prior.image known) (centers.image (fun u => label u v))).trans
    (Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans hCenters))
  omega

theorem mem_repeatedChoices_of_earlierMatch (group : Finset V) (known : V → P) (v : V)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (repeated : earlierMatch group (some ∘ known) v ∨
      earlierMatch group (fun w => trialTarget G label w (known w)) v) :
    known v ∈ repeatedChoices G label group known v := by
  let prior := earlierVertices group v
  rcases repeated with ⟨w, hg, hlt, a, hV, hW⟩ | ⟨w, hg, hlt, u, hV, hW⟩
  · have heq : known w = known v := (Option.some.inj hW).trans (Option.some.inj hV).symm
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hg, hlt⟩, heq⟩)
  · have hColor := ((trialTarget_eq_some_iff G label uniqueLabel v u (known v)).mp hV).2
    have hCenter : u ∈ candidateTargets prior (fun w => trialTarget G label w (known w)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, Finset.mem_filter.mpr ⟨hg, hlt⟩, hW⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hCenter, hColor.symm⟩)

/-- Counting trials in the repetition palette bounds the losses under
both keys. -/
theorem repeatCounts_le_twice_repetitionTrials (group : Finset V) (known : V → P)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v) :
    repeatCount group (some ∘ known) +
      repeatCount group (fun w => trialTarget G label w (known w)) ≤
      2 * (group.filter fun v => known v ∈ repeatedChoices G label group known v).card := by
  classical
  let repeated := group.filter fun v => known v ∈ repeatedChoices G label group known v
  have hColor : repeatCount group (some ∘ known) ≤ repeated.card :=
    Finset.card_le_card fun v hv => by
      obtain ⟨hg, hRepeat⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hg, mem_repeatedChoices_of_earlierMatch G label group known v
        uniqueLabel (Or.inl hRepeat)⟩
  have hTarget : repeatCount group (fun w => trialTarget G label w (known w)) ≤ repeated.card :=
    Finset.card_le_card fun v hv => by
      obtain ⟨hg, hRepeat⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hg, mem_repeatedChoices_of_earlierMatch G label group known v
        uniqueLabel (Or.inr hRepeat)⟩
  change _ ≤ 2 * repeated.card
  omega

variable [Fintype P]

noncomputable def availablePalette (c : V → Option P) (v : V) : Finset P :=
  open Classical in
  Finset.univ.filter fun a => ∀ w, G.Adj v w → c w ≠ some a

omit [LinearOrder V] in
theorem availablePalette_card_eq (c : V → Option P) (v : V) :
    (availablePalette G c v).card = {a : P | ∀ w, G.Adj v w → c w ≠ some a}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp [availablePalette]

/-- The choices at a vertex determined by the fixed colors and the
earlier part of the group. -/
noncomputable def freshChoices (seed c : V → Option P) (fixed group : Finset V) (known : V → P)
    (critical knownBudget : ℕ) (v : V) : Finset P :=
  availablePalette G c v \ (((fixed.image known) ∪
    (unsafeTargets G label seed c fixed known critical knownBudget v).image (fun u => label u v)) ∪
      repeatedChoices G label group known v)

theorem availablePalette_card_le_fresh_add_forbidden (seed c : V → Option P) (fixed group : Finset V)
    (known : V → P) (critical knownBudget : ℕ) (v : V) :
    (availablePalette G c v).card ≤
      (freshChoices G label seed c fixed group known critical knownBudget v).card +
      fixed.card + (unsafeTargets G label seed c fixed known critical knownBudget v).card +
      2 * (earlierVertices group v).card := by
  let risky := unsafeTargets G label seed c fixed known critical knownBudget v
  let repeated := repeatedChoices G label group known v
  let forbid := (fixed.image known ∪ risky.image (fun u => label u v)) ∪ repeated
  have hForbid : forbid.card ≤ fixed.card + risky.card + repeated.card :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) _)
  have hRepeated : repeated.card ≤ 2 * (earlierVertices group v).card :=
    repeatedChoices_card_le G label group known v
  have hAvail : (availablePalette G c v).card ≤
      ((availablePalette G c v) \ forbid).card + forbid.card :=
    Finset.card_le_card_sdiff_add_card
  change (availablePalette G c v).card ≤
    ((availablePalette G c v) \ forbid).card + fixed.card + risky.card + _
  omega

/-- The reserve supplies a lower bound on the fresh choices, uniformly over
all colors revealed so far. -/
theorem freshChoices_card_ge_of_caps (seed c : V → Option P) (fixed group : Finset V)
    (known : V → P) (critical knownBudget : ℕ) (v : V) (lower reserve cap : ℕ)
    (positiveBudget : 0 < knownBudget)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (available : reserve ≤ {a : P | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (saturated : ((G.neighborFinset v).filter
      fun u => critical ≤ (newRejects G label seed c u).card).card ≤ cap)
    (slack : lower + 2 * fixed.card + cap + 2 * group.card ≤ reserve) :
    lower ≤ (freshChoices G label seed c fixed group known critical knownBudget v).card := by
  rw [← availablePalette_card_eq G c v] at available
  have hForbidden := availablePalette_card_le_fresh_add_forbidden G label seed c fixed group known
    critical knownBudget v
  have hUnsafe := unsafeTargets_card_le G label seed c fixed known critical knownBudget v
    positiveBudget uniqueLabel
  have hEarlier : (earlierVertices group v).card ≤ group.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

theorem mem_firstCandidates_of_mem_freshChoices (seed c : V → Option P) (fixed group : Finset V)
    (known : V → P) (critical knownBudget : ℕ) (v : V) (hg : v ∈ group) (hc : c v = none)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (fresh : known v ∈ freshChoices G label seed c fixed group known critical knownBudget v) :
    v ∈ firstCandidates group (goodTrialAfterFixed G label seed c fixed known critical knownBudget)
      (some ∘ known) (fun w => trialTarget G label w (known w)) := by
  classical
  obtain ⟨hAvail, hForbid⟩ := Finset.mem_sdiff.mp fresh
  have hRepeat : known v ∉ repeatedChoices G label group known v :=
    fun h => hForbid (Finset.mem_union_right _ h)
  have hFixed : known v ∉ fixed.image known :=
    fun h => hForbid (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hGood : goodTrialAfterFixed G label seed c fixed known critical knownBudget v := by
    refine ⟨hc, (Finset.mem_filter.mp hAvail).2, ?_, ?_⟩
    · intro w hw _ _ heq
      exact hFixed (Finset.mem_image.mpr ⟨w, hw, heq⟩)
    · intro u ht
      obtain ⟨hAdj, hColor⟩ := (trialTarget_eq_some_iff G label uniqueLabel v u (known v)).mp ht
      have hSafe : u ∉ unsafeTargets G label seed c fixed known critical knownBudget v :=
        fun hu => hForbid (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨u, hu, hColor.symm⟩)))
      refine ⟨lt_of_not_ge (fun h => hSafe ?_), lt_of_not_ge (fun h => hSafe ?_)⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hAdj.symm, Or.inl h⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hAdj.symm, Or.inr h⟩
  exact Finset.mem_filter.mpr ⟨hg, hGood,
    fun h => hRepeat (mem_repeatedChoices_of_earlierMatch G label group known v uniqueLabel (Or.inl h)),
    fun h => hRepeat (mem_repeatedChoices_of_earlierMatch G label group known v uniqueLabel (Or.inr h))⟩

omit [Fintype P] in
/-- Repetition tests read only the colors already exposed in the group. -/
theorem repeatedChoices_congr (group : Finset V) (known known' : V → P) (v : V)
    (agree : ∀ w ∈ earlierVertices group v, known w = known' w) :
    repeatedChoices G label group known v = repeatedChoices G label group known' v := by
  let prior := earlierVertices group v
  have hColors : prior.image known = prior.image known' := Finset.image_congr agree
  have hTargets : candidateTargets prior (fun w => trialTarget G label w (known w)) =
      candidateTargets prior (fun w => trialTarget G label w (known' w)) := by
    ext u
    simp only [candidateTargets, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨w, hw, ht⟩
    · exact ⟨w, hw, (congrArg (trialTarget G label w) (agree w hw)).symm.trans ht⟩
    · exact ⟨w, hw, (congrArg (trialTarget G label w) (agree w hw)).trans ht⟩
  change prior.image known ∪
      (candidateTargets prior (fun w => trialTarget G label w (known w))).image (fun u => label u v) =
    prior.image known' ∪
      (candidateTargets prior (fun w => trialTarget G label w (known' w))).image (fun u => label u v)
  rw [hColors, hTargets]

/-- The admissible choices are fixed before the vertex's trial is revealed. -/
theorem freshChoices_congr (seed c : V → Option P) (fixed group : Finset V)
    (known known' : V → P) (critical knownBudget : ℕ) (v : V)
    (agree : ∀ w ∈ fixed ∪ earlierVertices group v, known w = known' w) :
    freshChoices G label seed c fixed group known critical knownBudget v =
      freshChoices G label seed c fixed group known' critical knownBudget v := by
  have hFixed w (hw : w ∈ fixed) := agree w (Finset.mem_union_left _ hw)
  have hPrior w (hw : w ∈ earlierVertices group v) := agree w (Finset.mem_union_right _ hw)
  have hHits (u : V) : trialHits G label c known u ∩ fixed = trialHits G label c known' u ∩ fixed := by
    ext w
    by_cases hw : w ∈ fixed
    · simp [trialHits, hw, hFixed w hw]
    · simp [hw]
  have hRisky : unsafeTargets G label seed c fixed known critical knownBudget v =
      unsafeTargets G label seed c fixed known' critical knownBudget v := by
    ext u
    simp only [unsafeTargets, Finset.mem_filter, hHits]
  unfold freshChoices
  rw [Finset.image_congr hFixed, hRisky, repeatedChoices_congr G label group known known' v hPrior]

end Graph

section Exposure

open MeasureTheory ProbabilityTheory

variable {V P : Type*} [Fintype V] [LinearOrder V] [Fintype P] [Nonempty P]
variable [DecidableEq P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- A cylinder specifying the colors seen so far. -/
def exposedColors (past : Finset V) (known : V → P) : Set (V → P) :=
  {x | ∀ w ∈ past, x w = known w}

omit [LinearOrder V] [DecidableEq P] in
/-- The probability of a fresh trial landing in a fixed palette after an
exact prefix has been exposed. -/
theorem measureReal_exposed_inter_trial_mem (past : Finset V) (known : V → P)
    (v : V) (unseen : v ∉ past) (choices : Finset P) :
    (Occupancy.uniformRows V P).real (exposedColors past known ∩ {x | x v ∈ choices}) =
      (Occupancy.uniformRows V P).real (exposedColors past known) *
        ((choices.card : ℝ) / Fintype.card P) := by
  let m := Occupancy.uniformRows V P
  let law := (PMF.uniformOfFintype P).toMeasure
  let X (i : V) (x : V → P) := x i
  let A := exposedColors past known
  let B : Set (V → P) := {x | x v ∈ choices}
  have hX : iIndepFun X m := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hA : DependsOn (fun x => x ∈ A) (past : Set V) := by
    intro x y hxy
    apply propext
    exact ⟨fun h w hw => (hxy w hw).symm.trans (h w hw),
      fun h w hw => (hxy w hw).trans (h w hw)⟩
  have hB : DependsOn (fun x => x ∈ B) (({v} : Finset V) : Set V) := by
    intro x y hxy
    change (x v ∈ choices) = (y v ∈ choices)
    rw [hxy v (by simp)]
  have hInd : IndepSet A B m :=
    indepSet_of_dependsOn X hX (fun i => measurable_pi_apply i)
      past {v} (Finset.disjoint_singleton_right.mpr unseen) A B hA hB
  have hBMeasure : m.real B = (choices.card : ℝ) / Fintype.card P := by
    have hMap : m.map (fun x => x v) = law :=
      (measurePreserving_eval (fun _ : V => law) v).map_eq
    have hBSet : B = (fun (x : V → P) => x v) ⁻¹' (choices : Set P) := rfl
    rw [hBSet, Measure.real, ← Measure.map_apply (measurable_pi_apply v)
      (Set.to_countable (choices : Set P)).measurableSet, hMap]
    have hApply := PMF.toMeasure_uniformOfFintype_apply (s := (choices : Set P))
      (Set.to_countable (choices : Set P)).measurableSet
    change (law (choices : Set P)).toReal = _
    rw [hApply, ENNReal.toReal_div]
    simp
  have hMul : m.real (A ∩ B) = m.real A * m.real B := by
    simp only [Measure.real, hInd.measure_inter_eq_mul, ENNReal.toReal_mul]
  rw [hBMeasure] at hMul
  exact hMul

omit [LinearOrder V] [DecidableEq P] in
private theorem measureReal_exposed_inter_local_choices (past : Finset V) (known : V → P)
    (v : V) (unseen : v ∉ past) (choices : (V → P) → Finset P)
    (locality : ∀ x y, (∀ w ∈ past, x w = y w) → choices x = choices y) :
    (Occupancy.uniformRows V P).real (exposedColors past known ∩ {x | x v ∈ choices x}) =
      (Occupancy.uniformRows V P).real (exposedColors past known) *
        (((choices known).card : ℝ) / Fintype.card P) := by
  have hEvent : exposedColors past known ∩ {x | x v ∈ choices x} =
      exposedColors past known ∩ {x | x v ∈ choices known} := by
    ext x
    change (x ∈ exposedColors past known ∧ x v ∈ choices x) ↔
      (x ∈ exposedColors past known ∧ x v ∈ choices known)
    constructor <;> rintro ⟨hPast, hv⟩ <;> refine ⟨hPast, ?_⟩
    · rwa [← locality x known hPast]
    · rwa [locality x known hPast]
  rw [hEvent]
  exact measureReal_exposed_inter_trial_mem past known v unseen _

/-- The next trial has the fresh-palette probability after fixing the
initially exposed colors and all earlier vertices in its group. -/
theorem measureReal_exposed_inter_fresh (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)
    (seed c : V → Option P) (fixed group : Finset V) (known : V → P)
    (critical knownBudget : ℕ) (v : V) (unseen : v ∉ fixed) :
    (Occupancy.uniformRows V P).real
      (exposedColors (fixed ∪ earlierVertices group v) known ∩
        {x | x v ∈ freshChoices G label seed c fixed group x critical knownBudget v}) =
      (Occupancy.uniformRows V P).real (exposedColors (fixed ∪ earlierVertices group v) known) *
        (((freshChoices G label seed c fixed group known critical knownBudget v).card : ℝ) /
          Fintype.card P) := by
  let past := fixed ∪ earlierVertices group v
  have hNot : v ∉ past := by simp [past, earlierVertices, unseen]
  exact measureReal_exposed_inter_local_choices past known v hNot
    (fun x => freshChoices G label seed c fixed group x critical knownBudget v)
    (fun x y => freshChoices_congr G label seed c fixed group x y critical knownBudget v)

/-- Fixing the same prefix gives the exact probability of drawing from
the repetition palette. -/
theorem measureReal_exposed_inter_repeated (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)
    (fixed group : Finset V) (known : V → P) (v : V) (unseen : v ∉ fixed) :
    (Occupancy.uniformRows V P).real
      (exposedColors (fixed ∪ earlierVertices group v) known ∩
        {x | x v ∈ repeatedChoices G label group x v}) =
      (Occupancy.uniformRows V P).real (exposedColors (fixed ∪ earlierVertices group v) known) *
        (((repeatedChoices G label group known v).card : ℝ) / Fintype.card P) := by
  let past := fixed ∪ earlierVertices group v
  have hNot : v ∉ past := by simp [past, earlierVertices, unseen]
  exact measureReal_exposed_inter_local_choices past known v hNot
    (fun x => repeatedChoices G label group x v)
    (fun x y h => repeatedChoices_congr G label group x y v
      (fun w hw => h w (Finset.mem_union_right _ hw)))

end Exposure

open MeasureTheory in
/-- A lower bound on good trials minus later repetitions gives the
exponential one-round survival estimate for the whole waiting group. -/
theorem measureReal_all_group_remain_uncolored_le_of_fresh {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (label : V → V → Fin (d + 1))
    (seed c : V → Option (Fin (d + 1))) (fixed group : Finset V) (known : V → Fin (d + 1))
    (critical knownBudget batch m : ℕ)
    (uncolored : ∀ v ∈ group, c v = none)
    (budget : knownBudget + 10 ≤ batch + 1) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (enough : m + repeatCount group (some ∘ known) +
      repeatCount group (fun w => trialTarget G label w (known w)) ≤
        (group.filter fun v =>
          known v ∈ freshChoices G label seed c fixed group known critical knownBudget v).card) :
    (Occupancy.uniformRows V (Fin (d + 1))).real {x | ∀ v ∈ group,
      round G label seed c (fillTrials (fixed ∪ group) known x) critical batch v = none} ≤
      2 * (49 / 50 : ℝ) ^ m := by
  classical
  let target (v : V) := trialTarget G label v (known v)
  let good := goodTrialAfterFixed G label seed c fixed known critical knownBudget
  let initial := firstCandidates group good (some ∘ known) target
  let candidates := screenCandidates group good (some ∘ known) target
  have hFresh : (group.filter fun v => known v ∈
        freshChoices G label seed c fixed group known critical knownBudget v) ⊆ initial := by
    intro v hv
    obtain ⟨hg, ha⟩ := Finset.mem_filter.mp hv
    exact mem_firstCandidates_of_mem_freshChoices G label seed c fixed group known critical knownBudget
      v hg (uncolored v hg) uniqueLabel ha
  have hInitial : m + repeatCount group (some ∘ known) + repeatCount group target ≤ initial.card :=
    enough.trans (Finset.card_le_card hFresh)
  have hPrune : initial.card ≤ candidates.card + repeatCount group (some ∘ known) +
      repeatCount group target := firstCandidates_card_le_screen_add_repeats group good (some ∘ known) target
  have hm : m ≤ candidates.card := by omega
  have hCand : candidates ⊆ group := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hScreened : ScreenedCandidates G label seed c (fixed ∪ group) candidates known target
      critical knownBudget := screened_screenCandidates G label seed c fixed group known
        critical knownBudget uniqueLabel
  let μ := Occupancy.uniformRows V (Fin (d + 1))
  have hBound := measureReal_all_screened_remain_uncolored_le_geometric G d label seed c
    (fixed ∪ group) candidates known target critical knownBudget batch hScreened budget maxDegree uniqueLabel
  have hSub : {x | ∀ v ∈ group,
      round G label seed c (fillTrials (fixed ∪ group) known x) critical batch v = none} ⊆
    {x | ∀ v ∈ candidates,
      round G label seed c (fillTrials (fixed ∪ group) known x) critical batch v = none} :=
    fun _ h v hv => h v (hCand hv)
  refine ((measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans hBound).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by norm_num)

end MolloyReed.Sparsification
