import BSDUnconditionalSelmerCriterionVerification

/-! The direct limit of the registered finite dyadic Selmer classes agrees with
locally trivial cocycles valued in the geometric two-primary torsion. -/

namespace BSDDyadicSelmerLimit

open WeierstrassCurve NumberField BSDContinuousCohomology
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1 (pow_smul_eq_zero_of_le)

universe u v

variable {K : Type u} [Field K] [NumberField K] (W : Affine K)

abbrev Stage (n : ℕ) := Quotient (dyadicSelmerSetoid W n)

/-- Continuous locally trivial cocycles whose values are geometric primary points. -/
def primaryCocycles : AddSubgroup (Field.absoluteGaloisGroup K → W.galoisRepresentation) where
  carrier := {d | Continuous d ∧
    (∀ g, ∃ n : ℕ, (2^n : ℕ) • d g = 0) ∧
    (∀ g h, d (g*h) = d g + W.galoisRepresentation.ρ g (d h)) ∧
    ∀ v : BSDPlace K, ∃ b : W.galoisRepresentation, ∀ g : BSDLocalGroup v,
      d (BSDLocalMap v g) = W.galoisRepresentation.ρ (BSDLocalMap v g) b - b}
  zero_mem' := by
    refine ⟨continuous_const, fun _ => ⟨0, nsmul_zero _⟩, ?_, ?_⟩
    · intro g h
      simp
    · intro v
      exact ⟨0, fun g => by simp⟩
  add_mem' := by
    rintro a b ⟨ha, haT, haZ, haL⟩ ⟨hb, hbT, hbZ, hbL⟩
    refine ⟨ha.add hb, ?_, ?_, ?_⟩
    · intro g
      obtain ⟨m, hm⟩ := haT g
      obtain ⟨n, hn⟩ := hbT g
      refine ⟨max m n, ?_⟩
      simp only [Pi.add_apply, nsmul_add, pow_smul_eq_zero_of_le (le_max_left m n) hm,
        pow_smul_eq_zero_of_le (le_max_right m n) hn, add_zero]
    · intro g h
      simp only [Pi.add_apply, haZ g h, hbZ g h, map_add]
      abel
    · intro v
      obtain ⟨a', ha'⟩ := haL v
      obtain ⟨b', hb'⟩ := hbL v
      refine ⟨a'+b', fun g => ?_⟩
      simp only [Pi.add_apply, ha' g, hb' g, map_add]
      abel
  neg_mem' := by
    rintro a ⟨ha, haT, haZ, haL⟩
    refine ⟨ha.neg, ?_, ?_, ?_⟩
    · intro g
      obtain ⟨m, hm⟩ := haT g
      exact ⟨m, by simp only [Pi.neg_apply, smul_neg, hm, neg_zero]⟩
    · intro g h
      simp only [Pi.neg_apply, haZ g h, map_neg, neg_add_rev]
      abel
    · intro v
      obtain ⟨a', ha'⟩ := haL v
      refine ⟨-a', fun g => ?_⟩
      simp only [Pi.neg_apply, ha' g, map_neg]
      abel

abbrev PrimaryCocycle := primaryCocycles W

/-- Two primary cocycles represent the same class when their difference is
principal via a geometric point of two-power order. -/
def primarySetoid : Setoid (PrimaryCocycle W) where
  r d e := ∃ (x : W.galoisRepresentation) (n : ℕ), (2^n : ℕ) • x = 0 ∧
    ∀ g, d.val g - e.val g = W.galoisRepresentation.ρ g x - x
  iseqv := by
    constructor
    · intro d
      exact ⟨0, 0, nsmul_zero _, fun g => by simp⟩
    · intro d e
      rintro ⟨x, n, hn, hx⟩
      refine ⟨-x, n, by rw [smul_neg, hn, neg_zero], fun g => ?_⟩
      calc
        e.val g - d.val g = -(d.val g - e.val g) := by abel
        _ = W.galoisRepresentation.ρ g (-x) - (-x) := by rw [hx, map_neg]; abel
    · intro d e f
      rintro ⟨x, n, hn, hx⟩ ⟨y, m, hm, hy⟩
      have hxn := pow_smul_eq_zero_of_le (le_max_left n m) hn
      have hym := pow_smul_eq_zero_of_le (le_max_right n m) hm
      refine ⟨x+y, max n m, by rw [nsmul_add, hxn, hym, add_zero], fun g => ?_⟩
      calc
        d.val g - f.val g = (d.val g-e.val g)+(e.val g-f.val g) := by abel
        _ = W.galoisRepresentation.ρ g (x+y) - (x+y) := by rw [hx, hy, map_add]; abel

abbrev PrimaryClasses := Quotient (primarySetoid W)

private def raiseCocycle {n m : ℕ} (h : n ≤ m) (d : DyadicSelmerCocycle W n) :
    DyadicSelmerCocycle W m := by
  let f (g : Field.absoluteGaloisGroup K) := (d.val g).val
  have ht (g : Field.absoluteGaloisGroup K) : (2^m : ℕ) • f g = 0 :=
    pow_smul_eq_zero_of_le h (d.val g).property
  have hc : Continuous f := continuous_subtype_val.comp d.property.1
  exact ⟨fun g => ⟨f g, ht g⟩, hc.subtype_mk ht, d.property.2⟩

/-- The transition retains the same cocycle while enlarging the coefficient group. -/
def raise {n m : ℕ} (h : n ≤ m) : Stage W n → Stage W m :=
  Quotient.map (raiseCocycle W h) (by
    intro d e he
    obtain ⟨x, hx⟩ := he
    exact ⟨⟨x.val, pow_smul_eq_zero_of_le h x.property⟩, hx⟩)

theorem raise_refl (n : ℕ) (x : Stage W n) : raise W (le_refl n) x = x := by
  refine Quotient.inductionOn x ?_
  intro d
  congr 1

theorem raise_raise {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (x : Stage W n) :
    raise W h' (raise W h x) = raise W (h.trans h') x := by
  refine Quotient.inductionOn x ?_
  intro d
  rfl

private def primaryCocycleFromStage {n : ℕ} (d : DyadicSelmerCocycle W n) : PrimaryCocycle W :=
  ⟨fun g => (d.val g).val, continuous_subtype_val.comp d.property.1,
    fun g => ⟨n, (d.val g).property⟩, d.property.2⟩

/-- The canonical map from a finite Selmer stage to the primary classes. -/
def fromStage (n : ℕ) : Stage W n → PrimaryClasses W :=
  Quotient.map (primaryCocycleFromStage W) (by
    intro d e he
    obtain ⟨x, hx⟩ := he
    exact ⟨x.val, n, x.property, hx⟩)

theorem fromStage_raise {n m : ℕ} (h : n ≤ m) (x : Stage W n) :
    fromStage W m (raise W h x) = fromStage W n x := by
  refine Quotient.inductionOn x ?_
  intro d
  rfl

/-- Each primary cocycle has bounded exponent. The source is compact and the
geometric representation has the discrete topology, so its image is finite. -/
theorem bounded_primary_values (c : Field.absoluteGaloisGroup K → W.galoisRepresentation)
    (hc : Continuous c) (ht : ∀ g, ∃ n : ℕ, (2^n : ℕ) • c g = 0) :
    ∃ n : ℕ, ∀ g, (2^n : ℕ) • c g = 0 := by
  have : DiscreteTopology W.galoisRepresentation := ⟨rfl⟩
  have : CompactSpace (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have hfinite := (isCompact_range hc).finite_of_discrete
  have hExp (x : W.galoisRepresentation) (hx : x ∈ Set.range c) :
      ∃ n : ℕ, (2^n : ℕ) • x = 0 := by
    obtain ⟨g, rfl⟩ := hx
    exact ht g
  choose! depth hdepth using hExp
  obtain ⟨N, hN⟩ := (hfinite.image depth).bddAbove
  refine ⟨N, fun g => ?_⟩
  exact pow_smul_eq_zero_of_le (hN ⟨c g, ⟨g, rfl⟩, rfl⟩) (hdepth (c g) ⟨g, rfl⟩)

theorem exists_stage_rep (x : PrimaryClasses W) : ∃ n : ℕ, ∃ y : Stage W n, fromStage W n y = x := by
  refine Quotient.inductionOn x ?_
  intro c
  obtain ⟨n, hn⟩ := bounded_primary_values W c.val c.property.1 c.property.2.1
  let d : DyadicSelmerCocycle W n :=
    ⟨fun g => ⟨c.val g, hn g⟩, c.property.1.subtype_mk hn, c.property.2.2⟩
  exact ⟨n, Quotient.mk _ d, rfl⟩

/-- Two finite-stage classes have the same primary class precisely when they
become equal at some common finite stage. -/
theorem fromStage_eq_iff_eventually_eq {n m : ℕ} (x : Stage W n) (y : Stage W m) :
    fromStage W n x = fromStage W m y ↔
      ∃ (k : ℕ) (hn : n ≤ k) (hm : m ≤ k), raise W hn x = raise W hm y := by
  constructor
  · refine Quotient.inductionOn₂ x y ?_
    intro d e he
    obtain ⟨z, j, hj, hz⟩ := Quotient.exact he
    let k := max (max n m) j
    refine ⟨k, (le_max_left n m).trans (le_max_left _ _),
      (le_max_right n m).trans (le_max_left _ _), ?_⟩
    apply Quotient.sound
    exact ⟨⟨z, pow_smul_eq_zero_of_le (le_max_right _ _) hj⟩, hz⟩
  · rintro ⟨k, hn, hm, he⟩
    exact (fromStage_raise W hn x).symm.trans ((congrArg (fromStage W k) he).trans
      (fromStage_raise W hm y))

/-- The universal property of the direct limit of the finite Selmer stages,
recorded for maps of their underlying sets. -/
theorem existsUnique_lift {β : Type v} (f : ∀ n : ℕ, Stage W n → β)
    (hf : ∀ ⦃n m : ℕ⦄ (h : n ≤ m) (x : Stage W n), f m (raise W h x) = f n x) :
    ∃! g : PrimaryClasses W → β, ∀ (n : ℕ) (x : Stage W n), g (fromStage W n x) = f n x := by
  classical
  choose n y hy using exists_stage_rep W
  let g (z : PrimaryClasses W) := f (n z) (y z)
  refine ⟨g, ?_, ?_⟩
  · intro j x
    let z := fromStage W j x
    obtain ⟨k, hn, hj, he⟩ := (fromStage_eq_iff_eventually_eq W (y z) x).mp (hy z)
    change f (n z) (y z) = f j x
    exact (hf hn (y z)).symm.trans ((congrArg (f k) he).trans (hf hj x))
  · intro g' hg'
    funext z
    calc
      g' z = g' (fromStage W (n z) (y z)) := congrArg g' (hy z).symm
      _ = g z := hg' (n z) (y z)

/-- The subgroup of geometric points killed by some power of two. -/
def primaryPoints : AddSubgroup W.galoisRepresentation where
  carrier := {x | ∃ n : ℕ, (2^n : ℕ) • x = 0}
  zero_mem' := ⟨0, nsmul_zero _⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, by rw [nsmul_add, pow_smul_eq_zero_of_le (le_max_left m n) hm,
      pow_smul_eq_zero_of_le (le_max_right m n) hn, add_zero]⟩
  neg_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨m, by rw [smul_neg, hm, neg_zero]⟩

/-- Geometric two-primary points admit division by every power of two. -/
theorem primaryPoints_pow_surjective [W.IsElliptic] (n : ℕ) :
    Function.Surjective (fun y : primaryPoints W => (2^n : ℕ) • y) := by
  classical
  intro p
  have : (W⁄(AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs ((W.map (algebraMap K (AlgebraicClosure K))).IsElliptic)
  obtain ⟨y, hy⟩ := power_two_smul_surjective (W⁄(AlgebraicClosure K)) n p.val
  change (2^n : ℕ) • y = p.val at hy
  obtain ⟨m, hm⟩ := p.property
  have hk : (2^(m+n) : ℕ) • y = 0 := by
    rw [pow_add, mul_smul, hy]
    exact hm
  exact ⟨⟨y, m+n, hk⟩, Subtype.ext hy⟩

noncomputable def primaryCoboundary : primaryPoints W →+ PrimaryCocycle W where
  toFun x := by
    let d (g : Field.absoluteGaloisGroup K) := W.galoisRepresentation.ρ g x.val - x.val
    refine ⟨d, (elliptic_orbit_continuous W x.val).sub continuous_const, ?_, ?_, ?_⟩
    · intro g
      obtain ⟨n, hn⟩ := x.property
      refine ⟨n, ?_⟩
      dsimp [d]
      rw [nsmul_sub, ← map_nsmul, hn, map_zero, sub_zero]
    · intro g h
      have hcomp : W.galoisRepresentation.ρ (g*h) x.val =
          W.galoisRepresentation.ρ g (W.galoisRepresentation.ρ h x.val) := by
        exact DFunLike.congr_fun (map_mul W.galoisRepresentation.ρ g h) x.val
      dsimp [d]
      rw [hcomp, map_sub]
      abel
    · exact fun _ => ⟨x.val, fun _ => rfl⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    change W.galoisRepresentation.ρ g 0 - 0 = 0
    simp
  map_add' x y := by
    apply Subtype.ext
    funext g
    change W.galoisRepresentation.ρ g (x.val+y.val) - (x.val+y.val) =
      (W.galoisRepresentation.ρ g x.val - x.val) + (W.galoisRepresentation.ρ g y.val - y.val)
    rw [map_add]
    abel

@[simp] theorem primaryCoboundary_apply (x : primaryPoints W) (g : Field.absoluteGaloisGroup K) :
    (primaryCoboundary W x).val g = W.galoisRepresentation.ρ g x.val - x.val := rfl

abbrev PrimaryGroup := PrimaryCocycle W ⧸ (primaryCoboundary W).range

private theorem primarySetoid_iff_sub_mem (a b : PrimaryCocycle W) :
    (primarySetoid W).r a b ↔ a - b ∈ (primaryCoboundary W).range := by
  constructor
  · rintro ⟨x, n, hn, hx⟩
    refine ⟨⟨x, n, hn⟩, Subtype.ext (funext fun g => ?_)⟩
    exact (hx g).symm
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := x.property
    refine ⟨x.val, n, hn, fun g => ?_⟩
    exact (congrArg (fun c : PrimaryCocycle W => c.val g) hx).symm

/-- The cocycle-class direct limit carries the usual additive Selmer quotient. -/
noncomputable def primaryClassesEquivGroup : PrimaryClasses W ≃ PrimaryGroup W := by
  let f : PrimaryClasses W → PrimaryGroup W := Quotient.lift
    (QuotientAddGroup.mk' (primaryCoboundary W).range) (by
      intro a b h
      exact QuotientAddGroup.eq_iff_sub_mem.mpr ((primarySetoid_iff_sub_mem W a b).mp h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    apply Quotient.sound
    exact (primarySetoid_iff_sub_mem W a b).mpr (QuotientAddGroup.eq_iff_sub_mem.mp h)
  · intro x
    refine Quotient.inductionOn x ?_
    intro a
    exact ⟨Quotient.mk _ a, rfl⟩

noncomputable def toPrimaryGroup (n : ℕ) (x : Stage W n) : PrimaryGroup W :=
  primaryClassesEquivGroup W (fromStage W n x)

private theorem toPrimaryGroup_mk {n : ℕ} (d : DyadicSelmerCocycle W n) :
    toPrimaryGroup W n (Quotient.mk _ d) =
      QuotientAddGroup.mk' (primaryCoboundary W).range (primaryCocycleFromStage W d) := rfl

/-- Every finite Selmer stage maps into the corresponding layer of the primary group. -/
theorem toPrimaryGroup_killed (n : ℕ) (x : Stage W n) : (2^n : ℕ) • toPrimaryGroup W n x = 0 := by
  refine Quotient.inductionOn x ?_
  intro d
  have h : (2^n : ℕ) • primaryCocycleFromStage W d = 0 :=
    Subtype.ext (funext fun g => (d.val g).property)
  rw [toPrimaryGroup_mk, ← map_nsmul, h, map_zero]

/-- If a primary class is killed by `2^n`, division of its principal cocycle
in geometric points produces a representative at the finite level `n`. -/
theorem exists_stage_rep_of_killed [W.IsElliptic] (n : ℕ) (x : PrimaryGroup W) (hx : (2^n : ℕ) • x = 0) :
    ∃ y : Stage W n, toPrimaryGroup W n y = x := by
  classical
  revert hx
  refine Quotient.inductionOn x ?_
  intro c hc
  let q := QuotientAddGroup.mk' (primaryCoboundary W).range
  change (2^n : ℕ) • q c = 0 at hc
  have hmem : (2^n : ℕ) • c ∈ (primaryCoboundary W).range :=
    (QuotientAddGroup.eq_zero_iff _).mp ((map_nsmul q (2^n) c).trans hc)
  obtain ⟨p, hp⟩ := hmem
  obtain ⟨y', hy⟩ := primaryPoints_pow_surjective W n p
  change (2^n : ℕ) • y' = p at hy
  let d := c - primaryCoboundary W y'
  have hkill : (2^n : ℕ) • d = 0 := by
    dsimp only [d]
    rw [nsmul_sub, ← map_nsmul, hy, hp, sub_self]
  have hpoint (g : Field.absoluteGaloisGroup K) : (2^n : ℕ) • d.val g = 0 :=
    congrArg (fun z : PrimaryCocycle W => z.val g) hkill
  let d₀ : DyadicSelmerCocycle W n :=
    ⟨fun g => ⟨d.val g, hpoint g⟩, d.property.1.subtype_mk hpoint, d.property.2.2⟩
  refine ⟨Quotient.mk _ d₀, ?_⟩
  rw [toPrimaryGroup_mk]
  change q d = q c
  have hzero : q (primaryCoboundary W y') = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨y', rfl⟩
  dsimp only [d]
  rw [map_sub, hzero, sub_zero]

theorem range_stage_eq_torsion_layer [W.IsElliptic] (n : ℕ) : Set.range (toPrimaryGroup W n) =
    {x : PrimaryGroup W | (2^n : ℕ) • x = 0} := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ toPrimaryGroup_killed W n y,
    fun hx => exists_stage_rep_of_killed W n x hx⟩

noncomputable abbrev LevelCocycles (n : ℕ) :=
  (nsmulAddMonoidHom (2^n : ℕ) : PrimaryCocycle W →+ PrimaryCocycle W).ker

noncomputable abbrev LevelPoints (n : ℕ) :=
  (nsmulAddMonoidHom (2^n : ℕ) : primaryPoints W →+ primaryPoints W).ker

noncomputable def levelCoboundary (n : ℕ) : LevelPoints W n →+ LevelCocycles W n :=
  ((primaryCoboundary W).comp (LevelPoints W n).subtype).codRestrict
    (LevelCocycles W n) (fun p => by
      change (2^n : ℕ) • primaryCoboundary W p.val = 0
      rw [← map_nsmul, show (2^n : ℕ) • p.val = 0 from p.property, map_zero])

abbrev StageGroup (n : ℕ) := LevelCocycles W n ⧸ (levelCoboundary W n).range

private def finiteCocycleEquiv (n : ℕ) : DyadicSelmerCocycle W n ≃ LevelCocycles W n where
  toFun d := ⟨primaryCocycleFromStage W d, Subtype.ext (funext fun g => (d.val g).property)⟩
  invFun d := by
    have h (g : Field.absoluteGaloisGroup K) : (2^n : ℕ) • d.val.val g = 0 :=
      congrArg (fun c : PrimaryCocycle W => c.val g) d.property
    exact ⟨fun g => ⟨d.val.val g, h g⟩, d.val.property.1.subtype_mk h, d.val.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finiteRelation_iff_sub_mem (n : ℕ) (d e : DyadicSelmerCocycle W n) :
    (dyadicSelmerSetoid W n).r d e ↔
      finiteCocycleEquiv W n d - finiteCocycleEquiv W n e ∈ (levelCoboundary W n).range := by
  constructor
  · rintro ⟨p, hp⟩
    let p' : primaryPoints W := ⟨p.val, n, p.property⟩
    let p₀ : LevelPoints W n := ⟨p', Subtype.ext p.property⟩
    refine ⟨p₀, Subtype.ext (Subtype.ext (funext fun g => ?_))⟩
    exact (hp g).symm
  · rintro ⟨p, hp⟩
    have hkill : (2^n : ℕ) • p.val.val = 0 := congrArg Subtype.val p.property
    refine ⟨⟨p.val.val, hkill⟩, fun g => ?_⟩
    exact (congrArg (fun c : LevelCocycles W n => c.val.val g) hp).symm

/-- The registered finite Selmer quotient is the quotient of the additive
finite-coefficient cocycles by their finite-coefficient coboundaries. -/
noncomputable def stageEquivGroup (n : ℕ) : Stage W n ≃ StageGroup W n := by
  let e := finiteCocycleEquiv W n
  let f : Stage W n → StageGroup W n := Quotient.lift
    (fun d => QuotientAddGroup.mk' (levelCoboundary W n).range (e d)) (by
      intro d d' h
      exact QuotientAddGroup.eq_iff_sub_mem.mpr ((finiteRelation_iff_sub_mem W n d d').mp h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro d d' hd
    apply Quotient.sound
    exact (finiteRelation_iff_sub_mem W n d d').mpr (QuotientAddGroup.eq_iff_sub_mem.mp hd)
  · intro a
    refine Quotient.inductionOn a ?_
    intro d
    refine ⟨Quotient.mk _ (e.symm d), ?_⟩
    change QuotientAddGroup.mk' (levelCoboundary W n).range (e (e.symm d)) = Quotient.mk _ d
    rw [Equiv.apply_symm_apply]
    rfl

/-- Inclusion of a finite Selmer stage into the primary group is additive. -/
noncomputable def stageGroupToPrimary (n : ℕ) : StageGroup W n →+ PrimaryGroup W :=
  QuotientAddGroup.lift (levelCoboundary W n).range
    ((QuotientAddGroup.mk' (primaryCoboundary W).range).comp (LevelCocycles W n).subtype)
    (by
      rintro _ ⟨x, rfl⟩
      change QuotientAddGroup.mk' (primaryCoboundary W).range (primaryCoboundary W x.val) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x.val, rfl⟩)

theorem stageGroupToPrimary_eq (n : ℕ) (x : Stage W n) :
    stageGroupToPrimary W n (stageEquivGroup W n x) = toPrimaryGroup W n x := by
  refine Quotient.inductionOn x ?_
  intro d
  rfl

/-- Galois-fixed primary points, which are the rational primary torsion. -/
def fixedPrimary : AddSubgroup (primaryPoints W) where
  carrier := {x | ∀ g : Field.absoluteGaloisGroup K, W.galoisRepresentation.ρ g x.val = x.val}
  zero_mem' := fun g => map_zero _
  add_mem' := fun ha hb g => by
    change W.galoisRepresentation.ρ g (_ + _) = _ + _
    rw [map_add, ha g, hb g]
  neg_mem' := fun ha g => by
    change W.galoisRepresentation.ρ g (-_) = -_
    rw [map_neg, ha g]

private theorem primaryCoboundary_eq_zero_iff (x : primaryPoints W) :
    primaryCoboundary W x = 0 ↔ x ∈ fixedPrimary W := by
  constructor
  · intro h g
    exact sub_eq_zero.mp (congrArg (fun d : PrimaryCocycle W => d.val g) h)
  · intro h
    apply Subtype.ext
    funext g
    exact sub_eq_zero.mpr (h g)

variable [W.IsElliptic]

private noncomputable def divideFixedPrimary (n : ℕ) (x : fixedPrimary W) : primaryPoints W :=
  (primaryPoints_pow_surjective W n x.val).choose

private theorem divideFixedPrimary_spec (n : ℕ) (x : fixedPrimary W) :
    (2^n : ℕ) • divideFixedPrimary W n x = x.val :=
  (primaryPoints_pow_surjective W n x.val).choose_spec

private noncomputable def cocycleFromFixed (n : ℕ) (x : fixedPrimary W) : LevelCocycles W n :=
  ⟨primaryCoboundary W (divideFixedPrimary W n x), by
    change (2^n : ℕ) • primaryCoboundary W (divideFixedPrimary W n x) = 0
    rw [← map_nsmul, divideFixedPrimary_spec]
    exact (primaryCoboundary_eq_zero_iff W x.val).mpr x.property⟩

/-- A rational primary torsion point gives a finite Selmer class that becomes
principal in the primary group. -/
noncomputable def fixedPrimaryToStageKernel (n : ℕ) (x : fixedPrimary W) :
    (stageGroupToPrimary W n).ker := by
  refine ⟨QuotientAddGroup.mk' (levelCoboundary W n).range (cocycleFromFixed W n x), ?_⟩
  change QuotientAddGroup.mk' (primaryCoboundary W).range
    (primaryCoboundary W (divideFixedPrimary W n x)) = 0
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨divideFixedPrimary W n x, rfl⟩

/-- The entire kernel of a finite stage's map to the primary group comes
from rational primary torsion. -/
theorem fixedPrimaryToStageKernel_surjective (n : ℕ) :
    Function.Surjective (fixedPrimaryToStageKernel W n) := by
  rintro ⟨x, hx⟩
  revert hx
  refine Quotient.inductionOn x ?_
  intro c hc
  change QuotientAddGroup.mk' (primaryCoboundary W).range c.val = 0 at hc
  obtain ⟨p, hp⟩ := (QuotientAddGroup.eq_zero_iff _).mp hc
  have hfix : (2^n : ℕ) • p ∈ fixedPrimary W := by
    apply (primaryCoboundary_eq_zero_iff W _).mp
    rw [map_nsmul, hp]
    exact c.property
  let t : fixedPrimary W := ⟨(2^n : ℕ) • p, hfix⟩
  refine ⟨t, Subtype.ext ?_⟩
  change QuotientAddGroup.mk' (levelCoboundary W n).range (cocycleFromFixed W n t) =
    QuotientAddGroup.mk' (levelCoboundary W n).range c
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  let w : LevelPoints W n := ⟨divideFixedPrimary W n t - p, by
    change (2^n : ℕ) • (divideFixedPrimary W n t - p) = 0
    rw [nsmul_sub, divideFixedPrimary_spec]
    exact sub_self _⟩
  refine ⟨w, Subtype.ext ?_⟩
  change primaryCoboundary W (divideFixedPrimary W n t - p) =
    primaryCoboundary W (divideFixedPrimary W n t) - c.val
  rw [map_sub, hp]

/-- The finite-level kernels have a uniform cardinality bound, given by the
size of the rational primary torsion. -/
theorem card_stageKernel_le_fixedPrimary (n : ℕ) [Finite (fixedPrimary W)] :
    Nat.card (stageGroupToPrimary W n).ker ≤ Nat.card (fixedPrimary W) :=
  Nat.card_le_card_of_surjective (fixedPrimaryToStageKernel W n)
    (fixedPrimaryToStageKernel_surjective W n)

noncomputable abbrev PrimaryLayer (n : ℕ) :=
  (nsmulAddMonoidHom (2^n : ℕ) : PrimaryGroup W →+ PrimaryGroup W).ker

/-- The additive map from the finite Selmer stage onto the primary torsion layer. -/
noncomputable def stageGroupToLayer (n : ℕ) : StageGroup W n →+ PrimaryLayer W n :=
  (stageGroupToPrimary W n).codRestrict (PrimaryLayer W n) (fun c => by
    have h := toPrimaryGroup_killed W n ((stageEquivGroup W n).symm c)
    rw [← stageGroupToPrimary_eq, Equiv.apply_symm_apply] at h
    exact h)

theorem stageGroupToLayer_surjective (n : ℕ) : Function.Surjective (stageGroupToLayer W n) := by
  intro x
  obtain ⟨y, hy⟩ := exists_stage_rep_of_killed W n x.val x.property
  refine ⟨stageEquivGroup W n y, Subtype.ext ?_⟩
  exact (stageGroupToPrimary_eq W n y).trans hy

theorem finite_primaryLayer (n : ℕ) : Finite (PrimaryLayer W n) := by
  have : Finite (Stage W n) := finite_registered_dyadic_selmer W n
  have : Finite (StageGroup W n) := Finite.of_equiv _ (stageEquivGroup W n)
  exact Finite.of_surjective _ (stageGroupToLayer_surjective W n)

/-- The finite-level Selmer count is the primary layer size times the size
of the kernel from rational primary torsion. -/
theorem card_stage_eq_card_layer_mul_kernel (n : ℕ) : Nat.card (Stage W n) =
    Nat.card (PrimaryLayer W n) * Nat.card (stageGroupToPrimary W n).ker := by
  let f := stageGroupToLayer W n
  have heq : f.ker = (stageGroupToPrimary W n).ker := by
    ext x
    change f x = 0 ↔ stageGroupToPrimary W n x = 0
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [Nat.card_congr (stageEquivGroup W n),
    f.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f
      (stageGroupToLayer_surjective W n)).toEquiv, heq]

end BSDDyadicSelmerLimit

#print axioms BSDDyadicSelmerLimit.exists_stage_rep
#print axioms BSDDyadicSelmerLimit.fromStage_eq_iff_eventually_eq
#print axioms BSDDyadicSelmerLimit.existsUnique_lift

#print axioms BSDDyadicSelmerLimit.primaryClassesEquivGroup

#print axioms BSDDyadicSelmerLimit.range_stage_eq_torsion_layer

#print axioms BSDDyadicSelmerLimit.stageGroupToPrimary_eq

#print axioms BSDDyadicSelmerLimit.card_stageKernel_le_fixedPrimary

#print axioms BSDDyadicSelmerLimit.card_stage_eq_card_layer_mul_kernel
