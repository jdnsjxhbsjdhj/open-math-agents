import OMAStatements.S_arxiv_2512_11514
import Mathlib

section

open OMA.S_arxiv_2512_11514

instance (p m : ℕ) [Fact p.Prime] : NeZero (p ^ m) :=
  ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩

private lemma redProj_eq_iff_dvd {p : ℕ} [Fact p.Prime] {m : ℕ} (a b : ℤ_[p]) :
    PadicInt.toZModPow m a = PadicInt.toZModPow m b ↔ (p : ℤ_[p]) ^ m ∣ a - b := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private lemma norm_sub_le_of_redProj_eq {p n m : ℕ} [Fact p.Prime] {w z : primVec p n}
    (h : redProj p n m w = redProj p n m z) (i : Fin n) :
    ‖w.1 i - z.1 i‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  rcases (pow_dvd_pow _ m.le_succ).trans
    ((redProj_eq_iff_dvd (w.1 i) (z.1 i)).1 (congrArg (·.1 i) h)) with ⟨q, hq⟩
  rw [hq, norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q)

private lemma toZModPow_eq_of_norm_sub_le {p : ℕ} [Fact p.Prime] {m : ℕ} {a b : ℤ_[p]}
    (h : ‖a - b‖ ≤ (p : ℝ) ^ (-(m : ℤ))) :
    PadicInt.toZModPow m a = PadicInt.toZModPow m b :=
  (redProj_eq_iff_dvd a b).2 (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).1 h))

private lemma continuous_toZModPow (p m : ℕ) [Fact p.Prime] :
    @Continuous ℤ_[p] (ZMod (p ^ m)) _ ⊥ (PadicInt.toZModPow m) := by
  rw [continuous_def]
  intro s _
  rw [Metric.isOpen_iff]
  intro z hz
  refine ⟨(p : ℝ) ^ (-(m : ℤ)), zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _, fun w hw => ?_⟩
  have hlt : ‖w - z‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := (Metric.mem_ball.mp hw).le |> fun h => by
    rwa [dist_eq_norm] at h
  change PadicInt.toZModPow m w ∈ s
  rw [toZModPow_eq_of_norm_sub_le hlt]
  exact hz

private lemma primVec_compactSpace (p n : ℕ) [Fact p.Prime] :
    CompactSpace (primVec p n) := by
  have hclosed : IsClosed { x : Fin n → ℤ_[p] | ∃ i : Fin n, PadicInt.toZModPow 1 (x i) ≠ 0 } := by
    have : { x : Fin n → ℤ_[p] | ∃ i : Fin n, PadicInt.toZModPow 1 (x i) ≠ 0 } =
        ⋃ i : Fin n, (fun x : Fin n → ℤ_[p] => PadicInt.toZModPow 1 (x i)) ⁻¹' {0}ᶜ := by
      ext x; simp
    rw [this]
    apply isClosed_iUnion_of_finite
    intro i
    have hcont : @Continuous (Fin n → ℤ_[p]) (ZMod (p ^ 1)) _ ⊥
        (fun x => PadicInt.toZModPow 1 (x i)) :=
      (continuous_toZModPow p 1).comp (continuous_apply i)
    exact (isClosed_discrete ({0}ᶜ : Set (ZMod (p ^ 1)))).preimage hcont
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

private lemma redProj_continuous (p n k : ℕ) [Fact p.Prime] :
    @Continuous (primVec p n) (primVecMod p n k) _ ⊥ (redProj p n k) := by
  rw [continuous_def]
  intro s _
  have hopen_pt : ∀ y : primVecMod p n k, IsOpen (redProj p n k ⁻¹' {y}) := by
    intro y
    rw [Metric.isOpen_iff]
    intro z hz
    have hred : redProj p n k z = y := hz
    refine ⟨(p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _, fun w hw => ?_⟩
    change redProj p n k w = y
    rw [← hred]
    apply Subtype.ext; funext i
    have hdist : ‖w.1 i - z.1 i‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      have hpos : (0 : ℝ) < (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
      have := (dist_pi_lt_iff hpos).mp (Metric.mem_ball.mp hw) i
      exact (by rwa [dist_eq_norm] at this : ‖w.1 i - z.1 i‖ < _).le
    exact toZModPow_eq_of_norm_sub_le hdist
  have : redProj p n k ⁻¹' s = ⋃ y ∈ s, redProj p n k ⁻¹' {y} := by ext z; simp
  rw [this]
  exact isOpen_biUnion fun y _ => hopen_pt y

private lemma padicBall_compact_open (p n : ℕ) [Fact p.Prime] (k : ℕ) (x : primVecMod p n k) :
    IsCompact (padicBall p n k x) ∧ IsOpen (padicBall p n k x) := by
  have := primVec_compactSpace p n
  have hcont := redProj_continuous p n k
  have hopen_set : ∀ s : Set (primVecMod p n k), IsOpen (redProj p n k ⁻¹' s) :=
    fun s => (@continuous_def (primVec p n) (primVecMod p n k) _ ⊥ (redProj p n k)).mp hcont s trivial
  have hopen : IsOpen (padicBall p n k x) := hopen_set {x}
  have hclosed : IsClosed (padicBall p n k x) := by
    rw [← isOpen_compl_iff]
    exact hopen_set {x}ᶜ
  exact ⟨hclosed.isCompact, hopen⟩

private lemma redStep_comp_redProj (p n k : ℕ) [Fact p.Prime] (z : primVec p n) :
    redStep p n k (redProj p n (k + 1) z) = redProj p n k z := by
  apply Subtype.ext; funext i
  exact congrArg (fun f : ℤ_[p] →+* ZMod (p ^ (k + 1)) => f (z.1 i))
    (PadicInt.zmod_cast_comp_toZModPow (k + 1) (k + 2) (Nat.le_succ (k + 1)))

private lemma redProj_eq_of_le (p n : ℕ) [Fact p.Prime] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {w z : primVec p n} (h : redProj p n k₂ w = redProj p n k₂ z) :
    redProj p n k₁ w = redProj p n k₁ z :=
  Subtype.ext <| funext fun i => (redProj_eq_iff_dvd (w.1 i) (z.1 i)).2 <|
    (pow_dvd_pow _ (by omega)).trans <| (redProj_eq_iff_dvd (w.1 i) (z.1 i)).1 (congrArg (·.1 i) h)

private lemma redProj_surj (p n k : ℕ) [Fact p.Prime] :
    Function.Surjective (redProj p n k) := by
  intro x
  let lift : Fin n → ℤ_[p] := fun i => ((x.1 i).val : ℤ_[p])
  have hcoord : ∀ i : Fin n, PadicInt.toZModPow (k + 1) (lift i) = x.1 i := by
    intro i; dsimp [lift]; rw [map_natCast, ZMod.natCast_zmod_val]
  have hprim : ∃ i : Fin n, PadicInt.toZModPow 1 (lift i) ≠ 0 := by
    rcases x.2 with ⟨i, hi⟩
    exact ⟨i, by rwa [← PadicInt.cast_toZModPow 1 (k + 1) (by omega), hcoord i]⟩
  exact ⟨⟨lift, hprim⟩, Subtype.ext (funext hcoord)⟩

private lemma redProj_glAct (p n k : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (z : primVec p n) :
    redProj p n k (glActVec p n g z) = glActMod p n k g (redProj p n k z) := by
  apply Subtype.ext; funext i
  change PadicInt.toZModPow (k + 1) (∑ j : Fin n, (g.1.map (Int.castRingHom ℤ_[p])) i j * z.1 j) =
    ∑ j : Fin n, (g.1.map (Int.castRingHom (ZMod (p ^ (k + 1))))) i j * PadicInt.toZModPow (k + 1) (z.1 j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  simp [map_intCast]

private lemma mulVec_inv {R : Type} [CommRing R] {n : ℕ} {a b : Matrix (Fin n) (Fin n) ℤ}
    (h : a * b = 1) (v : Fin n → R) :
    (a.map (Int.castRingHom R)).mulVec ((b.map (Int.castRingHom R)).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h]
  simp [Matrix.map_one]

private lemma image_glAct_padicBall (p n k : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (x : primVecMod p n k) :
    glActVec p n g⁻¹ '' padicBall p n k x = padicBall p n k (glActMod p n k g⁻¹ x) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change redProj p n k (glActVec p n g⁻¹ w) = glActMod p n k g⁻¹ x
    rw [redProj_glAct, show redProj p n k w = x from hw]
  · intro hz
    refine ⟨glActVec p n g z, ?_, Subtype.ext (mulVec_inv (Units.inv_mul g) z.1)⟩
    change redProj p n k (glActVec p n g z) = x
    rw [redProj_glAct, show redProj p n k z = glActMod p n k g⁻¹ x from hz]
    exact Subtype.ext (mulVec_inv (Units.mul_inv g) x.1)

private lemma exists_level_of_compact_open {p n : ℕ} [Fact p.Prime]
    {U : Set (primVec p n)} (hU_comp : IsCompact U) (hU_open : IsOpen U) :
    ∃ k : ℕ, ∀ z ∈ U, padicBall p n k (redProj p n k z) ⊆ U := by
  have hloc : ∀ z ∈ U, ∃ kz : ℕ, padicBall p n kz (redProj p n kz z) ⊆ U := by
    intro z hz
    rcases (Metric.isOpen_iff.mp hU_open) z hz with ⟨ε, hε, hball⟩
    rcases PadicInt.exists_pow_neg_lt p hε with ⟨m, hm⟩
    refine ⟨m, fun w hw => hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hε]
    exact fun i => (dist_eq_norm _ _).trans_lt ((norm_sub_le_of_redProj_eq hw i).trans_lt hm)
  choose kz hkz using fun z : U => hloc z.1 z.2
  rcases hU_comp.elim_finite_subcover
    (fun z : U => padicBall p n (kz z) (redProj p n (kz z) z.1))
    (fun z => (padicBall_compact_open p n (kz z) _).2)
    (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, rfl⟩) with ⟨t, ht⟩
  refine ⟨t.sup kz, fun z hz w hw => ?_⟩
  rcases Set.mem_iUnion₂.mp (ht hz) with ⟨z₀, hz₀t, hzz₀⟩
  exact hkz z₀ ((redProj_eq_of_le p n (Finset.le_sup hz₀t) hw).trans hzz₀)

private lemma dist_biUnion_finset {p n : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A]
    (μ : distSpace p n A) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (B : ι → Set (primVec p n))
    (hB : ∀ i, IsCompact (B i) ∧ IsOpen (B i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {U : Set (primVec p n)}
    (hUeq : U = ⋃ i ∈ s, B i) (hU : IsCompact U ∧ IsOpen U) :
    μ.1 ⟨U, hU⟩ = ∑ i ∈ s, μ.1 ⟨B i, hB i⟩ := by
  subst hUeq
  induction s using Finset.induction_on with
  | empty =>
    have heq : (⟨⋃ i ∈ (∅ : Finset ι), B i, hU⟩ : { S // IsCompact S ∧ IsOpen S }) =
        ⟨∅, ⟨isCompact_empty, isOpen_empty⟩⟩ := Subtype.ext (by simp)
    rw [heq, μ.2.1, Finset.sum_empty]
  | @insert a s ha ih =>
    have hS : IsCompact (⋃ i ∈ s, B i) ∧ IsOpen (⋃ i ∈ s, B i) :=
      ⟨s.isCompact_biUnion fun i _ => (hB i).1, isOpen_biUnion fun i _ => (hB i).2⟩
    have hdisj_a : Disjoint (B a) (⋃ i ∈ s, B i) :=
      Set.disjoint_iUnion₂_right.2 fun i hi => hdisj a i fun h => ha (h ▸ hi)
    have hUeq : (⟨⋃ i ∈ insert a s, B i, hU⟩ : { S // IsCompact S ∧ IsOpen S }) =
        ⟨B a ∪ ⋃ i ∈ s, B i, ⟨(hB a).1.union hS.1, (hB a).2.union hS.2⟩⟩ :=
      Subtype.ext (by simp)
    rw [hUeq, μ.2.2 ⟨B a, hB a⟩ ⟨⋃ i ∈ s, B i, hS⟩ _ hdisj_a, ih hS, Finset.sum_insert ha]

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_11514.main := by
  intro p n _ A _
  classical
  have hball := padicBall_compact_open p n
  have hdisj : ∀ k (x y : primVecMod p n k), x ≠ y →
      Disjoint (padicBall p n k x) (padicBall p n k y) :=
    fun k x y h => Set.disjoint_left.2 fun z h1 h2 => h (h1.symm.trans h2)
  let _ := distSpaceAddCommGroup p n A
  let _ := invLimDistAddCommGroup p n A
  let toLim : distSpace p n A →ₙ+ invLimDist p n A :=
    { toFun := fun μ =>
        ⟨fun k x => μ.1 ⟨padicBall p n k x, hball k x⟩,
         fun k => by
           funext x
           refine (dist_biUnion_finset μ _ _ (hball (k + 1)) (hdisj _) ?_ (hball k x)).symm
           ext z
           simp only [padicBall, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
             Finset.mem_filter, Finset.mem_univ, true_and]
           exact ⟨fun hz => ⟨_, (redStep_comp_redProj p n k z).trans hz, rfl⟩,
             fun ⟨y, hy, hz⟩ => by rw [← redStep_comp_redProj p n k z, hz, hy]⟩⟩
      map_add' := fun _ _ => rfl }
  let levelSum : invLimDist p n A → ℕ → Set (primVec p n) → A := fun f k U =>
    ∑ x ∈ (Finset.univ : Finset (primVecMod p n k)).filter (fun x => padicBall p n k x ⊆ U),
      f.1 k x
  have hlevel_step : ∀ (f : invLimDist p n A) (k : ℕ) (U : Set (primVec p n)),
      (∀ z ∈ U, padicBall p n k (redProj p n k z) ⊆ U) →
      levelSum f (k + 1) U = levelSum f k U := by
    intro f k U hvalid
    dsimp [levelSum]
    have hiff : ∀ y : primVecMod p n (k + 1),
        padicBall p n (k + 1) y ⊆ U ↔ padicBall p n k (redStep p n k y) ⊆ U := by
      intro y
      constructor
      · intro hsub
        rcases redProj_surj p n (k + 1) y with ⟨z, rfl⟩
        have hzU : z ∈ U := hsub rfl
        have := hvalid z hzU
        rwa [← redStep_comp_redProj p n k z] at this
      · intro hsub w hw
        apply hsub
        change redProj p n k w = redStep p n k y
        rw [← redStep_comp_redProj p n k w, hw]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (primVecMod p n (k + 1))).filter
        (fun y => padicBall p n (k + 1) y ⊆ U))
      (t := (Finset.univ : Finset (primVecMod p n k)).filter
        (fun x => padicBall p n k x ⊆ U))
      (g := redStep p n k)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact (hiff y).mp hy)]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hfilt : ((Finset.univ : Finset (primVecMod p n (k + 1))).filter
          (fun y => padicBall p n (k + 1) y ⊆ U)).filter (fun y => redStep p n k y = x) =
        (Finset.univ : Finset (primVecMod p n (k + 1))).filter (fun y => redStep p n k y = x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hxy
      exact (hiff y).mpr (by rwa [hxy])
    rw [hfilt]
    exact congrFun (f.2 k) x
  have hvalid_mono : ∀ {U : Set (primVec p n)} {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      (∀ z ∈ U, padicBall p n k₁ (redProj p n k₁ z) ⊆ U) →
      ∀ z ∈ U, padicBall p n k₂ (redProj p n k₂ z) ⊆ U :=
    fun hk hvalid z hz w hw => hvalid z hz (redProj_eq_of_le p n hk hw)
  have hlevel_le : ∀ (f : invLimDist p n A) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (U : Set (primVec p n)),
      (∀ z ∈ U, padicBall p n k₁ (redProj p n k₁ z) ⊆ U) →
      levelSum f k₂ U = levelSum f k₁ U := by
    intro f k₁ k₂ hk U hvalid
    induction hk with
    | refl => rfl
    | @step k₂ hk ih => rw [hlevel_step f k₂ U (hvalid_mono hk hvalid), ih]
  have hlevel_eq : ∀ (f : invLimDist p n A) {k₁ k₂ : ℕ} {U : Set (primVec p n)},
      (∀ z ∈ U, padicBall p n k₁ (redProj p n k₁ z) ⊆ U) →
      (∀ z ∈ U, padicBall p n k₂ (redProj p n k₂ z) ⊆ U) →
      levelSum f k₁ U = levelSum f k₂ U := fun f {k₁ k₂ U} h1 h2 =>
    (hlevel_le f (le_max_left k₁ k₂) U h1).symm.trans (hlevel_le f (le_max_right k₁ k₂) U h2)
  have hbij : Function.Bijective toLim := by
    constructor
    · intro μ₁ μ₂ heq
      apply Subtype.ext; funext ⟨U, hUc, hUo⟩
      rcases exists_level_of_compact_open hUc hUo with ⟨k, hk⟩
      have hUeq : U = ⋃ x ∈ Finset.univ.filter (padicBall p n k · ⊆ U), padicBall p n k x := by
        ext z
        simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hz => ⟨_, hk z hz, rfl⟩, fun ⟨x, hx, hz⟩ => hx hz⟩
      rw [dist_biUnion_finset μ₁ _ _ (hball k) (hdisj k) hUeq,
        dist_biUnion_finset μ₂ _ _ (hball k) (hdisj k) hUeq]
      exact Finset.sum_congr rfl fun x _ => congrArg (fun f : invLimDist p n A => f.1 k x) heq
    · intro f
      let μFun : { U : Set (primVec p n) // IsCompact U ∧ IsOpen U } → A :=
        fun U => levelSum f (Classical.choose (exists_level_of_compact_open U.2.1 U.2.2)) U.1
      have hμ_spec : ∀ (U : { S : Set (primVec p n) // IsCompact S ∧ IsOpen S }) (k : ℕ),
          (∀ z ∈ U.1, padicBall p n k (redProj p n k z) ⊆ U.1) →
          μFun U = levelSum f k U.1 := fun U k hk =>
        hlevel_eq f (Classical.choose_spec (exists_level_of_compact_open U.2.1 U.2.2)) hk
      let μ : distSpace p n A :=
        ⟨μFun,
         fun h => by
           rw [hμ_spec ⟨∅, h⟩ 0 (fun _ hz => hz.elim)]
           exact Finset.sum_eq_zero fun x hx =>
             ((Finset.mem_filter.1 hx).2 (redProj_surj p n 0 x).choose_spec).elim,
         fun U V hUV hdisj => by
           rcases exists_level_of_compact_open U.2.1 U.2.2 with ⟨kU, hkU⟩
           rcases exists_level_of_compact_open V.2.1 V.2.2 with ⟨kV, hkV⟩
           set k := max kU kV
           have hU' := hvalid_mono (le_max_left kU kV) hkU
           have hV' := hvalid_mono (le_max_right kU kV) hkV
           have hUV' : ∀ z ∈ U.1 ∪ V.1, padicBall p n k (redProj p n k z) ⊆ U.1 ∪ V.1 :=
             fun z hz => Or.elim hz (fun h => (hU' z h).trans Set.subset_union_left)
               fun h => (hV' z h).trans Set.subset_union_right
           rw [hμ_spec ⟨U.1 ∪ V.1, hUV⟩ k hUV', hμ_spec U k hU', hμ_spec V k hV']
           dsimp [levelSum]
           set SU := (Finset.univ : Finset (primVecMod p n k)).filter (fun x => padicBall p n k x ⊆ U.1)
           set SV := (Finset.univ : Finset (primVecMod p n k)).filter (fun x => padicBall p n k x ⊆ V.1)
           have hdisj_S : Disjoint SU SV := by
             rw [Finset.disjoint_left]
             intro x h1 h2
             simp only [SU, SV, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
             rcases redProj_surj p n k x with ⟨z, hz⟩
             exact Set.disjoint_left.mp hdisj (h1 hz) (h2 hz)
           have hunion_S : (Finset.univ : Finset (primVecMod p n k)).filter
               (fun x => padicBall p n k x ⊆ U.1 ∪ V.1) = SU ∪ SV := by
             ext x
             simp only [SU, SV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
             constructor
             · intro hsub
               rcases redProj_surj p n k x with ⟨z, hz⟩
               rcases hsub hz with hzU | hzV
               · left; have := hU' z hzU; rwa [hz] at this
               · right; have := hV' z hzV; rwa [hz] at this
             · rintro (h1 | h2)
               · exact h1.trans Set.subset_union_left
               · exact h2.trans Set.subset_union_right
           rw [hunion_S, Finset.sum_union hdisj_S]⟩
      refine ⟨μ, Subtype.ext (funext fun k => funext fun x => ?_)⟩
      change μFun ⟨padicBall p n k x, hball k x⟩ = f.1 k x
      rw [hμ_spec ⟨padicBall p n k x, hball k x⟩ k fun z hz w hw => hw.trans hz]
      dsimp [levelSum]
      have hfilt : (Finset.univ : Finset (primVecMod p n k)).filter
          (fun y => padicBall p n k y ⊆ padicBall p n k x) = {x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hsub => let ⟨z, hz⟩ := redProj_surj p n k y; hz.symm.trans (hsub hz),
          by rintro rfl; exact Set.Subset.rfl⟩
      rw [hfilt, Finset.sum_singleton]
  refine ⟨hball, AddEquiv.ofBijective toLim hbij, fun _ _ _ => rfl, ?_⟩
  intro g μ₁ μ₂ hμ k x
  change μ₂.1 ⟨padicBall p n k x, hball k x⟩ = μ₁.1 ⟨padicBall p n k (glActMod p n k g⁻¹ x), hball k _⟩
  have heq_img := image_glAct_padicBall p n k g x
  rw [hμ ⟨_, hball k x⟩ (by rw [heq_img]; exact hball k _)]
  exact congrArg μ₁.1 (Subtype.ext heq_img)

end
