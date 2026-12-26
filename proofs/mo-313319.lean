import OMAStatements.S_mo_313319
section
-- Adapted for Lean 4.33.1 from Google DeepMind formal-papers, Apache 2.0.
-- Source: https://github.com/google-deepmind/formal-papers/blob/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/Topology/Path/ArcConnected.lean


open Function Set Topology
open scoped unitInterval

namespace Path

section ArcExtraction

variable {X : Type*} [TopologicalSpace X] {x y : X}

private def IsLoopOpen (γ : Path x y) (U : Set I) : Prop :=
  IsOpen U ∧ (0 : I) ∉ U ∧ (1 : I) ∉ U ∧
    ∀ ⦃a b : I⦄, a < b → a ∉ U → b ∉ U → Ioo a b ⊆ U → γ a = γ b

private lemma isLoopOpen_empty (γ : Path x y) : IsLoopOpen γ ∅ := by
  refine ⟨isOpen_empty, notMem_empty 0, notMem_empty 1, fun a b hab _ _ hsub ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_between hab
  exact (hsub hm).elim

private lemma exists_mem_Ioo_Icc_subset {γ : Path x y} {W : Set X} (hW : IsOpen W)
    {a b : I} (hab : a < b) (ha : γ a ∈ W) :
    ∃ a' ∈ Ioo a b, Icc a a' ⊆ γ ⁻¹' W := by
  have hnhds : γ ⁻¹' W ∈ 𝓝 a := (hW.preimage γ.continuous).mem_nhds ha
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let m : ℝ := min (((a : ℝ) + b) / 2) ((a : ℝ) + ε / 2)
  have ham : (a : ℝ) < m := lt_min (by linarith [show (a : ℝ) < b from hab]) (by linarith)
  have hmb : m < (b : ℝ) := (min_le_left _ _).trans_lt (by linarith [show (a : ℝ) < b from hab])
  let a' : I := ⟨m, a.property.1.trans ham.le, hmb.le.trans b.property.2⟩
  refine ⟨a', ⟨ham, hmb⟩, fun t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ t from ht.1))]
  have ht_le : (t : ℝ) ≤ m := ht.2
  have hm_le : m ≤ (a : ℝ) + ε / 2 := min_le_right _ _
  linarith

private lemma exists_mem_Ioo_Icc_subset_right {γ : Path x y} {W : Set X} (hW : IsOpen W)
    {a b : I} (hab : a < b) (hb : γ b ∈ W) :
    ∃ b' ∈ Ioo a b, Icc b' b ⊆ γ ⁻¹' W := by
  have hnhds : γ ⁻¹' W ∈ 𝓝 b := (hW.preimage γ.continuous).mem_nhds hb
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let m : ℝ := max (((a : ℝ) + b) / 2) ((b : ℝ) - ε / 2)
  have ham : (a : ℝ) < m := lt_of_lt_of_le (by linarith [show (a : ℝ) < b from hab])
    (le_max_left _ _)
  have hmb : m < (b : ℝ) := max_lt (by linarith [show (a : ℝ) < b from hab]) (by linarith)
  let b' : I := ⟨m, a.property.1.trans ham.le, hmb.le.trans b.property.2⟩
  refine ⟨b', ⟨ham, hmb⟩, fun t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr (show (t : ℝ) ≤ b from ht.2))]
  have ht_ge : m ≤ (t : ℝ) := ht.1
  have hm_ge : (b : ℝ) - ε / 2 ≤ m := le_max_right _ _
  linarith

private lemma exists_finset_chain_max {α : Type*} {F : Finset (Set α)} (hFne : F.Nonempty)
    (hchain : IsChain (· ⊆ ·) (F : Set (Set α))) :
    ∃ V ∈ F, ∀ W ∈ F, W ⊆ V := by
  induction hFne using Finset.Nonempty.cons_induction with
  | singleton W => exact ⟨W, Finset.mem_singleton_self W, fun _ h ↦ (Finset.mem_singleton.mp h).le⟩
  | cons W G hWG hGne ih =>
    have hGsub : (G : Set (Set α)) ⊆ (Finset.cons W G hWG : Set (Set α)) := by
      intro Z hZ; exact Finset.mem_cons_of_mem hZ
    obtain ⟨V, hVG, hVmax⟩ := ih (hchain.mono hGsub)
    rcases hchain.total (Finset.mem_cons_self W G) (Finset.mem_cons_of_mem hVG) with hWV | hVW
    · refine ⟨V, Finset.mem_cons_of_mem hVG, fun Z hZ ↦ ?_⟩
      rcases Finset.mem_cons.mp hZ with rfl | hZG
      · exact hWV
      · exact hVmax Z hZG
    · refine ⟨W, Finset.mem_cons_self W G, fun Z hZ ↦ ?_⟩
      rcases Finset.mem_cons.mp hZ with rfl | hZG
      · exact Subset.rfl
      · exact (hVmax Z hZG).trans hVW

private lemma isLoopOpen_sUnion_chain [T2Space X] (γ : Path x y) {C : Set (Set I)}
    (hC : ∀ U ∈ C, IsLoopOpen γ U) (hchain : IsChain (· ⊆ ·) C) :
    IsLoopOpen γ (⋃₀ C) := by
  refine ⟨isOpen_sUnion fun U hU ↦ (hC U hU).1,
    fun ⟨U, hU, h0⟩ ↦ (hC U hU).2.1 h0,
    fun ⟨U, hU, h1⟩ ↦ (hC U hU).2.2.1 h1, ?_⟩
  intro a b hab ha hb hsub
  by_contra hne
  obtain ⟨W₁, W₂, hW₁, hW₂, haW₁, hbW₂, hdisj⟩ := t2_separation hne
  obtain ⟨a', ha', hIcc₁⟩ := exists_mem_Ioo_Icc_subset hW₁ hab haW₁
  obtain ⟨b', hb', hIcc₂⟩ := exists_mem_Ioo_Icc_subset_right hW₂ ha'.2 hbW₂
  have hcov : Icc a' b' ⊆ ⋃₀ C := (Icc_subset_Ioo ha'.1 hb'.2).trans hsub
  obtain ⟨F₀, hF₀C, hF₀fin, hF₀cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun U hU ↦ (hC U hU).1) (by simpa only [sUnion_eq_biUnion] using hcov)
  let F : Finset (Set I) := hF₀fin.toFinset
  have hFC : (F : Set (Set I)) ⊆ C := by
    simpa [F] using hF₀C
  have hFcov : Icc a' b' ⊆ ⋃ U ∈ F, U := by
    simpa [F] using hF₀cov
  have hFne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have ha'mem : a' ∈ Icc a' b' := ⟨le_rfl, hb'.1.le⟩
    have := hFcov ha'mem
    simp [hempty] at this
  obtain ⟨V, hVF, hVmax⟩ := exists_finset_chain_max hFne (hchain.mono hFC)
  have hVC : V ∈ C := hFC hVF
  have hV_Icc : Icc a' b' ⊆ V := fun t ht ↦ by
    obtain ⟨W, hWF, htW⟩ := mem_iUnion₂.mp (hFcov ht)
    exact hVmax W hWF htW
  have haV : a ∉ V := fun h ↦ ha ⟨V, hVC, h⟩
  have hbV : b ∉ V := fun h ↦ hb ⟨V, hVC, h⟩
  have hVopen : IsOpen V := (hC V hVC).1
  obtain ⟨aV, ⟨haV_not, haV_le⟩, haV_max⟩ :=
    (hVopen.isClosed_compl.inter isClosed_Iic).isCompact.exists_isGreatest
      ⟨a, haV, ha'.1.le⟩
  obtain ⟨bV, ⟨hbV_not, hbV_ge⟩, hbV_min⟩ :=
    (hVopen.isClosed_compl.inter isClosed_Ici).isCompact.exists_isLeast
      ⟨b, hbV, hb'.2.le⟩
  have ha_le_aV : a ≤ aV := haV_max ⟨haV, ha'.1.le⟩
  have hbV_le_b : bV ≤ b := hbV_min ⟨hbV, hb'.2.le⟩
  have haV_lt_a' : aV < a' := lt_of_le_of_ne haV_le fun h ↦ haV_not (h ▸ hV_Icc ⟨le_rfl, hb'.1.le⟩)
  have hb'_lt_bV : b' < bV := lt_of_le_of_ne hbV_ge fun h ↦ hbV_not (h ▸ hV_Icc ⟨hb'.1.le, le_rfl⟩)
  have hIooV : Ioo aV bV ⊆ V := by
    rintro t ⟨ht1, ht2⟩
    by_cases h1 : t < a'
    · by_contra htV
      exact ht1.not_ge (haV_max ⟨htV, h1.le⟩)
    · by_cases h2 : t ≤ b'
      · exact hV_Icc ⟨le_of_not_gt h1, h2⟩
      · by_contra htV
        exact ht2.not_ge (hbV_min ⟨htV, le_of_not_ge h2⟩)
  have heq : γ aV = γ bV :=
    (hC V hVC).2.2.2 (haV_lt_a'.trans (hb'.1.trans hb'_lt_bV)) haV_not hbV_not hIooV
  have h1 : γ aV ∈ W₁ := hIcc₁ ⟨ha_le_aV, haV_le⟩
  have h2 : γ bV ∈ W₂ := hIcc₂ ⟨hbV_ge, hbV_le_b⟩
  exact hdisj.le_bot ⟨h1, heq ▸ h2⟩

private lemma isLoopOpen_union_Ioo (γ : Path x y) {U : Set I} (hU : IsLoopOpen γ U)
    {s t : I} (hst : s < t) (hs : s ∉ U) (ht : t ∉ U) (hγ : γ s = γ t) :
    IsLoopOpen γ (U ∪ Ioo s t) := by
  refine ⟨hU.1.union isOpen_Ioo,
    fun h ↦ h.elim hU.2.1 (fun h0 ↦ not_lt_of_ge s.property.1 h0.1),
    fun h ↦ h.elim hU.2.2.1 (fun h1 ↦ not_lt_of_ge t.property.2 h1.2), ?_⟩
  intro a b hab ha hb hsub
  have haU : a ∉ U := fun h ↦ ha (Or.inl h)
  have hbU : b ∉ U := fun h ↦ hb (Or.inl h)
  have ha_cases : a ≤ s ∨ t ≤ a := by
    by_contra h
    push Not at h
    exact ha (Or.inr h)
  have hb_cases : b ≤ s ∨ t ≤ b := by
    by_contra h
    push Not at h
    exact hb (Or.inr h)
  rcases ha_cases with has | hta <;> rcases hb_cases with hbs | htb
  · refine hU.2.2.2 hab haU hbU fun r hr ↦ ?_
    exact (hsub hr).resolve_right fun hr' ↦ (hr.2.trans_le hbs).not_gt hr'.1
  · have hγas : γ a = γ s := by
      rcases eq_or_lt_of_le has with rfl | has'
      · rfl
      · refine hU.2.2.2 has' haU hs fun r hr ↦ ?_
        exact (hsub ⟨hr.1, hr.2.trans (hst.trans_le htb)⟩).resolve_right
          fun hr' ↦ hr.2.not_gt hr'.1
    have hγtb : γ t = γ b := by
      rcases eq_or_lt_of_le htb with rfl | htb'
      · rfl
      · refine hU.2.2.2 htb' ht hbU fun r hr ↦ ?_
        exact (hsub ⟨(has.trans_lt hst).trans hr.1, hr.2⟩).resolve_right
          fun hr' ↦ hr.1.not_gt hr'.2
    exact hγas.trans (hγ.trans hγtb)
  · exact absurd (hta.trans_lt (hab.trans_le hbs)) hst.not_gt
  · refine hU.2.2.2 hab haU hbU fun r hr ↦ ?_
    exact (hsub hr).resolve_right fun hr' ↦ (hta.trans_lt hr.1).not_gt hr'.2

private lemma exists_maximal_isLoopOpen [T2Space X] (γ : Path x y) :
    ∃ U : Set I, IsLoopOpen γ U ∧
      ∀ ⦃s t : I⦄, s < t → s ∉ U → t ∉ U → (γ s = γ t ↔ Ioo s t ⊆ U) := by
  obtain ⟨U, hU, hmax⟩ := zorn_subset {U : Set I | IsLoopOpen γ U} fun C hC hchain ↦
    ⟨⋃₀ C, isLoopOpen_sUnion_chain γ hC hchain, fun V hV ↦ subset_sUnion_of_mem hV⟩
  refine ⟨U, hU, fun s t hst hs ht ↦ ⟨fun hγ ↦ ?_, hU.2.2.2 hst hs ht⟩⟩
  have hU' : IsLoopOpen γ (U ∪ Ioo s t) := isLoopOpen_union_Ioo γ hU hst hs ht hγ
  have heq : U ∪ Ioo s t ⊆ U := hmax hU' subset_union_left
  exact subset_union_right.trans heq

private lemma exists_iso_ratIoo {α : Type*} [LinearOrder α] [Countable α] [Nonempty α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] :
    Nonempty (α ≃o ↥(Ioo (0 : ℚ) 1)) := by
  have : Nonempty ↥(Ioo (0 : ℚ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : DenselyOrdered ↥(Ioo (0 : ℚ) 1) := ⟨fun a b hab ↦
    ⟨⟨(a.val + b.val) / 2, by linarith [a.property.1, b.property.1], by linarith [a.property.2,
        b.property.2]⟩,
      by change a.val < _; linarith [show a.val < b.val from hab],
      by change _ < b.val; linarith [show a.val < b.val from hab]⟩⟩
  have : NoMinOrder ↥(Ioo (0 : ℚ) 1) := ⟨fun a ↦
    ⟨⟨a.val / 2, by linarith [a.property.1], by linarith [a.property.1, a.property.2]⟩,
      by change _ < a.val; linarith [a.property.1]⟩⟩
  have : NoMaxOrder ↥(Ioo (0 : ℚ) 1) := ⟨fun a ↦
    ⟨⟨(a.val + 1) / 2, by linarith [a.property.1], by linarith [a.property.2]⟩,
      by change a.val < _; linarith [a.property.2]⟩⟩
  exact Order.iso_of_countable_dense α ↥(Ioo (0 : ℚ) 1)

private lemma exists_strictMono_surj_unitInterval {K K₀ : Set I} (hKclosed : IsClosed K)
    (hK₀K : K₀ ⊆ K) {π : ↥K → ↥K₀} (hπ_mono : Monotone π) (hπ_le : ∀ t : ↥K, (π t).val ≤ t.val)
    (hπ_self : ∀ s : ↥K₀, π ⟨s.val, hK₀K s.property⟩ = s)
    {s₀ s₁ : ↥K₀} (hs₀_lt_s₁ : s₀ < s₁)
    {D : Set ↥K₀} (hD_cnt : Countable ↥D)
    (hD_sub : ∀ d : ↥D, s₀ < d.val ∧ d.val < s₁)
    (hD_btwn : ∀ a b : ↥K₀, a < b → ∃ d : ↥D, a < d.val ∧ d.val < b) :
    ∃ φ : ↥K₀ → I, StrictMono φ ∧ Surjective φ ∧ φ s₀ = 0 ∧ φ s₁ = 1 := by
  have : Countable ↥D := hD_cnt
  have : Nonempty ↥D := let ⟨d, _, _⟩ := hD_btwn s₀ s₁ hs₀_lt_s₁; ⟨d⟩
  have : DenselyOrdered ↥D := ⟨fun d₁ d₂ hlt ↦
    let ⟨d, h1, h2⟩ := hD_btwn d₁.val d₂.val hlt; ⟨d, h1, h2⟩⟩
  have : NoMinOrder ↥D := ⟨fun d ↦
    let ⟨d', _, h2⟩ := hD_btwn s₀ d.val (hD_sub d).1; ⟨d', h2⟩⟩
  have : NoMaxOrder ↥D := ⟨fun d ↦
    let ⟨d', h1, _⟩ := hD_btwn d.val s₁ (hD_sub d).2; ⟨d', h1⟩⟩
  obtain ⟨e⟩ := exists_iso_ratIoo (α := ↥D)
  let f : ↥D → ℝ := fun d ↦ ((e d).val : ℝ)
  have hf_strict : StrictMono f := fun d₁ d₂ h ↦ by
    dsimp only [f]; exact_mod_cast (e.strictMono h : (e d₁).val < (e d₂).val)
  have hf_pos : ∀ d : ↥D, 0 < f d := fun d ↦ by dsimp only [f]; exact_mod_cast (e d).property.1
  have hf_lt_one : ∀ d : ↥D, f d < 1 := fun d ↦ by dsimp only [f]; exact_mod_cast (e d).property.2
  let cutSet : ↥K₀ → Set ℝ := fun s ↦ insert (0 : ℝ) (f '' {d : ↥D | d.val ≤ s})
  let φR : ↥K₀ → ℝ := fun s ↦ sSup (cutSet s)
  have hcut_bdd : ∀ s : ↥K₀, BddAbove (cutSet s) := fun s ↦ ⟨1, by
    rintro r (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact (hf_lt_one d).le⟩
  have hφR_mem : ∀ s : ↥K₀, φR s ∈ Icc (0 : ℝ) 1 := fun s ↦
    ⟨le_csSup (hcut_bdd s) (mem_insert 0 _),
      csSup_le (insert_nonempty 0 _) (by
        rintro r (rfl | ⟨d, -, rfl⟩)
        · exact zero_le_one
        · exact (hf_lt_one d).le)⟩
  let φ : ↥K₀ → I := fun s ↦ ⟨φR s, hφR_mem s⟩
  have hφ_zero : φ s₀ = 0 := by
    apply Subtype.ext
    change φR s₀ = 0
    have hcut : cutSet s₀ = {0} := by
      ext r
      simp only [cutSet, mem_insert_iff, mem_image, mem_ofPred_eq, mem_singleton_iff,
        or_iff_left_iff_imp]
      rintro ⟨d, hd, _⟩
      exact absurd hd (hD_sub d).1.not_ge
    rw [show φR s₀ = sSup (cutSet s₀) from rfl, hcut, csSup_singleton]
  have hφ_one : φ s₁ = 1 := by
    apply Subtype.ext
    refine le_antisymm (hφR_mem s₁).2 ?_
    refine le_of_forall_lt fun r hr ↦ ?_
    let m : ℝ := max r 0
    have hm_lt : m < 1 := max_lt hr zero_lt_one
    obtain ⟨q, hmq, hq1⟩ := exists_rat_btwn hm_lt
    have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
      ⟨by exact_mod_cast (le_max_right r 0).trans_lt hmq, by exact_mod_cast hq1⟩
    let d : ↥D := e.symm ⟨q, hq_mem⟩
    have hfd : f d = (q : ℝ) := by simp [f, d]
    have hd_mem : f d ∈ cutSet s₁ := Or.inr ⟨d, (hD_sub d).2.le, rfl⟩
    exact ((le_max_left r 0).trans_lt hmq).trans_le (hfd ▸ le_csSup (hcut_bdd s₁) hd_mem)
  have hφ_strict : StrictMono φ := by
    intro a b hab
    rw [← Subtype.coe_lt_coe]
    obtain ⟨d₁, ha₁, h₁b⟩ := hD_btwn a b hab
    obtain ⟨d₂, h₁₂, h₂b⟩ := hD_btwn d₁.val b h₁b
    have hle₁ : φR a ≤ f d₁ := csSup_le (insert_nonempty 0 _) (by
      rintro r (rfl | ⟨d, hd, rfl⟩)
      · exact (hf_pos d₁).le
      · exact (hf_strict (Subtype.coe_lt_coe.mp (hd.trans_lt ha₁))).le)
    have hle₂ : f d₂ ≤ φR b := le_csSup (hcut_bdd b) (Or.inr ⟨d₂, h₂b.le, rfl⟩)
    exact (hle₁.trans_lt (hf_strict h₁₂)).trans_le hle₂
  have hφ_surj : Surjective φ := by
    intro r
    rcases eq_or_lt_of_le r.property.1 with hr0 | hr0
    · exact ⟨s₀, hφ_zero.trans (Subtype.ext hr0)⟩
    rcases eq_or_lt_of_le r.property.2 with hr1 | hr1
    · exact ⟨s₁, hφ_one.trans (Subtype.ext hr1.symm)⟩
    let A : Set I := {x : I | ∃ d : ↥D, d.val.val = x ∧ f d < (r : ℝ)}
    have hA_ne : A.Nonempty := by
      obtain ⟨q, h0q, hqr⟩ := exists_rat_btwn hr0
      have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
        ⟨by exact_mod_cast h0q, by exact_mod_cast hqr.trans hr1⟩
      let d : ↥D := e.symm ⟨q, hq_mem⟩
      exact ⟨d.val.val, d, rfl, by simpa [f, d] using hqr⟩
    have hA_bdd : BddAbove A := ⟨1, fun x _ ↦ x.property.2⟩
    let t : I := sSup A
    have htK : t ∈ K := by
      have hsubK : A ⊆ K := by rintro _ ⟨d, rfl, -⟩; exact hK₀K d.val.property
      exact hKclosed.closure_subset_iff.mpr hsubK (csSup_mem_closure hA_ne hA_bdd)
    let s : ↥K₀ := π ⟨t, htK⟩
    refine ⟨s, Subtype.ext (le_antisymm ?_ ?_)⟩
    · refine csSup_le (insert_nonempty 0 _) ?_
      rintro y (rfl | ⟨d, hd, rfl⟩)
      · exact r.property.1
      · by_contra hgt
        push Not at hgt
        obtain ⟨q, hrq, hqf⟩ := exists_rat_btwn hgt
        have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
          ⟨by exact_mod_cast hr0.trans hrq, by exact_mod_cast hqf.trans (hf_lt_one d)⟩
        let d₀ : ↥D := e.symm ⟨q, hq_mem⟩
        have hfd₀ : f d₀ = (q : ℝ) := by simp [f, d₀]
        have hd₀_lt : d₀ < d := hf_strict.lt_iff_lt.mp (hfd₀.symm ▸ hqf)
        have hd₀_lt_t : d₀.val.val < t :=
          (show d₀.val.val < d.val.val from hd₀_lt).trans_le
            ((show d.val.val ≤ s.val from hd).trans (hπ_le ⟨t, htK⟩))
        obtain ⟨x, ⟨d', rfl, hd'r⟩, hd₀x⟩ := exists_lt_of_lt_csSup hA_ne hd₀_lt_t
        have hlt_f : f d₀ < f d' := hf_strict (show d₀ < d' from hd₀x)
        linarith
    · refine le_of_forall_lt fun r' hr' ↦ ?_
      let m : ℝ := max 0 r'
      have hmr : m < (r : ℝ) := max_lt hr0 hr'
      obtain ⟨q, hmq, hqr⟩ := exists_rat_btwn hmr
      have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
        ⟨by exact_mod_cast (le_max_left 0 r').trans_lt hmq, by exact_mod_cast hqr.trans hr1⟩
      let d : ↥D := e.symm ⟨q, hq_mem⟩
      have hfd : f d = (q : ℝ) := by simp [f, d]
      have hd_le_t : d.val.val ≤ t := le_csSup hA_bdd ⟨d, rfl, hfd.symm ▸ hqr⟩
      have hd_le_s : d.val ≤ s := by
        have h := hπ_mono (show (⟨d.val.val, hK₀K d.val.property⟩ : ↥K) ≤ ⟨t, htK⟩ from hd_le_t)
        rwa [hπ_self d.val] at h
      exact ((le_max_right 0 r').trans_lt hmq).trans_le
        (hfd ▸ le_csSup (hcut_bdd s) (Or.inr ⟨d, hd_le_s, rfl⟩))
  exact ⟨φ, hφ_strict, hφ_surj, hφ_zero, hφ_one⟩

private lemma continuous_to_orderTopology {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [LinearOrder Z] [OrderTopology Z] {f : Y → Z}
    (hopen : ∀ r : Z, IsOpen (f ⁻¹' Ioi r) ∧ IsOpen (f ⁻¹' Iio r)) : Continuous f := by
  rw [OrderTopology.topology_eq_generate_intervals (α := Z), continuous_generateFrom_iff]
  rintro S ⟨r, rfl | rfl⟩
  · exact (hopen r).1
  · exact (hopen r).2

private lemma exists_continuous_order_factor [T2Space X] (hxy : x ≠ y) (γ : Path x y)
    {U : Set I} (hU : IsLoopOpen γ U)
    (hmax : ∀ ⦃s t : I⦄, s < t → s ∉ U → t ∉ U → (γ s = γ t ↔ Ioo s t ⊆ U)) :
    ∃ (p : ↥(Uᶜ : Set I) → I), Continuous p ∧ Surjective p ∧
      p ⟨0, hU.2.1⟩ = 0 ∧ p ⟨1, hU.2.2.1⟩ = 1 ∧
      ∀ s t : ↥(Uᶜ : Set I), p s = p t ↔ γ s.val = γ t.val := by
  classical
  let K : Set I := Uᶜ
  let K₀ : Set I := {s : I | s ∈ K ∧ ∀ t ∈ K, γ t = γ s → s ≤ t}
  have hKclosed : IsClosed K := hU.1.isClosed_compl
  have hK₀K : K₀ ⊆ K := fun _ hs ↦ hs.1
  have hfiber_least : ∀ t : ↥K, ∃ s : ↥K₀, γ s.val = γ t.val := fun t ↦ by
    have hclosed : IsClosed {s : I | s ∈ K ∧ γ s = γ t.val} :=
      hKclosed.inter (isClosed_singleton.preimage γ.continuous)
    obtain ⟨s, ⟨hsK, hsγ⟩, hsmin⟩ := hclosed.isCompact.exists_isLeast ⟨t.val, t.property, rfl⟩
    exact ⟨⟨s, hsK, fun u hu huγ ↦ hsmin ⟨hu, huγ.trans hsγ⟩⟩, hsγ⟩
  let π : ↥K → ↥K₀ := fun t ↦ Classical.choose (hfiber_least t)
  have hπ_γ : ∀ t : ↥K, γ (π t).val = γ t.val := fun t ↦ Classical.choose_spec (hfiber_least t)
  have hπ_le : ∀ t : ↥K, (π t).val ≤ t.val :=
      fun t ↦ (π t).property.2 t.val t.property (hπ_γ t).symm
  have hπ_eq_self : ∀ s : ↥K₀, π ⟨s.val, hK₀K s.property⟩ = s := fun s ↦ by
    apply Subtype.ext
    exact le_antisymm (hπ_le ⟨s.val, s.property.1⟩) (s.property.2 (π ⟨s.val, s.property.1⟩).val
        (π ⟨s.val, s.property.1⟩).property.1 (hπ_γ _))
  have hπ_eq_iff : ∀ s t : ↥K, π s = π t ↔ γ s.val = γ t.val := fun s t ↦ by
    constructor
    · intro h; rw [← hπ_γ s, ← hπ_γ t, h]
    · intro h
      apply Subtype.ext
      exact le_antisymm
        ((π s).property.2 (π t).val (π t).property.1 ((hπ_γ t).trans (h.symm.trans (hπ_γ s).symm)))
        ((π t).property.2 (π s).val (π s).property.1 ((hπ_γ s).trans (h.trans (hπ_γ t).symm)))
  have hπ_mono : Monotone π := by
    intro s t hst
    change (π s).val ≤ (π t).val
    by_contra hgt
    push Not at hgt
    have hlt : (π t).val < t.val := hgt.trans_le ((hπ_le s).trans hst)
    have hIoo : Ioo (π t).val t.val ⊆ U := (hmax hlt (π t).property.1 t.property).mp (hπ_γ t)
    rcases eq_or_lt_of_le ((hπ_le s).trans hst) with heq | hlt'
    · have hγst : γ s.val = γ t.val := (hπ_γ s).symm.trans (congrArg γ heq)
      have hπeq : π s = π t := (hπ_eq_iff s t).mpr hγst
      exact hgt.ne (congrArg Subtype.val hπeq.symm)
    · exact (π s).property.1 (hIoo ⟨hgt, hlt'⟩)
  let s₀ : ↥K₀ := ⟨0, hU.2.1, fun t _ _ ↦ t.property.1⟩
  let s₁ : ↥K₀ := π ⟨1, hU.2.2.1⟩
  have hs₀_le : ∀ s : ↥K₀, s₀ ≤ s := fun s ↦ s.val.property.1
  have hs_le_s₁ : ∀ s : ↥K₀, s ≤ s₁ := fun s ↦ by
    have h := hπ_mono (show (⟨s.val, s.property.1⟩ : ↥K) ≤ ⟨1, hU.2.2.1⟩ from s.val.property.2)
    rwa [hπ_eq_self s] at h
  have hs₀_lt_s₁ : s₀ < s₁ := lt_of_le_of_ne (hs₀_le s₁) fun h ↦ by
    have h01 : γ 0 = γ 1 := by
      calc γ 0 = γ s₀.val := rfl
        _ = γ s₁.val := congrArg (fun u : ↥K₀ ↦ γ u.val) h
        _ = γ 1 := hπ_γ ⟨1, hU.2.2.1⟩
    exact hxy (γ.source.symm.trans (h01.trans γ.target))
  have hK₀_dense : ∀ a b : ↥K₀, a < b → ∃ c : ↥K₀, a < c ∧ c < b := by
    intro a b hab
    have hne : γ a.val ≠ γ b.val := fun h ↦ hab.not_ge (b.property.2 a.val a.property.1 h)
    have hnot : ¬ Ioo a.val b.val ⊆ U := fun h ↦ hne ((hmax hab a.property.1 b.property.1).mpr h)
    rw [not_subset] at hnot
    obtain ⟨t, ⟨hat, htb⟩, htK⟩ := hnot
    by_cases hta : γ t = γ a.val
    · have hnot' : ¬ Ioo t b.val ⊆ U :=
        fun h ↦ hne (hta.symm.trans ((hmax htb htK b.property.1).mpr h))
      rw [not_subset] at hnot'
      obtain ⟨t', ⟨htt', ht'b⟩, ht'K⟩ := hnot'
      refine ⟨π ⟨t', ht'K⟩, ?_, (hπ_le ⟨t', ht'K⟩).trans_lt ht'b⟩
      refine lt_of_le_of_ne ?_ fun heq ↦ ?_
      · have h := hπ_mono (show (⟨a.val, a.property.1⟩ : ↥K) ≤ ⟨t', ht'K⟩ from (hat.trans htt').le)
        rwa [hπ_eq_self a] at h
      · have hγeq : γ a.val = γ t' :=
          (congrArg (fun u : ↥K₀ ↦ γ u.val) heq).trans (hπ_γ ⟨t', ht'K⟩)
        exact htK ((hmax (hat.trans htt') a.property.1 ht'K).mp hγeq ⟨hat, htt'⟩)
    · refine ⟨π ⟨t, htK⟩, ?_, (hπ_le ⟨t, htK⟩).trans_lt htb⟩
      refine lt_of_le_of_ne ?_ fun heq ↦ hta ?_
      · have h := hπ_mono (show (⟨a.val, a.property.1⟩ : ↥K) ≤ ⟨t, htK⟩ from hat.le)
        rwa [hπ_eq_self a] at h
      · exact (hπ_γ ⟨t, htK⟩).symm.trans (congrArg (fun u : ↥K₀ ↦ γ u.val) heq.symm)
  let hit : ℚ × ℚ → Set ↥K₀ := fun pq ↦
    {s : ↥K₀ | s₀ < s ∧ s < s₁ ∧ (pq.1 : ℝ) < (s.val : ℝ) ∧ (s.val : ℝ) < (pq.2 : ℝ)}
  let D : Set ↥K₀ :=
    {s : ↥K₀ | ∃ pq : ℚ × ℚ, ∃ h : (hit pq).Nonempty, s = Classical.choose h}
  have hD_cnt : Countable ↥D := by
    let g : {pq : ℚ × ℚ // (hit pq).Nonempty} → ↥D :=
      fun x ↦ ⟨Classical.choose x.property, x.val, x.property, rfl⟩
    have hg : Surjective g := fun ⟨s, pq, h, hs⟩ ↦ ⟨⟨pq, h⟩, Subtype.ext hs.symm⟩
    exact hg.countable
  have hD_sub : ∀ d : ↥D, s₀ < d.val ∧ d.val < s₁ := by
    rintro ⟨s, pq, h, rfl⟩
    exact ⟨(Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  have hD_btwn : ∀ a b : ↥K₀, a < b → ∃ d : ↥D, a < d.val ∧ d.val < b := by
    intro a b hab
    obtain ⟨c, hac, hcb⟩ := hK₀_dense a b hab
    obtain ⟨p, hap, hpc⟩ := exists_rat_btwn (show (a.val : ℝ) < (c.val : ℝ) from hac)
    obtain ⟨q, hcq, hqb⟩ := exists_rat_btwn (show (c.val : ℝ) < (b.val : ℝ) from hcb)
    have hne : (hit (p, q)).Nonempty :=
      ⟨c, (hs₀_le a).trans_lt hac, hcb.trans_le (hs_le_s₁ b), hpc, hcq⟩
    let d : ↥D := ⟨Classical.choose hne, (p, q), hne, rfl⟩
    have hd := Classical.choose_spec hne
    exact ⟨d, show (a.val : ℝ) < (d.val.val : ℝ) from hap.trans hd.2.2.1,
      show (d.val.val : ℝ) < (b.val : ℝ) from hd.2.2.2.trans hqb⟩
  obtain ⟨φ, hφ_strict, hφ_surj, hφ_zero, hφ_one⟩ :=
    exists_strictMono_surj_unitInterval hKclosed hK₀K hπ_mono hπ_le hπ_eq_self hs₀_lt_s₁
      hD_cnt hD_sub hD_btwn
  let p : ↥K → I := fun t ↦ φ (π t)
  have hp_surj : Surjective p := fun r ↦
    let ⟨s, hs⟩ := hφ_surj r
    ⟨⟨s.val, s.property.1⟩, by dsimp only [p]; rw [hπ_eq_self s, hs]⟩
  have hp_cont : Continuous p := by
    refine continuous_to_orderTopology fun r ↦ ?_
    obtain ⟨s, rfl⟩ := hφ_surj r
    constructor
    · rw [← isClosed_compl_iff]
      have hclosed : IsClosed {t : I | t ∈ K ∧ γ t = γ s.val} :=
        hKclosed.inter (isClosed_singleton.preimage γ.continuous)
      obtain ⟨tMax, ⟨htMaxK, htMaxγ⟩, htMax_ge⟩ :=
        hclosed.isCompact.exists_isGreatest ⟨s.val, s.property.1, rfl⟩
      have hpre : (p ⁻¹' Ioi (φ s))ᶜ = Subtype.val ⁻¹' Iic tMax := by
        ext t
        simp only [mem_compl_iff, mem_preimage, mem_Ioi, not_lt, mem_Iic, p, hφ_strict.le_iff_le]
        constructor
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact htMax_ge ⟨t.property, (hπ_γ t).symm.trans (congrArg (fun u : ↥K₀ ↦ γ u.val) heq)⟩
          · have hts : t.val ≤ s.val := by
              by_contra hgt
              push Not at hgt
              have h := hπ_mono (show (⟨s.val, s.property.1⟩ : ↥K) ≤ t from hgt.le)
              rw [hπ_eq_self s] at h
              exact hlt.not_ge h
            exact hts.trans (htMax_ge ⟨s.property.1, rfl⟩)
        · intro hle
          have h := hπ_mono (show t ≤ ⟨tMax, htMaxK⟩ from hle)
          have hπ_max : π ⟨tMax, htMaxK⟩ = s := by
            have := (hπ_eq_iff ⟨tMax, htMaxK⟩ ⟨s.val, s.property.1⟩).mpr htMaxγ
            rwa [hπ_eq_self s] at this
          exact h.trans_eq hπ_max
      rw [hpre]
      exact isClosed_Iic.preimage continuous_subtype_val
    · rw [← isClosed_compl_iff]
      have hpre : (p ⁻¹' Iio (φ s))ᶜ = Subtype.val ⁻¹' Ici s.val := by
        ext t
        simp only [mem_compl_iff, mem_preimage, mem_Iio, not_lt, mem_Ici, p, hφ_strict.le_iff_le]
        constructor
        · intro hle
          exact (show s.val ≤ (π t).val from hle).trans (hπ_le t)
        · intro hle
          have h := hπ_mono (show (⟨s.val, s.property.1⟩ : ↥K) ≤ t from hle)
          rwa [hπ_eq_self s] at h
      rw [hpre]
      exact isClosed_Ici.preimage continuous_subtype_val
  refine ⟨p, hp_cont, hp_surj, ?_, hφ_one, fun s t ↦ ?_⟩
  · dsimp only [p]
    have h0 : π ⟨0, hU.2.1⟩ = s₀ := hπ_eq_self s₀
    rw [h0, hφ_zero]
  · simp only [p, hφ_strict.injective.eq_iff, hπ_eq_iff]

end ArcExtraction

section ArcExtractionHausdorff

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

theorem exists_injective_of_ne (hxy : x ≠ y) (γ : Path x y) :
    ∃ α : Path x y, Injective α ∧ range α ⊆ range γ := by
  classical
  obtain ⟨U, hU, hmax⟩ := exists_maximal_isLoopOpen γ
  obtain ⟨p, hp_cont, hp_surj, hp0, hp1, hp_eq⟩ :=
    exists_continuous_order_factor hxy γ hU hmax
  have : CompactSpace ↥(Uᶜ : Set I) :=
    isCompact_iff_compactSpace.mp hU.1.isClosed_compl.isCompact
  have hp_quot : IsQuotientMap p := hp_cont.isClosedMap.isQuotientMap hp_cont hp_surj
  let g : I → X := fun r ↦ γ (Classical.choose (hp_surj r)).val
  have hgp : g ∘ p = fun t : ↥(Uᶜ : Set I) ↦ γ t.val := by
    funext t
    exact (hp_eq _ t).mp (Classical.choose_spec (hp_surj (p t)))
  have hg_cont : Continuous g := by
    rw [hp_quot.continuous_iff, hgp]
    exact γ.continuous.comp continuous_subtype_val
  have hg0 : g 0 = x := by
    have h := congrFun hgp ⟨0, hU.2.1⟩
    simp only [comp_apply, hp0] at h
    exact h.trans γ.source
  have hg1 : g 1 = y := by
    have h := congrFun hgp ⟨1, hU.2.2.1⟩
    simp only [comp_apply, hp1] at h
    exact h.trans γ.target
  refine ⟨⟨⟨g, hg_cont⟩, hg0, hg1⟩, ?_, ?_⟩
  · intro r₁ r₂ hr
    have h1 := Classical.choose_spec (hp_surj r₁)
    have h2 := Classical.choose_spec (hp_surj r₂)
    exact h1.symm.trans (((hp_eq _ _).mpr hr).trans h2)
  · rintro _ ⟨r, rfl⟩
    exact mem_range_self _

end ArcExtractionHausdorff
end Path

-- Adapted for Lean 4.33.1 from Google DeepMind formal-papers, Apache 2.0.
-- Source: https://github.com/google-deepmind/formal-papers/blob/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/Topology/Connected/PeanoContinuumExt.lean


open Set Topology

section MooreTheorem

namespace LocallyConnectedSpace

private lemma exists_isOpen_isConnected_closure_subset {X : Type*} [MetricSpace X]
    [LocallyConnectedSpace X] {W : Set X} (hWo : IsOpen W) (hWc : IsConnected W)
    {a b : X} (ha : a ∈ W) (hb : b ∈ W) :
    ∃ U : Set X, IsOpen U ∧ IsConnected U ∧ a ∈ U ∧ b ∈ U ∧ closure U ⊆ W := by
  let S : Set X := {z ∈ W | ∃ U : Set X, IsOpen U ∧ IsConnected U ∧ a ∈ U ∧ z ∈ U ∧ closure U ⊆ W}
  have hnbhd : ∀ z ∈ W, ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ z ∈ V ∧ closure V ⊆ W := by
    intro z hzW
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo z hzW
    have hmem : Metric.ball z (ε / 2) ∈ nhds z := Metric.ball_mem_nhds z (half_pos hε)
    obtain ⟨V, ⟨hVo, hzV, hVc⟩, hVsub⟩ :=
      (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp hmem
    refine ⟨V, hVo, hVc, hzV, (closure_mono hVsub).trans ?_⟩
    exact Metric.closure_ball_subset_closedBall.trans fun x hx ↦
      hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hε))
  have haS : a ∈ S := by
    obtain ⟨V, hVo, hVc, haV, hVW⟩ := hnbhd a ha
    exact ⟨ha, V, hVo, hVc, haV, haV, hVW⟩
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzW, U, hUo, hUc, haU, hzU, hUW⟩
    obtain ⟨V, hVo, hVc, hzV, hVW⟩ := hnbhd z hzW
    refine mem_nhds_iff.mpr ⟨V, fun w hwV ↦ ⟨hVW (subset_closure hwV), U ∪ V,
      hUo.union hVo, hUc.union ⟨z, hzU, hzV⟩ hVc, Or.inl haU, Or.inr hwV, ?_⟩, hVo, hzV⟩
    rw [closure_union]
    exact union_subset hUW hVW
  have hWSo : IsOpen (W \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzW, hzS⟩
    obtain ⟨V, hVo, hVc, hzV, hVW⟩ := hnbhd z hzW
    refine mem_nhds_iff.mpr ⟨V, fun w hwV ↦ ⟨hVW (subset_closure hwV), fun hwS ↦ ?_⟩, hVo, hzV⟩
    obtain ⟨_, U, hUo, hUc, haU, hwU, hUW⟩ := hwS
    refine hzS ⟨hzW, U ∪ V, hUo.union hVo, hUc.union ⟨w, hwU, hwV⟩ hVc, Or.inl haU,
      Or.inr hzV, ?_⟩
    rw [closure_union]
    exact union_subset hUW hVW
  have hWsub : W ⊆ S := by
    intro w hwW
    by_contra hwS
    have hsep := hWc.isPreconnected S (W \ S) hSo hWSo
      (fun x hx ↦ by by_cases hxS : x ∈ S <;> [exact Or.inl hxS; exact Or.inr ⟨hx, hxS⟩])
      ⟨a, ha, haS⟩ ⟨w, hwW, hwW, hwS⟩
    obtain ⟨x, _, hxS, _, hxnS⟩ := hsep
    exact hxnS hxS
  obtain ⟨_, U, hUo, hUc, haU, hbU, hUW⟩ := hWsub hb
  exact ⟨U, hUo, hUc, haU, hbU, hUW⟩

private lemma exists_open_connected_mesh_chain {X : Type*} [MetricSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hUo : IsOpen U) (hUc : IsConnected U)
    {r : ℝ} (hr : 0 < r) {a b : X} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ (m : ℕ) (_ : 0 < m) (q : Fin (m + 1) → X) (W : Fin m → Set X),
      q 0 = a ∧ q (Fin.last m) = b ∧
      ∀ i : Fin m, IsOpen (W i) ∧ IsConnected (W i) ∧ W i ⊆ U ∧
        (∀ x ∈ W i, ∀ y ∈ W i, dist x y ≤ r) ∧
        q i.castSucc ∈ W i ∧ q i.succ ∈ W i := by
  let Step : X → X → Prop := fun x y ↦
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ V ⊆ U ∧
      (∀ u ∈ V, ∀ v ∈ V, dist u v ≤ r) ∧ x ∈ V ∧ y ∈ V
  have hnbhd : ∀ z ∈ U, ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ V ⊆ U ∧
      (∀ u ∈ V, ∀ v ∈ V, dist u v ≤ r) ∧ z ∈ V := by
    intro z hzU
    have hmem : U ∩ Metric.ball z (r / 2) ∈ nhds z :=
      Filter.inter_mem (hUo.mem_nhds hzU) (Metric.ball_mem_nhds z (half_pos hr))
    obtain ⟨V, ⟨hVo, hzV, hVc⟩, hVsub⟩ :=
      (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp hmem
    refine ⟨V, hVo, hVc, hVsub.trans inter_subset_left, fun u hu v hv ↦ ?_, hzV⟩
    have hu_lt : dist u z < r / 2 := Metric.mem_ball.mp (hVsub hu).2
    have hv_lt : dist v z < r / 2 := Metric.mem_ball.mp (hVsub hv).2
    calc dist u v ≤ dist u z + dist z v := dist_triangle u z v
      _ = dist u z + dist v z := by rw [dist_comm z v]
      _ ≤ r / 2 + r / 2 := add_le_add hu_lt.le hv_lt.le
      _ = r := add_halves r
  let S : Set X := {z ∈ U | Relation.TransGen Step a z}
  have haS : a ∈ S := by
    obtain ⟨V, hVo, hVc, hVU, hdiam, haV⟩ := hnbhd a ha
    exact ⟨ha, Relation.TransGen.single ⟨V, hVo, hVc, hVU, hdiam, haV, haV⟩⟩
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hzT⟩
    obtain ⟨V, hVo, hVc, hVU, hdiam, hzV⟩ := hnbhd z hzU
    refine mem_nhds_iff.mpr ⟨V, fun w hwV ↦ ⟨hVU hwV, ?_⟩, hVo, hzV⟩
    exact Relation.TransGen.tail hzT ⟨V, hVo, hVc, hVU, hdiam, hzV, hwV⟩
  have hUSo : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hzS⟩
    obtain ⟨V, hVo, hVc, hVU, hdiam, hzV⟩ := hnbhd z hzU
    refine mem_nhds_iff.mpr ⟨V, fun w hwV ↦ ⟨hVU hwV, fun hwS ↦ ?_⟩, hVo, hzV⟩
    exact hzS ⟨hzU, Relation.TransGen.tail hwS.2 ⟨V, hVo, hVc, hVU, hdiam, hwV, hzV⟩⟩
  have hUsub : U ⊆ S := by
    intro w hwU
    by_contra hwS
    have hsep := hUc.isPreconnected S (U \ S) hSo hUSo
      (fun x hx ↦ by by_cases hxS : x ∈ S <;> [exact Or.inl hxS; exact Or.inr ⟨hx, hxS⟩])
      ⟨a, ha, haS⟩ ⟨w, hwU, hwU, hwS⟩
    obtain ⟨x, _, hxS, _, hxnS⟩ := hsep
    exact hxnS hxS
  have hTrans : Relation.TransGen Step a b := (hUsub hb).2
  have hbuild : ∀ {x y : X}, Relation.TransGen Step x y →
      ∃ (m : ℕ) (_ : 0 < m) (q : Fin (m + 1) → X) (W : Fin m → Set X),
        q 0 = x ∧ q (Fin.last m) = y ∧
        ∀ i : Fin m, IsOpen (W i) ∧ IsConnected (W i) ∧ W i ⊆ U ∧
          (∀ u ∈ W i, ∀ v ∈ W i, dist u v ≤ r) ∧
          q i.castSucc ∈ W i ∧ q i.succ ∈ W i := by
    intro x y hxy
    induction hxy with
    | @single b₀ hstep =>
      obtain ⟨V, hVo, hVc, hVU, hdiam, hxV, hyV⟩ := hstep
      refine ⟨1, zero_lt_one, ![x, b₀], fun _ ↦ V, rfl, by simp, fun i ↦ ?_⟩
      fin_cases i
      exact ⟨hVo, hVc, hVU, hdiam, hxV, hyV⟩
    | @tail y₀ z₀ _ hstep ih =>
      obtain ⟨m, _hm, q, W, hq0, hqm, hW⟩ := ih
      obtain ⟨V', hV'o, hV'c, hV'U, hV'diam, hyV', hzV'⟩ := hstep
      refine ⟨m + 1, Nat.succ_pos m, Fin.snoc q z₀, Fin.snoc W V', ?_, ?_, fun i ↦ ?_⟩
      · have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc, hq0]
      · exact Fin.snoc_last (α := fun _ ↦ X) z₀ q
      · induction i using Fin.lastCases with
        | last =>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Fin.snoc_last]; exact hV'o
          · rw [Fin.snoc_last]; exact hV'c
          · rw [Fin.snoc_last]; exact hV'U
          · rw [Fin.snoc_last]; exact hV'diam
          · rw [Fin.snoc_last, Fin.snoc_castSucc, hqm]; exact hyV'
          · have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
            rw [Fin.snoc_last, hlast, Fin.snoc_last]; exact hzV'
        | cast j =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hW j
  exact hbuild hTrans

private lemma pad_mesh_chain {X : Type*} [MetricSpace X] {U : Set X} {r : ℝ} {a b : X}
    {m M : ℕ} (hm : 0 < m) (hmM : m ≤ M)
    (q : Fin (m + 1) → X) (W : Fin m → Set X)
    (hq0 : q 0 = a) (hqm : q (Fin.last m) = b)
    (hW : ∀ i : Fin m, IsOpen (W i) ∧ IsConnected (W i) ∧ W i ⊆ U ∧
      (∀ x ∈ W i, ∀ y ∈ W i, dist x y ≤ r) ∧ q i.castSucc ∈ W i ∧ q i.succ ∈ W i) :
    ∃ (q' : Fin (M + 1) → X) (W' : Fin M → Set X),
      q' 0 = a ∧ q' (Fin.last M) = b ∧
      ∀ i : Fin M, IsOpen (W' i) ∧ IsConnected (W' i) ∧ W' i ⊆ U ∧
        (∀ x ∈ W' i, ∀ y ∈ W' i, dist x y ≤ r) ∧ q' i.castSucc ∈ W' i ∧ q' i.succ ∈ W' i := by
  let q' : Fin (M + 1) → X := fun i ↦ if hi : i.val ≤ m then q ⟨i.val, Nat.lt_succ_of_le hi⟩ else b
  let W' : Fin M → Set X :=
    fun i ↦ if hi : i.val < m then W ⟨i.val, hi⟩ else W ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  refine ⟨q', W', ?_, ?_, fun i ↦ ?_⟩
  · simp only [q', Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact hq0
  · dsimp only [q', Fin.last]
    split_ifs with h
    · have hEq : M = m := Nat.le_antisymm h hmM
      subst hEq
      exact hqm
    · rfl
  · by_cases hi : i.val < m
    · have hW'i : W' i = W ⟨i.val, hi⟩ := dif_pos hi
      have hcast : q' i.castSucc = q (Fin.castSucc ⟨i.val, hi⟩) := by
        dsimp only [q']
        simp only [Fin.val_castSucc]
        rw [dif_pos hi.le]
        rfl
      have hsucc : q' i.succ = q (Fin.succ ⟨i.val, hi⟩) := by
        dsimp only [q']
        simp only [Fin.val_succ]
        rw [dif_pos (by omega : i.val + 1 ≤ m)]
        rfl
      rw [hW'i, hcast, hsucc]
      exact hW ⟨i.val, hi⟩
    · have hW'i : W' i = W ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := dif_neg hi
      have hm_le : m ≤ i.val := Nat.not_lt.mp hi
      have hnot_succ : ¬ i.val + 1 ≤ m := by omega
      have hlast_eq : q (Fin.succ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) = b := by
        rw [← hqm]
        congr 1
        ext
        simp only [Fin.val_succ, Fin.val_last]
        omega
      have hcast : q' i.castSucc = b := by
        dsimp only [q']
        simp only [Fin.val_castSucc]
        split_ifs with h
        · have heq : i.val = m := Nat.le_antisymm h hm_le
          rw [← hqm]
          congr 1
          ext
          exact heq
        · rfl
      have hsucc : q' i.succ = b := by
        dsimp only [q']
        simp only [Fin.val_succ]
        exact dif_neg hnot_succ
      rw [hW'i, hcast, hsucc, ← hlast_eq]
      refine ⟨(hW _).1, (hW _).2.1, (hW _).2.2.1, (hW _).2.2.2.1, (hW _).2.2.2.2.2,
        (hW _).2.2.2.2.2⟩

private structure MeshStage (X : Type*) [MetricSpace X] (U₀ : Set X) (a b : X) (r : ℝ) where
  N : ℕ
  hN : 0 < N
  p : Fin (N + 1) → X
  V : Fin N → Set X
  hp0 : p 0 = a
  hpN : p (Fin.last N) = b
  hV : ∀ j : Fin N, IsOpen (V j) ∧ IsConnected (V j) ∧ V j ⊆ U₀ ∧
    (∀ x ∈ V j, ∀ y ∈ V j, dist x y ≤ r) ∧ p j.castSucc ∈ V j ∧ p j.succ ∈ V j

private structure RefinedMeshStage (X : Type*) [MetricSpace X] (U₀ : Set X) (a b : X)
    {r : ℝ} (s : MeshStage X U₀ a b r) (r' : ℝ) where
  M : ℕ
  hM : 0 < M
  next : MeshStage X U₀ a b r'
  hN_eq : next.N = s.N * M
  hV_sub : ∀ i : Fin next.N,
    next.V i ⊆ s.V ⟨i.val / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ hN_eq ▸ i.isLt)⟩

private noncomputable def initialMeshStage {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {U₀ : Set X} (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀)
    {a b : X} (ha : a ∈ U₀) (hb : b ∈ U₀) {r : ℝ} (hr : 0 < r) :
    MeshStage X U₀ a b r :=
  let h := exists_open_connected_mesh_chain hU₀o hU₀c hr ha hb
  { N := h.choose
    hN := h.choose_spec.choose
    p := h.choose_spec.choose_spec.choose
    V := h.choose_spec.choose_spec.choose_spec.choose
    hp0 := h.choose_spec.choose_spec.choose_spec.choose_spec.1
    hpN := h.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    hV := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2 }

private noncomputable def refineMeshStage {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {U₀ : Set X} {a b : X} {r r' : ℝ} (s : MeshStage X U₀ a b r) (hr' : 0 < r') :
    RefinedMeshStage X U₀ a b s r' := by
  classical
  let raw : ∀ j : Fin s.N, PSigma fun m : ℕ => PSigma fun _ : 0 < m => PSigma fun q : Fin (m + 1) → X => PSigma fun W : Fin m → Set X =>
      q 0 = s.p j.castSucc ∧ q (Fin.last m) = s.p j.succ ∧
      ∀ k : Fin m, IsOpen (W k) ∧ IsConnected (W k) ∧ W k ⊆ s.V j ∧
        (∀ x ∈ W k, ∀ y ∈ W k, dist x y ≤ r') ∧ q k.castSucc ∈ W k ∧ q k.succ ∈ W k :=
    fun j ↦
      let h := exists_open_connected_mesh_chain (s.hV j).1 (s.hV j).2.1 hr'
        (s.hV j).2.2.2.2.1 (s.hV j).2.2.2.2.2
      ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose_spec⟩
  let m : Fin s.N → ℕ := fun j ↦ (raw j).1
  let M : ℕ := Finset.univ.sup m
  let j₀ : Fin s.N := ⟨0, s.hN⟩
  have hM : 0 < M := lt_of_lt_of_le (raw j₀).2.1 (Finset.le_sup (f := m) (Finset.mem_univ j₀))
  let padded : ∀ j : Fin s.N, PSigma fun q' : Fin (M + 1) → X => PSigma fun W' : Fin M → Set X =>
      q' 0 = s.p j.castSucc ∧ q' (Fin.last M) = s.p j.succ ∧
      ∀ k : Fin M, IsOpen (W' k) ∧ IsConnected (W' k) ∧ W' k ⊆ s.V j ∧
        (∀ x ∈ W' k, ∀ y ∈ W' k, dist x y ≤ r') ∧ q' k.castSucc ∈ W' k ∧ q' k.succ ∈ W' k :=
    fun j ↦
      let rj := raw j
      let hpad := pad_mesh_chain rj.2.1 (Finset.le_sup (f := m) (Finset.mem_univ j))
        rj.2.2.1 rj.2.2.2.1 rj.2.2.2.2.1 rj.2.2.2.2.2.1 rj.2.2.2.2.2.2
      ⟨hpad.choose, hpad.choose_spec.choose, hpad.choose_spec.choose_spec⟩
  let N' : ℕ := s.N * M
  have hN' : 0 < N' := Nat.mul_pos s.hN hM
  let p' : Fin (N' + 1) → X := fun i ↦
    if hi : i.val < N' then
      (padded ⟨i.val / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ hi)⟩).1
        ⟨i.val % M, Nat.lt_succ_of_lt (Nat.mod_lt i.val hM)⟩
    else b
  let V' : Fin N' → Set X := fun i ↦
    (padded ⟨i.val / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ i.isLt)⟩).2.1
      ⟨i.val % M, Nat.mod_lt i.val hM⟩
  have hp'0 : p' 0 = a := by
    dsimp only [p']
    split_ifs with h0
    · have hq := (padded ⟨0 / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ hN')⟩).2.2.1
      simpa [Nat.zero_div, Nat.zero_mod, s.hp0] using hq
    · exact absurd hN' (by simpa using h0)
  have hp'N : p' (Fin.last N') = b := by
    dsimp only [p', Fin.last]
    split_ifs with hN
    · exact absurd hN (lt_irrefl N')
    · rfl
  have hV' : ∀ i : Fin N', IsOpen (V' i) ∧ IsConnected (V' i) ∧ V' i ⊆ U₀ ∧
      (∀ x ∈ V' i, ∀ y ∈ V' i, dist x y ≤ r') ∧ p' i.castSucc ∈ V' i ∧ p' i.succ ∈ V' i := by
    intro i
    let j : Fin s.N := ⟨i.val / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ i.isLt)⟩
    let k : Fin M := ⟨i.val % M, Nat.mod_lt i.val hM⟩
    have hjk := (padded j).2.2.2.2 k
    refine ⟨hjk.1, hjk.2.1, hjk.2.2.1.trans (s.hV j).2.2.1, hjk.2.2.2.1, ?_, ?_⟩
    · have hcast : p' i.castSucc = (padded j).1 k.castSucc := by
        dsimp only [p']
        split_ifs with hi
        · rfl
        · exact absurd i.isLt hi
      rw [hcast]
      exact hjk.2.2.2.2.1
    · have hsucc : p' i.succ = (padded j).1 k.succ := by
        have hi_lt : i.val < s.N * M := i.isLt
        have hmod_lt : i.val % M < M := Nat.mod_lt i.val hM
        by_cases hk : i.val % M + 1 < M
        · have hi1_lt : i.val + 1 < N' := by
            have hdiv : i.val = M * (i.val / M) + i.val % M := (Nat.div_add_mod i.val M).symm
            have hj_lt : i.val / M + 1 ≤ s.N :=
              Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ hi_lt)
            change i.val + 1 < s.N * M
            nlinarith
          have hdiv1 : (i.val + 1) / M = i.val / M := by
            have hdiv : i.val = M * (i.val / M) + i.val % M := (Nat.div_add_mod i.val M).symm
            calc (i.val + 1) / M = (M * (i.val / M) + (i.val % M + 1)) / M := by
                  congr 1; omega
              _ = i.val / M := by
                  rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hk, add_zero]
          have hmod1 : (i.val + 1) % M = i.val % M + 1 := by
            have hdiv : i.val = M * (i.val / M) + i.val % M := (Nat.div_add_mod i.val M).symm
            calc (i.val + 1) % M = (M * (i.val / M) + (i.val % M + 1)) % M := by
                  congr 1; omega
              _ = (i.val % M + 1) % M := Nat.mul_add_mod_self_left _ _ _
              _ = i.val % M + 1 := Nat.mod_eq_of_lt hk
          dsimp only [p']
          split_ifs with hi1
          · have hj_eq : (⟨(i.succ).val / M, Nat.div_lt_of_lt_mul
                (mul_comm s.N M ▸ hi1)⟩ : Fin s.N) = j := by
              ext; simpa [Fin.val_succ] using hdiv1
            have hk_eq : (⟨(i.succ).val % M, Nat.lt_succ_of_lt
                (Nat.mod_lt (i.succ).val hM)⟩ : Fin (M + 1)) = k.succ := by
              ext; simpa [Fin.val_succ] using hmod1
            rw [hj_eq, hk_eq]
          · exact absurd (by simpa [Fin.val_succ] using hi1_lt) hi1
        · have hk_eq : i.val % M + 1 = M := by omega
          have hlast_val : k.succ = Fin.last M := Fin.ext hk_eq
          rw [hlast_val, (padded j).2.2.2.1]
          have hi1_eq : i.val + 1 = (i.val / M + 1) * M := by
            have hdiv : i.val = (i.val / M) * M + i.val % M := by
              rw [mul_comm]; exact (Nat.div_add_mod i.val M).symm
            nlinarith
          by_cases htop : i.val + 1 = N'
          · have hjsucc : j.succ = Fin.last s.N := by
              ext
              dsimp [j, Fin.succ, Fin.last]
              have : (i.val / M + 1) * M = s.N * M := hi1_eq.symm.trans htop
              exact Nat.mul_right_cancel hM this
            dsimp only [p']
            split_ifs with hi1
            · exfalso
              have hval : (i.succ).val = i.val + 1 := Fin.val_succ i
              omega
            · rw [hjsucc, s.hpN]
          · have hi1_lt : i.val + 1 < N' := by
              have hdiv : i.val = (i.val / M) * M + i.val % M := by
                rw [mul_comm]; exact (Nat.div_add_mod i.val M).symm
              have hj_lt : i.val / M + 1 ≤ s.N :=
                Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ hi_lt)
              have hle : i.val + 1 ≤ s.N * M := by nlinarith
              exact lt_of_le_of_ne hle htop
            have hdiv1 : (i.val + 1) / M = i.val / M + 1 := by
              rw [hi1_eq, Nat.mul_div_cancel _ hM]
            have hmod1 : (i.val + 1) % M = 0 := by
              rw [hi1_eq, Nat.mul_mod_left]
            dsimp only [p']
            split_ifs with hi1
            · have h0 : (⟨(i.succ).val % M, Nat.lt_succ_of_lt
                  (Nat.mod_lt (i.succ).val hM)⟩ : Fin (M + 1)) = 0 := by
                ext; simpa [Fin.val_succ] using hmod1
              rw [h0, (padded _).2.2.1]
              have hj_eq : (⟨(i.succ).val / M, Nat.div_lt_of_lt_mul
                  (mul_comm s.N M ▸ hi1)⟩ : Fin s.N).castSucc = j.succ := by
                ext; simpa [Fin.val_succ] using hdiv1
              rw [hj_eq]
            · exact absurd (by simpa [Fin.val_succ] using hi1_lt) hi1
      rw [hsucc]
      exact hjk.2.2.2.2.2
  exact
    { M := M
      hM := hM
      next := ⟨N', hN', p', V', hp'0, hp'N, hV'⟩
      hN_eq := rfl
      hV_sub := fun i ↦ (padded ⟨i.val / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ i.isLt)⟩).2.2.2.2
        ⟨i.val % M, Nat.mod_lt i.val hM⟩ |>.2.2.1 }

private lemma half_pow_pos (k : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity

private noncomputable def stageSeq {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {U₀ : Set X} (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀)
    {a b : X} (ha : a ∈ U₀) (hb : b ∈ U₀) :
    (k : ℕ) → MeshStage X U₀ a b ((1 / 2 : ℝ) ^ (k + 1))
  | 0 => initialMeshStage hU₀o hU₀c ha hb (half_pow_pos 0)
  | k + 1 => (refineMeshStage (stageSeq hU₀o hU₀c ha hb k) (half_pow_pos (k + 1))).next

private noncomputable def unitIdx (N : ℕ) (hN : 0 < N) (t : unitInterval) : Fin N :=
  ⟨min (N - 1) ⌊(N : ℝ) * t⌋₊, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)⟩

private lemma unitIdx_zero {N : ℕ} (hN : 0 < N) : unitIdx N hN 0 = ⟨0, hN⟩ := by
  ext
  simp [unitIdx]

private lemma unitIdx_one {N : ℕ} (hN : 0 < N) :
    unitIdx N hN 1 = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  ext
  simp [unitIdx]

private lemma unitIdx_mul_div {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (t : unitInterval) :
    (unitIdx (N * M) (Nat.mul_pos hN hM) t).val / M = (unitIdx N hN t).val := by
  rcases lt_or_eq_of_le t.property.2 with ht1 | ht1
  · have hfloor1 : ⌊(N : ℝ) * t⌋₊ < N := by
      refine (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) t.property.1)).mpr ?_
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      nlinarith
    have hNM_pos : 0 < N * M := Nat.mul_pos hN hM
    have hfloor2 : ⌊((N * M : ℕ) : ℝ) * t⌋₊ < N * M := by
      refine (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg (N * M)) t.property.1)).mpr ?_
      have hpos : (0 : ℝ) < (N * M : ℕ) := Nat.cast_pos.mpr hNM_pos
      nlinarith
    have h1 : (unitIdx N hN t).val = ⌊(N : ℝ) * t⌋₊ := min_eq_right (by omega)
    have h2 : (unitIdx (N * M) hNM_pos t).val = ⌊((N * M : ℕ) : ℝ) * t⌋₊ :=
      min_eq_right (by omega)
    rw [h1, h2]
    set a := ⌊(N : ℝ) * t⌋₊
    set b := ⌊((N * M : ℕ) : ℝ) * t⌋₊
    have ha_le : (a : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.property.1)
    have hlt_a1 : (N : ℝ) * t < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hlo_R : ((a * M : ℕ) : ℝ) ≤ ((N * M : ℕ) : ℝ) * t := by
      push_cast
      nlinarith
    have hhi_R : ((N * M : ℕ) : ℝ) * t < ((a * M + M : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hlo : a * M ≤ b := Nat.le_floor hlo_R
    have hhi : b < a * M + M :=
      (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg (N * M)) t.property.1)).mpr hhi_R
    have hb_eq : b = M * a + (b - a * M) := by rw [mul_comm]; omega
    rw [hb_eq, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), add_zero]
  · have ht_one : t = 1 := Subtype.ext ht1
    subst ht_one
    rw [unitIdx_one, unitIdx_one]
    rcases N with _ | n
    · exact absurd hN (lt_irrefl 0)
    rcases M with _ | m
    · exact absurd hM (lt_irrefl 0)
    change ((n + 1) * (m + 1) - 1) / (m + 1) = n
    have hrew : (n + 1) * (m + 1) - 1 = (m + 1) * n + m := by
      calc (n + 1) * (m + 1) - 1 = (n * (m + 1) + (m + 1)) - 1 := by ring_nf
        _ = (m + 1) * n + m := by rw [mul_comm n (m + 1)]; omega
    rw [hrew, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (Nat.lt_succ_self m), add_zero]

private lemma unitIdx_adj {N : ℕ} (hN : 0 < N) {s t : unitInterval} (hst : (s : ℝ) ≤ (t : ℝ))
    (hdiff : (t : ℝ) - (s : ℝ) < 1 / (N : ℝ)) :
    (unitIdx N hN s).val ≤ (unitIdx N hN t).val ∧
        (unitIdx N hN t).val ≤ (unitIdx N hN s).val + 1 := by
  refine ⟨?_, ?_⟩
  · refine min_le_min le_rfl (Nat.floor_mono ?_)
    exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg N)
  · by_cases hs : (unitIdx N hN s).val = N - 1
    · rw [hs]
      exact le_trans (min_le_left _ _) (Nat.le_succ _)
    · have hfl_lt : ⌊(N : ℝ) * s⌋₊ < N - 1 := by
        dsimp only [unitIdx] at hs
        have hle := min_le_left (N - 1) ⌊(N : ℝ) * s⌋₊
        have hlt : min (N - 1) ⌊(N : ℝ) * s⌋₊ < N - 1 := lt_of_le_of_ne hle hs
        rcases min_cases (N - 1) ⌊(N : ℝ) * s⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
        · omega
        · omega
      have hs_eq : (unitIdx N hN s).val = ⌊(N : ℝ) * s⌋₊ := min_eq_right hfl_lt.le
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hNt_lt : (N : ℝ) * t < (⌊(N : ℝ) * s⌋₊ : ℝ) + 2 := by
        have h1 : (N : ℝ) * s < (⌊(N : ℝ) * s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (N : ℝ) * ((t : ℝ) - (s : ℝ)) < 1 := by
          calc (N : ℝ) * ((t : ℝ) - (s : ℝ)) < (N : ℝ) * (1 / (N : ℝ)) :=
                mul_lt_mul_of_pos_left hdiff hNpos
            _ = 1 := mul_one_div_cancel hNpos.ne'
        linarith
      have hfl_t : ⌊(N : ℝ) * t⌋₊ < ⌊(N : ℝ) * s⌋₊ + 2 := by
        refine (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) t.property.1)).mpr ?_
        push_cast
        exact hNt_lt
      calc (unitIdx N hN t).val ≤ ⌊(N : ℝ) * t⌋₊ := min_le_right _ _
        _ ≤ ⌊(N : ℝ) * s⌋₊ + 1 := by omega
        _ = (unitIdx N hN s).val + 1 := by rw [hs_eq]

theorem isPathConnected_of_isOpen_isConnected_of_complete
    {X : Type*} [MetricSpace X] [CompleteSpace X] [LocallyConnectedSpace X]
    {W : Set X} (hWo : IsOpen W) (hWc : IsConnected W) : IsPathConnected W := by
  obtain ⟨a, haW⟩ := hWc.nonempty
  refine ⟨a, haW, fun b hbW ↦ ?_⟩
  obtain ⟨U₀, hU₀o, hU₀c, haU₀, hbU₀, hU₀cl⟩ :=
    exists_isOpen_isConnected_closure_subset hWo hWc haW hbW
  let stage := stageSeq hU₀o hU₀c haU₀ hbU₀
  let idx : (k : ℕ) → unitInterval → Fin (stage k).N :=
    fun k t ↦ unitIdx (stage k).N (stage k).hN t
  let f : ℕ → unitInterval → X := fun k t ↦ (stage k).p (idx k t).castSucc
  have hf_mem : ∀ k t, f k t ∈ (stage k).V (idx k t) :=
    fun k t ↦ ((stage k).hV (idx k t)).2.2.2.2.1
  have hnest_step : ∀ k t, (stage (k + 1)).V (idx (k + 1) t) ⊆ (stage k).V (idx k t) := by
    intro k t
    let step := refineMeshStage (stage k) (half_pow_pos (k + 1))
    have hsub := step.hV_sub (idx (k + 1) t)
    have hdiv : (idx (k + 1) t).val / step.M = (idx k t).val := by
      dsimp only [idx]
      have hNeq : (stage (k + 1)).N = (stage k).N * step.M := step.hN_eq
      have hidx_eq : (unitIdx (stage (k + 1)).N (stage (k + 1)).hN t).val =
          (unitIdx ((stage k).N * step.M) (Nat.mul_pos (stage k).hN step.hM) t).val := by
        simp only [unitIdx, hNeq]
      rw [hidx_eq]
      exact unitIdx_mul_div (stage k).hN step.hM t
    have hfin : (⟨(idx (k + 1) t).val / step.M,
        Nat.div_lt_of_lt_mul (mul_comm (stage k).N step.M ▸ step.hN_eq ▸ (idx (k + 1) t).isLt)⟩ :
        Fin (stage k).N) = idx k t :=
      Fin.ext hdiv
    rw [hfin] at hsub
    exact hsub
  have hnest : ∀ k m t, k ≤ m → f m t ∈ (stage k).V (idx k t) := by
    intro k m t hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    have hVsub : (stage (k + d)).V (idx (k + d) t) ⊆ (stage k).V (idx k t) := by
      induction d with
      | zero => exact Subset.rfl
      | succ d ih => exact (hnest_step (k + d) t).trans ih
    exact hVsub (hf_mem (k + d) t)
  have hconv : ∀ t : unitInterval,
      ∃ x : X, Filter.Tendsto (fun k ↦ f k t) Filter.atTop (nhds x) := by
    intro t
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    have hmV := hnest K m t hm
    have hnV := hnest K n t hn
    exact lt_of_le_of_lt (((stage K).hV (idx K t)).2.2.2.1 _ hmV _ hnV)
      (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ K)) hK)
  let γFun : unitInterval → X := fun t ↦ Classical.choose (hconv t)
  have hlim : ∀ t : unitInterval, Filter.Tendsto (fun k ↦ f k t) Filter.atTop (nhds (γFun t)) :=
    fun t ↦ Classical.choose_spec (hconv t)
  have h0 : γFun 0 = a := by
    have hf0 : ∀ k, f k 0 = a := fun k ↦ by
      dsimp only [f, idx]
      have h0_cast : (⟨0, (stage k).hN⟩ : Fin (stage k).N).castSucc = 0 := rfl
      rw [unitIdx_zero, h0_cast, (stage k).hp0]
    exact tendsto_nhds_unique (hlim 0) (by simp [hf0])
  have h1 : γFun 1 = b := by
    have hdist1 : ∀ k, dist (f k 1) b ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      have hk1 : f k 1 ∈ (stage k).V (idx k 1) := hf_mem k 1
      have hidx1 : idx k 1 = ⟨(stage k).N - 1, Nat.sub_lt (stage k).hN zero_lt_one⟩ :=
        unitIdx_one (stage k).hN
      have hbV : b ∈ (stage k).V (idx k 1) := by
        have hsucc : (⟨(stage k).N - 1, Nat.sub_lt (stage k).hN zero_lt_one⟩ :
            Fin (stage k).N).succ = Fin.last (stage k).N := by
          ext
          simp only [Fin.val_succ, Fin.val_last]
          have := (stage k).hN
          omega
        have hp_mem : (stage k).p (Fin.last (stage k).N) ∈ (stage k).V (idx k 1) := by
          rw [hidx1, ← hsucc]
          exact ((stage k).hV _).2.2.2.2.2
        rwa [(stage k).hpN] at hp_mem
      exact ((stage k).hV (idx k 1)).2.2.2.1 _ hk1 _ hbV
    have htend0 : Filter.Tendsto (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)
    have htendb : Filter.Tendsto (fun k ↦ f k 1) Filter.atTop (nhds b) :=
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ dist_nonneg) hdist1 htend0)
    exact tendsto_nhds_unique (hlim 1) htendb
  have hmemW : ∀ t : unitInterval, γFun t ∈ W := fun t ↦
    hU₀cl (mem_closure_of_tendsto (hlim t) (Filter.Eventually.of_forall fun k ↦
      ((stage k).hV (idx k t)).2.2.1 (hf_mem k t)))
  have hcont : Continuous γFun := by
    rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let δ : ℝ := 1 / ((stage k).N : ℝ)
    have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr (stage k).hN)
    refine ⟨δ, hδ, fun t hts ↦ ?_⟩
    have hdist_le : ∀ m ≥ k, dist (f m t) (f m s) ≤ (1 / 2 : ℝ) ^ k := by
      intro m hm
      have hadj : ∀ u v : unitInterval, (u : ℝ) ≤ (v : ℝ) → (v : ℝ) - (u : ℝ) < δ →
          dist (f m u) (f m v) ≤ (1 / 2) ^ k := by
        intro u v huv hvud
        obtain ⟨hle, hadj1⟩ := unitIdx_adj (stage k).hN huv hvud
        change (idx k u).val ≤ (idx k v).val at hle
        change (idx k v).val ≤ (idx k u).val + 1 at hadj1
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hidx_eq : idx k u = idx k v := Fin.ext heq
          have huV := hnest k m u hm
          have hvV := hnest k m v hm
          rw [hidx_eq] at huV
          calc dist (f m u) (f m v) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
                ((stage k).hV (idx k v)).2.2.2.1 _ huV _ hvV
            _ ≤ (1 / 2 : ℝ) ^ k :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
        · have hlt_val : (idx k u).val < (idx k v).val := hlt
          have hsucc_eq : (idx k v).val = (idx k u).val + 1 := by omega
          let z : X := (stage k).p (idx k u).succ
          have hz_u : z ∈ (stage k).V (idx k u) := ((stage k).hV (idx k u)).2.2.2.2.2
          have hz_v : z ∈ (stage k).V (idx k v) := by
            have hcast : (idx k u).succ = (idx k v).castSucc := Fin.ext hsucc_eq.symm
            dsimp only [z]
            rw [hcast]
            exact ((stage k).hV (idx k v)).2.2.2.2.1
          have huV := hnest k m u hm
          have hvV := hnest k m v hm
          calc dist (f m u) (f m v) ≤ dist (f m u) z + dist z (f m v) := dist_triangle _ _ _
            _ ≤ (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) :=
                add_le_add (((stage k).hV (idx k u)).2.2.2.1 _ huV _ hz_u)
                  (((stage k).hV (idx k v)).2.2.2.1 _ hz_v _ hvV)
            _ = (1 / 2 : ℝ) ^ k := by ring
      rcases le_total (s : ℝ) (t : ℝ) with hst | hts_le
      · rw [dist_comm]
        have hsub : (t : ℝ) - (s : ℝ) < δ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at hts
          exact hts
        exact hadj s t hst hsub
      · have hsub : (s : ℝ) - (t : ℝ) < δ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts_le)]
            at hts
          exact hts
        exact hadj t s hts_le hsub
    have hlim_dist : Filter.Tendsto (fun m ↦ dist (f m t) (f m s)) Filter.atTop
        (nhds (dist (γFun t) (γFun s))) := (hlim t).dist (hlim s)
    have hle_lim : dist (γFun t) (γFun s) ≤ (1 / 2 : ℝ) ^ k :=
      le_of_tendsto hlim_dist (Filter.eventually_atTop.mpr ⟨k, hdist_le⟩)
    exact lt_of_le_of_lt hle_lim hk
  exact ⟨⟨⟨γFun, hcont⟩, h0, h1⟩, hmemW⟩

theorem isPathConnected_of_isOpen_isConnected
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [LocallyConnectedSpace X] {W : Set X} (hWo : IsOpen W) (hWc : IsConnected W) :
    IsPathConnected W := by
  let m : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : CompleteSpace X := @complete_of_compact X m.toUniformSpace ‹CompactSpace X›
  exact @isPathConnected_of_isOpen_isConnected_of_complete X m
    (@complete_of_compact X m.toUniformSpace ‹CompactSpace X›)
    ‹LocallyConnectedSpace X› W hWo hWc

end LocallyConnectedSpace
end MooreTheorem


end
section
open OMA.S_mo_313319
open Set Filter Topology

namespace Branch
variable {X : Type*} [MetricSpace X]

structure Witness (X : Type*) [MetricSpace X] where
  n : ℕ
  f : Fin n → X → X
  cf : ∀ i, Continuous (f i)
  cover : ∀ x, ∃ i y, f i y = x
  d : X → X → ℝ
  cd : Continuous (Function.uncurry d)
  pos : ∀ x y, 0 ≤ d x y
  refl : ∀ x, d x x = 0
  shrink : ∀ i x y, 0 < d x y → d (f i x) (f i y) < d x y
  same : ∀ i x y, d x y = 0 → f i x = f i y

lemma singletonCase [Nonempty X] (h : Subsingleton X) : IsTopologicalFractal X := by
  let x := Classical.arbitrary X
  refine ⟨1, fun _ => id, fun _ => continuous_id, eq_univ_of_forall ?_, ?_⟩
  · intro a
    exact mem_iUnion.mpr ⟨0, a, rfl⟩
  · intro g
    refine ⟨x, Subset.antisymm (fun y _ => mem_singleton_iff.mpr (h.elim y x)) ?_⟩
    exact fun a _ => mem_iInter.mpr fun n => ⟨x, h.elim _ _⟩

lemma conclude [CompactSpace X] [Nonempty X] (W : Witness X) : IsTopologicalFractal X := by
  classical
  refine ⟨W.n, W.f, W.cf, eq_univ_of_forall ?_, ?_⟩
  · intro x
    obtain ⟨i, y, hy⟩ := W.cover x
    exact mem_iUnion.mpr ⟨i, y, hy⟩
  let T (i : Fin W.n) (p : X × X) := (W.f i p.1, W.f i p.2)
  have ht (i) : Continuous (T i) :=
    ((W.cf i).comp continuous_fst).prodMk ((W.cf i).comp continuous_snd)
  let B : ℕ → Set (X × X) := Nat.rec univ (fun _ b => ⋃ i, T i '' b)
  have compactB (n) : IsCompact (B n) := by
    induction n with
    | zero => exact isCompact_univ
    | succ n ih => exact isCompact_iUnion fun i => ih.image (ht i)
  have nestedB (n) : B (n+1) ⊆ B n := by
    induction n with
    | zero => exact subset_univ _
    | succ n ih => exact iUnion_mono fun _ => image_mono ih
  let L := ⋂ n, B n
  have lift (p : X × X) (hp : p ∈ L) : ∃ i q, q ∈ L ∧ T i q = p := by
    let A (n : ℕ) := {z : Fin W.n × (X × X) | z.2 ∈ B n ∧ T z.1 z.2 = p}
    have ct : Continuous (fun z : Fin W.n × (X × X) => T z.1 z.2) :=
      continuous_prod_of_discrete_left.mpr ht
    have closedA (n) : IsClosed (A n) :=
      ((compactB n).isClosed.preimage continuous_snd).inter (isClosed_eq ct continuous_const)
    have neA (n) : (A n).Nonempty := by
      obtain ⟨i,q,hq,he⟩ := mem_iUnion.mp (show p ∈ ⋃ i, T i '' B n from mem_iInter.mp hp (n+1))
      exact ⟨(i,q),hq,he⟩
    obtain ⟨⟨i,q⟩,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      A (fun n _ h => ⟨nestedB n h.1, h.2⟩) neA (closedA 0).isCompact closedA
    exact ⟨i,q,mem_iInter.mpr (fun n => (mem_iInter.mp hz n).1), (mem_iInter.mp hz 0).2⟩
  have diag (p : X × X) (hp : p ∈ L) : p.1 = p.2 := by
    have cl : IsClosed L := isClosed_iInter fun n => (compactB n).isClosed
    obtain ⟨m, hm, hmax⟩ := cl.isCompact.exists_isMaxOn ⟨p, hp⟩ W.cd.continuousOn
    obtain ⟨i, q, hq, rfl⟩ := lift m hm
    have hzero : W.d (W.f i q.1) (W.f i q.2) ≤ 0 := by
      rcases (W.pos q.1 q.2).eq_or_lt with h | h
      · have he := W.same i q.1 q.2 h.symm
        rw [he, W.refl]
      · exact False.elim ((W.shrink i _ _ h).not_ge (hmax hq))
    obtain ⟨j, r, hr, rfl⟩ := lift p hp
    exact W.same j _ _ (le_antisymm ((show W.d r.1 r.2 ≤ W.d (W.f i q.1) (W.f i q.2)
      from hmax hr).trans hzero) (W.pos _ _))
  have memB (g : ℕ → Fin W.n) (m : ℕ) (a b : X) :
      (comp W.f g m a, comp W.f g m b) ∈ B (m+1) := by
    have shift (g : ℕ → Fin W.n) (m : ℕ) (a : X) :
        comp W.f g (m+1) a = W.f (g 0) (comp W.f (fun k => g (k+1)) m a) := by
      induction m generalizing a with
      | zero => rfl
      | succ m ih => exact ih _
    induction m generalizing g with
    | zero => exact mem_iUnion.mpr ⟨g 0, (a,b), mem_univ _, rfl⟩
    | succ m ih =>
      rw [shift, shift]
      exact mem_iUnion.mpr ⟨g 0, _, ih (fun k => g (k+1)), rfl⟩
  intro g
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-313319.R1.H2.lean (via LTS Wiki)
  have cont (m) : Continuous (comp W.f g m) := by
    induction m with
    | zero => exact W.cf _
    | succ m ih => exact ih.comp (W.cf _)
  let K (m) := range (comp W.f g m)
  have nested (m) : K (m+1) ⊆ K m := by
    rintro _ ⟨y,rfl⟩
    exact ⟨W.f (g (m+1)) y,rfl⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K nested (fun _ => range_nonempty _) (isCompact_range (cont 0))
    (fun m => (isCompact_range (cont m)).isClosed)
  refine ⟨x, Subset.antisymm ?_ (singleton_subset_iff.mpr hx)⟩
  intro y hy
  apply mem_singleton_iff.mpr
  apply diag (y,x)
  apply mem_iInter.mpr
  intro m
  obtain ⟨a, rfl⟩ := mem_iInter.mp hy m
  obtain ⟨b, rfl⟩ := mem_iInter.mp hx m
  exact nestedB m (memB g m a b)

end Branch
end
section
open Set Filter Topology Function
open scoped unitInterval NNReal
namespace Branch
variable {X : Type*} [MetricSpace X]

def Lip (f : I → ℝ) : Prop := ∃ K : ℝ, ∀ x y, |f x - f y| ≤ K * |(x:ℝ) - y|

lemma nearLip (f : I → ℝ) (hf : Continuous f) (s : Set I) (hs : s.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : I → ℝ, Continuous g ∧ Lip g ∧ EqOn g f s ∧ ∀ x, |g x - f x| ≤ ε := by
  classical
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨B,hB⟩ := Metric.isBounded_iff.mp (isCompact_range hf).isBounded
  obtain ⟨C,hC⟩ := ((hs.prod hs).image (fun z : I × I =>
    dist (f z.1) (f z.2) / dist z.1 z.2)).bddAbove
  let K := max 0 (max C (B/δ))
  have hk : 0 ≤ K := le_max_left _ _
  let e (x : I) : ℝ := if x ∈ s then 0 else ε
  have he x : 0 ≤ e x := by unfold e; split <;> linarith
  have hel x : e x ≤ ε := by unfold e; split <;> linarith
  have hh (x y : I) : dist (f x) (f y) ≤ K * dist x y + e x + e y := by
    by_cases h : δ ≤ dist x y
    · have h1 : B / δ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
      have h2 := (div_le_iff₀ hδ).mp h1
      have h3 := hB (mem_range_self x) (mem_range_self y)
      linarith [he x, he y, mul_le_mul_of_nonneg_left h hk]
    have h1 := hc (a := x) (b := y) (lt_of_not_ge h)
    have h2 : 0 ≤ K * dist x y := mul_nonneg hk dist_nonneg
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · by_cases hxy : x = y
        · subst y; simp only [dist_self]; linarith [he x]
        have h3 : dist (f x) (f y) / dist x y ≤ C := hC ⟨(x,y),⟨hx,hy⟩,rfl⟩
        have h4 : C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
        linarith [(div_le_iff₀ (dist_pos.mpr hxy)).mp (h3.trans h4), he x, he y]
      · have heq : e y = ε := if_neg hy
        linarith [he x]
    · have heq : e x = ε := if_neg hx
      linarith [he y]
  let F (x y : I) := f y - e y - K * dist x y
  have ub (x y : I) : F x y ≤ f x + e x := by
    have h := hh y x
    rw [Real.dist_eq, dist_comm y x] at h
    unfold F
    linarith [le_abs_self (f y - f x)]
  let g (x : I) := ⨆ y, F x y
  have ge (x y : I) : F x y ≤ g x :=
    le_ciSup (show BddAbove (range (F x)) from ⟨f x + e x, forall_mem_range.mpr (ub x)⟩) y
  have bound (x : I) : |g x - f x| ≤ e x := by
    have h : g x ≤ f x + e x := ciSup_le (ub x)
    have l := ge x x
    simp only [F, dist_self, mul_zero, sub_zero] at l
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have diff (x y : I) : g x ≤ g y + K * dist x y := by
    apply ciSup_le
    intro z
    have a := ge y z
    unfold F at *
    have hx := dist_triangle y x z
    rw [dist_comm y x] at hx
    linarith [mul_le_mul_of_nonneg_left hx hk]
  have lip : LipschitzWith ⟨K,hk⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    have h := diff y x
    rw [dist_comm] at h
    exact abs_le.mpr ⟨by change -(K * dist x y) ≤ _; linarith,
      by change _ ≤ K * dist x y; linarith [diff x y]⟩
  refine ⟨g, lip.continuous, ⟨K, fun x y => ?_⟩, ?_, fun x => (bound x).trans (hel x)⟩
  · have h := lip.dist_le_mul x y; rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at h; exact h
  intro x hx
  have a := bound x
  simpa [e, hx, sub_eq_zero] using a

structure Road (X : Type*) [MetricSpace X] where
  p : I → X
  cp : Continuous p
  ip : Injective p

lemma improve (a : Road X) (s : Set X) (hs : IsClosed s)
    (hi : (a.p ⁻¹' s).Finite) (f : C(X,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X,ℝ), EqOn g f s ∧ Lip (g ∘ a.p) ∧ ∀ x, |g x - f x| ≤ ε := by
  classical
  obtain ⟨b,hb,lb,he,hd⟩ := nearLip (f ∘ a.p) (f.continuous.comp a.cp) _ hi hε
  let k := invFun a.p
  have hk : LeftInverse k a.p := leftInverse_invFun a.ip
  let d (x : X) := if x ∈ s then (0 : ℝ) else b (k x) - f x
  have ds (x) (hx : x ∈ s) : d x = 0 := if_pos hx
  have da (t) : d (a.p t) = b t - f (a.p t) := by
    by_cases h : a.p t ∈ s
    · rw [ds _ h, he (show t ∈ a.p ⁻¹' s from h)]
      exact (sub_self _).symm
    simp [d, h, hk t]
  have emb := a.cp.isClosedEmbedding a.ip
  have cd : ContinuousOn d (s ∪ range a.p) := by
    apply ContinuousOn.union_of_isClosed _ _ hs emb.isClosed_range
    · exact continuousOn_const.congr (fun x hx => ds x hx)
    · rw [← image_univ, emb.isInducing.continuousOn_image_iff]
      exact (hb.sub (f.continuous.comp a.cp)).continuousOn.congr (fun x _ => da x)
  let D : C(↥(s ∪ range a.p), ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp cd⟩
  have bD (x : ↥(s ∪ range a.p)) : D x ∈ Icc (-ε) ε := by
    change d x.val ∈ Icc (-ε) ε
    rcases x.property with hx | ⟨t, ht⟩
    · rw [ds _ hx]; exact ⟨by linarith,hε.le⟩
    rw [← ht, da]
    exact abs_le.mp (hd t)
  obtain ⟨E, hE, hED⟩ := D.exists_extension_forall_mem_of_isClosedEmbedding bD
    (nonempty_Icc.mpr (by linarith)) (hs.union emb.isClosed_range).isClosedEmbedding_subtypeVal
  have eq (x) (hx : x ∈ s ∪ range a.p) : E x = d x := congrFun hED ⟨x,hx⟩
  refine ⟨E + f, fun x hx => ?_, ?_, fun x => ?_⟩
  · change E x + f x = f x
    rw [eq x (Or.inl hx), ds _ hx, zero_add]
  · have ha : (⇑(E+f) ∘ a.p) = b := by
      ext t
      change E (a.p t) + f (a.p t) = b t
      rw [eq _ (Or.inr (mem_range_self _)), da, sub_add_cancel]
    rwa [ha]
  · change |E x + f x - f x| ≤ ε
    rw [add_sub_cancel_right]
    exact abs_le.mpr (hE x)

structure Roads (X : Type*) [MetricSpace X] where
  roads : Set (Road X)
  count : roads.Countable
  cross : ∀ a ∈ roads, ∀ b ∈ roads, a ≠ b → (a.p ⁻¹' range b.p).Finite

def Roads.Reg (R : Roads X) (f : X → ℝ) := ∀ a ∈ R.roads, Lip (f ∘ a.p)

lemma regularApprox [CompactSpace X] (R : Roads X) (a : Road X) (ha : a ∈ R.roads)
    (f : C(X,ℝ)) (hl : Lip (f ∘ a.p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℝ, Continuous g ∧ R.Reg g ∧ EqOn g f (range a.p) ∧ ∀ x, |g x - f x| ≤ ε := by
  classical
  obtain ⟨r, hr⟩ := R.count.exists_eq_range ⟨a,ha⟩
  have mem n : r n ∈ R.roads := hr.symm ▸ mem_range_self n
  let s (n : ℕ) := range a.p ∪ ⋃ i ∈ Iio n, range (r i).p
  have cs n : IsClosed (s n) := (isCompact_range a.cp).isClosed.union
    ((finite_Iio n).isClosed_biUnion (fun i _ => (isCompact_range (r i).cp).isClosed))
  let ok (n : ℕ) (g : C(X,ℝ)) := Lip (g ∘ a.p) ∧ ∀ i < n, Lip (g ∘ (r i).p)
  let A (n : ℕ) := {g : C(X,ℝ) // ok n g}
  let c := ε/2
  have cp : 0 < c := half_pos hε
  have step (n) (g : A n) : ∃ k : A (n+1), EqOn k.val g.val (s n) ∧
      dist g.val k.val ≤ c * (1/2:ℝ)^n := by
    have hpos : 0 < c * (1/2:ℝ)^n := by positivity
    by_cases h : Lip (g.val ∘ (r n).p)
    · exact ⟨⟨g.val, g.property.1, fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
        · exact g.property.2 _ hi
        · exact h⟩, fun _ _ => rfl, (dist_self _).le.trans hpos.le⟩
    have hi : ((r n).p ⁻¹' s n).Finite := by
      simp only [s, preimage_union, preimage_iUnion]
      have na : r n ≠ a := fun e => h (e.symm ▸ g.property.1)
      refine (R.cross _ (mem n) _ ha na).union ((finite_Iio n).biUnion ?_)
      intro j hj
      exact R.cross _ (mem n) _ (mem j) (fun e => h (by rw [e]; exact g.property.2 _ hj))
    obtain ⟨k, he, hk, hd⟩ := improve (r n) (s n) (cs n) hi g.val hpos
    have keep (b : Road X) (hb : range b.p ⊆ s n) (l : Lip (g.val ∘ b.p)) :
        Lip (k ∘ b.p) := by
      have eq : (k ∘ b.p) = (g.val ∘ b.p) := funext fun i => he (hb (mem_range_self i))
      rwa [eq]
    refine ⟨⟨k,keep a subset_union_left g.property.1, fun i hi => ?_⟩,he,?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · exact keep (r i) (fun _ h => Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,h⟩⟩)) (g.property.2 i hi)
      exact hk
    rw [dist_comm, ContinuousMap.dist_le hpos.le]
    exact fun x => by rw [Real.dist_eq]; exact hd x
  choose next hn using step
  let seq (n : ℕ) : A n := Nat.rec (motive := A) ⟨f, hl, by simp⟩ next n
  let F (n : ℕ) := (seq n).val
  have hstep (n : ℕ) : dist (F n) (F (n+1)) ≤ c * (1/2:ℝ)^n := (hn n (seq n)).2
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num : (1/2:ℝ)<1) hstep)
  have fix (n : ℕ) : EqOn g (F n) (s n) := by
    intro x hx
    have ex (m : ℕ) (hm : n ≤ m) : F m x = F n x := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        have hx' : x ∈ s m := (union_subset_union_right _
          (biUnion_mono (Iio_subset_Iio hm) (fun i _ => Subset.rfl))) hx
        exact ((hn m (seq m)).1 hx').trans ih
    have t : Tendsto (fun m => F m x) atTop (𝓝 (g x)) :=
      ((continuous_eval_const x : Continuous (fun h : C(X,ℝ) => h x)).tendsto g).comp hg
    exact tendsto_nhds_unique t (tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨n, fun m hm => (ex m hm).symm⟩))
  refine ⟨g,g.continuous,?_,fun _ hx => fix 0 (Or.inl hx),fun x => ?_⟩
  · intro b hb
    obtain ⟨i,rfl⟩ := hr ▸ hb
    have e : g ∘ (r i).p = F (i+1) ∘ (r i).p := funext fun t =>
      fix _ (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Nat.lt_succ_self _,mem_range_self t⟩⟩))
    rw [e]
    exact (seq (i+1)).property.2 _ (Nat.lt_succ_self _)
  have hh := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (1/2:ℝ)<1) hstep hg 0
  have hb : dist g (F 0) ≤ ε := by rw [dist_comm]; unfold c at hh; norm_num at hh; linarith
  rw [← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist x).trans hb

noncomputable section
def line (s t : I) := Icc.convexComb s t
lemma lineZero (s t : I) : line s t 0 = s := Icc.convexComb_zero _ _
lemma lineOne (s t : I) : line s t 1 = t := Icc.convexComb_one _ _
lemma cline (s t : I) : Continuous (line s t) := Icc.continuous_convexComb _ _
lemma strictLine {s t : I} (h : s < t) : StrictMono (line s t) := by
  intro x y hxy
  change (line s t x : ℝ) < (line s t y : ℝ)
  simp only [line,Icc.coe_convexComb]
  nlinarith [show (s : ℝ) < t from h,show (x:ℝ) < y from hxy]
lemma lineMem {s t : I} (h : s < t) (x : I) : line s t x ∈ Icc s t := by
  have a : (0:I) ≤ x := x.property.1
  have b : x ≤ (1:I) := x.property.2
  exact ⟨by simpa only [lineZero] using (strictLine h).monotone a,
    by simpa only [lineOne] using (strictLine h).monotone b⟩

structure Gap (S : Set I) where
  l : I
  r : I
  lt : l < r
  left : l ∈ S
  right : r ∈ S
  free : ∀ t ∈ Ioo l r, t ∉ S

lemma Gap.separate {S} (g h : Gap S) (hne : g ≠ h) : g.r ≤ h.l ∨ h.r ≤ g.l := by
  by_contra! a
  have u : g.l = h.l := le_antisymm
    (le_of_not_gt fun b => h.free _ ⟨b,a.2⟩ g.left)
    (le_of_not_gt fun b => g.free _ ⟨b,a.1⟩ h.left)
  have v : g.r = h.r := le_antisymm
    (le_of_not_gt fun b => g.free _ ⟨a.2,b⟩ h.right)
    (le_of_not_gt fun b => h.free _ ⟨a.1,b⟩ g.right)
  cases g; cases h; simp_all

instance gapCount (S) : Countable (Gap S) := by
  have d : (univ : Set (Gap S)).PairwiseDisjoint (fun g => Ioo g.l g.r) := by
    intro g _ h _ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases g.separate h ne with a|a
    · exact (not_le.mpr (hy.1.trans hx.2)) a
    · exact (not_le.mpr (hx.1.trans hy.2)) a
  exact countable_univ_iff.mp (d.countable_of_isOpen (fun _ _ => isOpen_Ioo)
    (fun g _ => nonempty_Ioo.mpr g.lt))

def exc (a : ℕ → Road X) (n : ℕ) : Set I :=
  {0,1} ∪ (a n).p ⁻¹' (⋃ i ∈ Iio n, range (a i).p)
lemma closedExc (a : ℕ → Road X) (n : ℕ) : IsClosed (exc a n) :=
  ((finite_singleton (1 : I) |>.insert 0).isClosed).union (((finite_Iio n).isClosed_biUnion
    (fun i _ => (isCompact_range (a i).cp).isClosed)).preimage (a n).cp)
def piece (a : ℕ → Road X) (n : ℕ) (g : Gap (exc a n)) : Road X :=
  ⟨(a n).p ∘ line g.l g.r,(a n).cp.comp (cline _ _),(a n).ip.comp (strictLine g.lt).injective⟩
lemma pieceRange (a : ℕ → Road X) (n) (g : Gap (exc a n)) :
    range (piece a n g).p = (a n).p '' Icc g.l g.r := by
  change range ((a n).p ∘ line g.l g.r) = _
  rw [range_comp]
  congr 1
  refine Subset.antisymm (range_subset_iff.mpr (lineMem g.lt)) ?_
  simpa only [lineZero,lineOne] using intermediate_value_univ 0 1 (cline g.l g.r)
lemma pieceFinite (a : ℕ → Road X) (n m) (g : Gap (exc a n)) (h : Gap (exc a m))
    (ne : piece a n g ≠ piece a m h) (le : m ≤ n) :
    (range (piece a n g).p ∩ range (piece a m h).p).Finite := by
  rw [pieceRange, pieceRange]
  apply (finite_singleton ((a n).p g.r) |>.insert ((a n).p g.l)).subset
  rintro _ ⟨⟨s,hs,rfl⟩,t,ht,e⟩
  rcases hs.1.eq_or_lt with eq|l
  · exact Or.inl (congrArg _ eq.symm)
  rcases hs.2.eq_or_lt with eq|r
  · exact Or.inr (congrArg _ eq)
  rcases le.eq_or_lt with rfl|lt
  · have st := (a m).ip e
    subst t
    have ng : g ≠ h := fun e => ne (by rw [e])
    rcases g.separate h ng with b|b
    · exact False.elim (not_lt_of_ge (b.trans ht.1) r)
    · exact False.elim (not_lt_of_ge (ht.2.trans b) l)
  exact False.elim (g.free _ ⟨l,r⟩ (Or.inr (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨lt,⟨t,e⟩⟩⟩)))
def network (a : ℕ → Road X) : Roads X where
  roads := ⋃ n, range (piece a n)
  count := countable_iUnion fun _ => countable_range _
  cross := by
    intro b hb c hc ne
    obtain ⟨n,g,rfl⟩ := mem_iUnion.mp hb
    obtain ⟨m,h,rfl⟩ := mem_iUnion.mp hc
    have ff : (range (piece a n g).p ∩ range (piece a m h).p).Finite := by
      rcases le_total m n with l|l
      · exact pieceFinite a n m g h ne l
      · rw [inter_comm]; exact pieceFinite a m n h g ne.symm l
    exact (ff.preimage (piece a n g).ip.injOn).subset (fun t ht => ⟨mem_range_self _,ht⟩)

lemma spanGap {s t : I} {S : Set I} (cl : IsClosed S) (z : 0 ∈ S) (o : 1 ∈ S)
    (st : s < t) (h : ∀ v ∈ Ioo s t, v ∉ S) : ∃ g : Gap S, s ∈ Icc g.l g.r ∧ t ∈ Icc g.l g.r := by
  obtain ⟨l,hl⟩ := (cl.inter (isClosed_Iic (a:=s))).isCompact.exists_isGreatest ⟨0,z,s.property.1⟩
  obtain ⟨r,hr⟩ := (cl.inter (isClosed_Ici (a:=t))).isCompact.exists_isLeast ⟨1,o,t.property.2⟩
  have ls : l ≤ s := hl.1.2
  have tr : t ≤ r := hr.1.2
  have free : ∀ v ∈ Ioo l r, v ∉ S := by
    intro v hv vs
    apply h v _ vs
    exact ⟨lt_of_not_ge (fun b => hv.1.not_ge (hl.2 ⟨vs,b⟩)),
      lt_of_not_ge (fun b => hv.2.not_ge (hr.2 ⟨vs,b⟩))⟩
  exact ⟨⟨l,r,ls.trans_lt (st.trans_le tr),hl.1.1,hr.1.1,free⟩,
    ⟨ls,st.le.trans tr⟩,⟨ls.trans st.le,tr⟩⟩

def segmentIn (R : Roads X) (U : Set X) (x y : X) : Prop :=
  ∃ b ∈ R.roads, ∃ s t : I, b.p s = x ∧ b.p t = y ∧ MapsTo b.p (uIcc s t) U

def Walk (R : Roads X) (U : Set X) := Relation.ReflTransGen (segmentIn R U)

lemma Walk.symm {R : Roads X} {U : Set X} {x y : X} (h : Walk R U x y) : Walk R U y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨b,hb,s,t,eq1,eq2,hst⟩ := e
    exact Relation.ReflTransGen.head ⟨b,hb,t,s,eq2,eq1,by rwa [uIcc_comm]⟩ ih
lemma Walk.trans {R : Roads X} {U : Set X} {x y z : X} (h : Walk R U x y) (k : Walk R U y z) :
    Walk R U x z := Relation.ReflTransGen.trans h k
lemma gapWalk (a : ℕ → Road X) (n) {s t : I} {U : Set X} (st : s ≤ t)
    (h : ∀ v ∈ Ioo s t, v ∉ exc a n) (hu : MapsTo (a n).p (Icc s t) U) :
    Walk (network a) U ((a n).p s) ((a n).p t) := by
  rcases st.eq_or_lt with rfl|lt
  · exact .refl
  obtain ⟨g,u,v⟩ := spanGap (closedExc a n) (by simp [exc]) (by simp [exc]) lt h
  have sub : Icc g.l g.r ⊆ range (line g.l g.r) := by
    simpa only [lineZero,lineOne] using intermediate_value_univ 0 1 (cline g.l g.r)
  obtain ⟨i,rfl⟩ := sub u
  obtain ⟨j,rfl⟩ := sub v
  have m := (strictLine g.lt).monotone
  refine Relation.ReflTransGen.single ⟨piece a n g,mem_iUnion.mpr ⟨n,mem_range_self _⟩,i,j,rfl,rfl,?_⟩
  rw [uIcc_of_le ((strictLine g.lt).le_iff_le.mp st)]
  exact fun _ h => hu ⟨m h.1, m h.2⟩

lemma arcWalk (a : ℕ → Road X) {U : Set X} (uo : IsOpen U) (n : ℕ)
    (s t : I) (hu : MapsTo (a n).p (uIcc s t) U) :
    Walk (network a) U ((a n).p s) ((a n).p t) := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    let R := network a
    let p := (a n).p
    let A := ⋃ i ∈ Iio n, range (a i).p
    have ca : IsClosed A := (finite_Iio n).isClosed_biUnion
      (fun i _ => (isCompact_range (a i).cp).isClosed)
    refine isPreconnected_uIcc.induction₂ (fun x y => Walk R U (p x) (p y)) ?_
      (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) left_mem_uIcc right_mem_uIcc
    intro x hx
    have hi (i : ℕ) (il : i ∈ Iio n) :
        ∀ᶠ y in 𝓝 x, p y ∈ range (a i).p → Walk R U (p x) (p y) := by
      by_cases hh : p x ∈ range (a i).p
      · obtain ⟨w, hw⟩ := hh
        have hwU : (a i).p w ∈ U := hw.symm ▸ hu hx
        obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (uo.preimage (a i).cp) w hwU
        have e := ((a i).cp.isClosedEmbedding (a i).ip).isInducing
        obtain ⟨V,vo,ve⟩ := e.isOpen_iff.mp (Metric.isOpen_ball (x := w) (ε := r))
        have vx : p x ∈ V := by
          rw [← hw]; change w ∈ (a i).p ⁻¹' V
          rw [ve]; exact Metric.mem_ball_self hr
        filter_upwards [((vo.preimage (a n).cp).mem_nhds vx)] with y hy hyi
        obtain ⟨z, hz⟩ := hyi
        have hz' : z ∈ Metric.ball w r := by
          rw [← ve]; exact show (a i).p z ∈ V from hz.symm ▸ (show p y ∈ V from hy)
        rw [← hw, ← hz]
        apply ih i il
        intro v hv
        apply hb
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hz' ⊢
        rcases le_total w z with h|h
        · rw [uIcc_of_le h] at hv
          exact abs_lt.mpr ⟨by linarith [show (w:ℝ) ≤ v from hv.1],
            by linarith [show (v:ℝ) ≤ z from hv.2, (abs_lt.mp hz').2]⟩
        · rw [uIcc_of_ge h] at hv
          exact abs_lt.mpr ⟨by linarith [show (z:ℝ) ≤ v from hv.1, (abs_lt.mp hz').1],
            by linarith [show (v:ℝ) ≤ w from hv.2]⟩
      have hne : p x ∈ (range (a i).p)ᶜ := hh
      filter_upwards [(((isCompact_range (a i).cp).isClosed.isOpen_compl.preimage
        (a n).cp).mem_nhds hne)] with y hy
      exact fun h => False.elim (hy h)
    have ha : ∀ᶠ y in 𝓝 x, p y ∈ A → Walk R U (p x) (p y) := by
      filter_upwards [(finite_Iio n).eventually_all.mpr hi] with y h m
      obtain ⟨i,k,hi'⟩ := mem_iUnion₂.mp m
      exact h i k hi'
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp ha
    have away (v w : I) (b : v < w) (q : ∀ i ∈ Ioo v w, p i ∉ A) :
        ∀ i ∈ Ioo v w, i ∉ exc a n := by
      intro i h h'
      rcases h' with (h0|h1)|h'
      · change i = 0 at h0; subst i; exact h.1.not_ge v.property.1
      · change i = 1 at h1; subst i; exact h.2.not_ge w.property.2
      exact q i h h'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x hr)] with y hy hxy
    have inside := hu.mono_left (uIcc_subset_uIcc hx hy)
    have lift (z : I) (hz : z ∈ uIcc x y) (hz' : p z ∈ A) : Walk R U (p x) (p z) := by
      apply hb _ hz'
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hxy
      rw [Subtype.dist_eq, Real.dist_eq]
      rcases le_total x y with l|l
      · rw [uIcc_of_le l] at hz
        exact abs_lt.mpr ⟨by linarith [show (x:ℝ) ≤ z from hz.1],
          by linarith [show (z:ℝ) ≤ y from hz.2, (abs_lt.mp hxy).2]⟩
      rw [uIcc_of_ge l] at hz
      exact abs_lt.mpr ⟨by linarith [show (y:ℝ) ≤ z from hz.1, (abs_lt.mp hxy).1],
        by linarith [show (z:ℝ) ≤ x from hz.2]⟩
    have B := ((ca.preimage (a n).cp).inter (show IsClosed (uIcc x y) from isClosed_Icc)).isCompact
    rcases lt_trichotomy x y with xy|rfl|yx
    · rw [uIcc_of_le xy.le] at inside B lift
      by_cases h : (p ⁻¹' A ∩ Icc x y).Nonempty
      · obtain ⟨z,hz⟩ := B.exists_isGreatest h
        refine (lift z hz.1.2 hz.1.1).trans (gapWalk a n hz.1.2.2 ?_
          (inside.mono_left (Icc_subset_Icc_left hz.1.2.1)))
        intro w hw hw'
        have b := away z y (hw.1.trans hw.2) (fun u hu' hu'' =>
          hu'.1.not_ge (hz.2 ⟨hu'',hz.1.2.1.trans hu'.1.le,hu'.2.le⟩))
        exact b _ hw hw'
      exact gapWalk a n xy.le (away x y xy (fun _ hw h' =>
        h ⟨_,h',hw.1.le,hw.2.le⟩)) inside
    · exact .refl
    rw [uIcc_of_ge yx.le] at inside B lift
    by_cases h : (p ⁻¹' A ∩ Icc y x).Nonempty
    · obtain ⟨z,hz⟩ := B.exists_isLeast h
      refine (lift z hz.1.2 hz.1.1).trans (gapWalk a n hz.1.2.1 ?_
        (inside.mono_left (Icc_subset_Icc_right hz.1.2.2))).symm
      intro w hw hw'
      exact away y z (hw.1.trans hw.2) (fun u hu' hu'' =>
        hu'.2.not_ge (hz.2 ⟨hu'',hu'.1.le,hu'.2.le.trans hz.1.2.2⟩)) w hw hw'
    exact (gapWalk a n yx.le (away y x yx (fun _ hw h' =>
      h ⟨_,h',hw.1.le,hw.2.le⟩)) inside).symm

structure System (X : Type*) [MetricSpace X] extends Roads X where
  D : Set X
  dense : Dense D
  travel : ∀ {U : Set X}, IsOpen U → IsConnected U →
    ∀ {x y}, x ∈ D → y ∈ D → x ∈ U → y ∈ U → Walk toRoads U x y

lemma Walk.mono {R : Roads X} {U V : Set X} {x y : X} (h : Walk R U x y) (sub : U ⊆ V) :
    Walk R V x y := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨b,hb,s,t,e1,e2,hb'⟩ := e
    exact Relation.ReflTransGen.tail ih ⟨b,hb,s,t,e1,e2,hb'.mono_right sub⟩

lemma buildSystem [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] [Nontrivial X]
    (path : ∀ {U : Set X}, IsOpen U → IsConnected U →
      ∀ {x y}, x ∈ U → y ∈ U → x ≠ y → ∃ a : Road X, a.p 0 = x ∧ a.p 1 = y ∧
        range a.p ⊆ U) : Nonempty (System X) := by
  classical
  obtain ⟨D,dcount,dense⟩ := TopologicalSpace.exists_countable_dense X
  obtain ⟨B,bsub,bc,basis⟩ :=
    (TopologicalSpace.IsTopologicalBasis.isOpen_isPreconnected (α:=X)).exists_countable
  let J := {z : (Set X) × X × X | z.1 ∈ B ∧ z.2.1 ∈ D ∧ z.2.2 ∈ D ∧
    z.2.1 ∈ z.1 ∧ z.2.2 ∈ z.1 ∧ z.2.1 ≠ z.2.2}
  have jc : J.Countable := by
    apply (bc.prod (dcount.prod dcount)).mono
    intro z h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  choose r hr using fun j : J => path (bsub j.property.1).1
    ⟨⟨_,j.property.2.2.2.1⟩,(bsub j.property.1).2⟩
    j.property.2.2.2.1 j.property.2.2.2.2.1 j.property.2.2.2.2.2
  obtain ⟨x,y,ne⟩ := exists_pair_ne X
  obtain ⟨r₀,_⟩ := path isOpen_univ isConnected_univ (mem_univ x) (mem_univ y) ne
  have : Countable J := jc.to_subtype
  obtain ⟨a,ha⟩ := ((countable_range r).insert r₀).exists_eq_range (insert_nonempty _ _)
  let R := network a
  refine ⟨⟨R,D,dense,?_⟩⟩
  intro U uo uc x y hx hy xu yu
  have basisWalk (V : Set X) (hv : V ∈ B) (sub : V ⊆ U) {p q : X}
      (pD : p ∈ D) (qD : q ∈ D) (pv : p ∈ V) (qv : q ∈ V) : Walk R U p q := by
    by_cases pq : p = q
    · rw [pq]; exact .refl
    let j : J := ⟨(V,p,q),hv,pD,qD,pv,qv,pq⟩
    have hmem : r j ∈ range a := by rw [← ha]; exact Or.inr ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := hmem
    obtain ⟨l,k,m⟩ := hr j
    rw [← hi] at l k m
    change (a i).p 0 = p at l
    change (a i).p 1 = q at k
    rw [← l,← k]
    exact arcWalk a uo i _ _ (fun _ _ => sub (m (mem_range_self _)))
  let P (z : X) := ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ ∀ p ∈ V ∩ D, Walk R U x p
  have eq (z : X) (zu : z ∈ U) (V) (hv : V ∈ B) (zv : z ∈ V) (sub : V ⊆ U)
      (p) (hp : p ∈ V ∩ D) : P z ↔ Walk R U x p := by
    constructor
    · rintro ⟨W,wo,zw,hw⟩
      obtain ⟨q,qd,qw,qv⟩ := dense.exists_mem_open (wo.inter (bsub hv).1) ⟨z,zw,zv⟩
      exact (hw q ⟨qw,qd⟩).trans (basisWalk V hv sub qd hp.2 qv hp.1)
    · intro h
      exact ⟨V,(bsub hv).1,zv,fun q hq => h.trans (basisWalk V hv sub hp.2 hq.2 hp.1 hq.1)⟩
  have xy : P x ↔ P y := by
    refine uc.isPreconnected.induction₂ (fun v w => P v ↔ P w) ?_
      (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) xu yu
    intro z zu
    obtain ⟨V,hv,zv,sub⟩ := basis.exists_subset_of_mem_open zu uo
    obtain ⟨p,pd,pv⟩ := dense.exists_mem_open (bsub hv).1 ⟨z,zv⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((bsub hv).1.mem_nhds zv)] with w wv
    exact (eq z zu V hv zv sub p ⟨pv,pd⟩).trans
      (eq w (sub wv) V hv wv sub p ⟨pv,pd⟩).symm
  obtain ⟨V,hv,xv,sub⟩ := basis.exists_subset_of_mem_open xu uo
  obtain ⟨W,hw,yw,ws⟩ := basis.exists_subset_of_mem_open yu uo
  exact (eq y yu W hw yw ws y ⟨yw,hy⟩).mp (xy.mp ((eq x xu V hv xv sub x ⟨xv,hx⟩).mpr .refl))

end
end Branch
end
section
open OMA.S_mo_313319
open Set Filter Topology
open scoped unitInterval
namespace Branch
noncomputable section
variable {X : Type*} [MetricSpace X]

abbrev W := List Bool

def rk : W → ℕ
  | [] => 1
  | false::v => rk v + 1
  | true::v => 3 * rk v

def wt (w : W) : ℝ := 7 + 1 / ((rk w : ℝ) + 1)
lemma wtLo (w) : 7 ≤ wt w := by unfold wt; exact le_add_of_nonneg_right (by positivity)
lemma wtHi (w) : wt w ≤ 8 := by
  unfold wt
  have a := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (show (1:ℝ) ≤ rk w + 1 by simp)
  linarith
lemma wtLt {u v} (h : rk u < rk v) : wt v < wt u := by
  exact add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ h)) _

structure Tree (X : Type*) [MetricSpace X] where
  s : W → X → ℝ
  cs : ∀ w, Continuous (s w)
  bd : ∀ w x, s w x ∈ Icc (0:ℝ) 1
  parent : ∀ i w x, s (i::w) x ≠ 0 → s w x = 1
  excl : ∀ i j w x, i ≠ j → s (i::w) x ≠ 0 → s (j::w) x = 0
  found : ∀ w, ∃ x, s w x = 1

namespace Tree
variable (T : Tree X)
def Near (t : ℝ) (x y : X) := ∀ j, |T.s j x - T.s j y| ≤ t
def Before (j : W) (t : ℝ) (x y : X) :=
  ∀ u, rk u < rk j → wt u * |T.s u x - T.s u y| ≤ 6 * t
def Law (j : W) (g : X → ℝ) :=
  ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ x y, T.Near t x y → T.Before j t x y →
    wt j * |g x - g y| ≤ 6 * t
def Small (g : X → ℝ) :=
  ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ x y, T.Near t x y → |g x - g y| ≤ 3/4 * t
def Respects (f : X → X) := ∀ x y, T.Near 0 x y → f x = f y
def Good (f : X → X) :=
  Continuous f ∧ T.Respects f ∧ ∀ j, T.Law j (T.s j ∘ f)

lemma get {x y : X} (h : T.Near 0 x y) (w) : T.s w x = T.s w y := by
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (h w))
lemma flip {t : ℝ} {x y} (h : T.Near t x y) : T.Near t y x :=
  fun w => by rw [abs_sub_comm]; exact h w
lemma block {t : ℝ} {x y} (h : T.Near t x y) (lt : t < 1)
    {w} (hx : T.s w x = 1) : T.s w y ≠ 0 := by
  intro hy
  have a := h w
  rw [hx, hy, sub_zero, abs_one] at a
  exact lt.not_ge a
lemma smallLaw {g : X → ℝ} (j) (h : T.Small g) : T.Law j g := by
  intro t ht ho x y near _
  nlinarith [wtHi j, h t ht ho x y near, abs_nonneg (g x - g y)]
lemma constLaw (j) (a : ℝ) : T.Law j (fun _ => a) := by
  intro t ht ho x y _ _
  simp; positivity
lemma closedGood [CompactSpace X] {F : ℕ → C(X,X)} {f : C(X,X)}
    (h : Tendsto F atTop (𝓝 f)) (hf : ∀ n, T.Good (F n)) : T.Good f := by
  have pt (x) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    ((continuous_eval_const x : Continuous (fun g : C(X,X) => g x)).tendsto f).comp h
  refine ⟨f.continuous, fun x y e =>
    tendsto_nhds_unique (pt x) ((pt y).congr' (Eventually.of_forall
      (fun n => ((hf n).2.1 x y e).symm))), ?_⟩
  intro j t ht ho x y hn he
  apply le_of_tendsto (tendsto_const_nhds.mul
    ((((T.cs j).tendsto _).comp (pt x)).sub (((T.cs j).tendsto _).comp (pt y))).abs)
  exact Eventually.of_forall fun n => (hf n).2.2 j t ht ho x y hn he

lemma conclude [CompactSpace X] [Nonempty X] {n : ℕ} (f : Fin n → X → X)
    (ok : ∀ i, T.Good (f i)) (cover : ∀ x, ∃ i y, f i y = x) : IsTopologicalFractal X := by
  classical
  have cf (i) := (ok i).1
  refine ⟨n,f,cf,eq_univ_of_forall ?_,?_⟩
  · intro x
    obtain ⟨i,y,hy⟩ := cover x
    exact mem_iUnion.mpr ⟨i,y,hy⟩
  let P (i : Fin n) (p : X × X) := (f i p.1, f i p.2)
  have ht (i) : Continuous (P i) :=
    ((cf i).comp continuous_fst).prodMk ((cf i).comp continuous_snd)
  let B : ℕ → Set (X × X) := Nat.rec univ (fun _ b => ⋃ i, P i '' b)
  have compactB (n) : IsCompact (B n) := by
    induction n with
    | zero => exact isCompact_univ
    | succ n ih => exact isCompact_iUnion fun i => ih.image (ht i)
  have nestedB (n) : B (n+1) ⊆ B n := by
    induction n with
    | zero => exact subset_univ _
    | succ n ih => exact iUnion_mono fun _ => image_mono ih
  let L := ⋂ n, B n
  have lift (p : X × X) (hp : p ∈ L) : ∃ i q, q ∈ L ∧ P i q = p := by
    let A (m : ℕ) := {z : Fin n × (X × X) | z.2 ∈ B m ∧ P z.1 z.2 = p}
    have ct : Continuous (fun z : Fin n × (X × X) => P z.1 z.2) :=
      continuous_prod_of_discrete_left.mpr ht
    have closedA (n) : IsClosed (A n) :=
      ((compactB n).isClosed.preimage continuous_snd).inter (isClosed_eq ct continuous_const)
    have neA (n) : (A n).Nonempty := by
      obtain ⟨i,q,hq,he⟩ := mem_iUnion.mp (show p ∈ ⋃ i, P i '' B n from mem_iInter.mp hp (n+1))
      exact ⟨(i,q),hq,he⟩
    obtain ⟨⟨i,q⟩,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      A (fun n _ h => ⟨nestedB n h.1, h.2⟩) neA (closedA 0).isCompact closedA
    exact ⟨i,q,mem_iInter.mpr (fun n => (mem_iInter.mp hz n).1), (mem_iInter.mp hz 0).2⟩
  have diag (p : X × X) (hp : p ∈ L) : p.1 = p.2 := by
    let a (k : ℕ) := (6/7:ℝ)^k
    have bd (k : ℕ) (z : X × X) (hz : z ∈ L) : T.Near (a k) z.1 z.2 := by
      induction k generalizing z with
      | zero =>
        intro j
        simp only [a,pow_zero]
        exact abs_le.mpr ⟨by linarith [(T.bd j z.1).1,(T.bd j z.2).2],
          by linarith [(T.bd j z.2).1,(T.bd j z.1).2]⟩
      | succ k ih =>
        have nonneg : 0 ≤ a k := by unfold a; positivity
        have leone : a k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have step (j) (v : X × X) (hv : v ∈ L) :
            wt j * |T.s j v.1 - T.s j v.2| ≤ 6 * a k := by
          induction j using (measure rk).wf.induction generalizing v with
          | h j prev =>
            obtain ⟨i,u,hu,rfl⟩ := lift v hv
            exact (ok i).2.2 j (a k) nonneg leone _ _ (ih u hu)
              (fun b hb => prev b hb _ hu)
        intro j
        rw [show a (k+1) = a k * (6/7:ℝ) from pow_succ _ _]
        nlinarith [step j z hz,wtLo j,abs_nonneg (T.s j z.1 - T.s j z.2)]
    obtain ⟨i,r,hr,rfl⟩ := lift p hp
    apply (ok i).2.1
    intro j
    exact ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 6/7) (by norm_num)) (Eventually.of_forall fun k => bd k r hr j)
  have memB (g : ℕ → Fin n) (m : ℕ) (a b : X) :
      (comp f g m a, comp f g m b) ∈ B (m+1) := by
    have shift (g : ℕ → Fin n) (m : ℕ) (a : X) :
        comp f g (m+1) a = f (g 0) (comp f (fun k => g (k+1)) m a) := by
      induction m generalizing a with
      | zero => rfl
      | succ m ih => exact ih _
    induction m generalizing g with
    | zero => exact mem_iUnion.mpr ⟨g 0, (a,b), mem_univ _, rfl⟩
    | succ m ih =>
      rw [shift, shift]
      exact mem_iUnion.mpr ⟨g 0, _, ih (fun k => g (k+1)), rfl⟩
  intro g
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-313319.R1.H2.lean (via LTS Wiki)
  have cont (m) : Continuous (comp f g m) := by
    induction m with
    | zero => exact cf _
    | succ m ih => exact ih.comp (cf _)
  let K (m) := range (comp f g m)
  have nested (m) : K (m+1) ⊆ K m := by
    rintro _ ⟨y,rfl⟩
    exact ⟨f (g (m+1)) y,rfl⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K nested (fun _ => range_nonempty _) (isCompact_range (cont 0))
    (fun m => (isCompact_range (cont m)).isClosed)
  refine ⟨x, Subset.antisymm ?_ (singleton_subset_iff.mpr hx)⟩
  intro y hy
  apply mem_singleton_iff.mpr
  apply diag (y,x)
  apply mem_iInter.mpr
  intro m
  obtain ⟨a, rfl⟩ := mem_iInter.mp hy m
  obtain ⟨b, rfl⟩ := mem_iInter.mp hx m
  exact nestedB m (memB g m a b)
end Tree

def Hop (P : W → X → ℝ) (U : Set X) (a b : X) :=
  ∃ γ : I → X, Continuous γ ∧ γ 0 = a ∧ γ 1 = b ∧ range γ ⊆ U ∧
    ∀ j x y, |P j (γ x) - P j (γ y)| ≤ (3/4:ℝ) * |(x:ℝ) - y|

def Routes (P : W → X → ℝ) (D U : Set X) :=
  ∀ V ⊆ U, IsOpen V → IsConnected V → ∀ a ∈ D ∩ V, ∀ b ∈ D ∩ V,
    Relation.ReflTransGen (Hop P V) a b


namespace Tree
variable (T : Tree X)
def val (w : W) (x : X) : I := ⟨T.s w x,T.bd w x⟩
lemma cv (w) : Continuous (T.val w) := (T.cs w).subtype_mk _
lemma vz {w x} (h : T.s w x = 0) : T.val w x = 0 := Subtype.ext h
lemma vo {w x} (h : T.s w x = 1) : T.val w x = 1 := Subtype.ext h

variable (P : W → X → ℝ) (U : Set X) (w : W) (c : X)
def Controlled (f : X → X) :=
  T.Respects f ∧ (∀ x, T.s w x ≠ 1 → f x = c) ∧ (∀ x, f x ∈ U) ∧
    ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ x y, T.Near t x y →
      ∀ j, |P j (f x) - P j (f y)| ≤ (3/4:ℝ) * t

def Slot (g f : X → X) (a b : X) :=
  ∃ v, ∀ x, T.s v x ≠ 0 → T.s w x = 1 ∧ g x = a ∧ f x = b

variable [CompactSpace X]

def Better (g : C(X,X)) (ε : ℝ) (f k : C(X,X)) :=
  T.Controlled P U w c k ∧ dist g k ≤ ε ∧
  ∀ a b, T.Slot w g f a b → T.Slot w g k a b

lemma push {g f : C(X,X)} {ε : ℝ} (hf : T.Controlled P U w c f) (hd : dist g f ≤ ε)
    {a b d : X} (slot : T.Slot w g f a b) {V : Set X} (sub : V ⊆ U)
    (close : ∀ x ∈ V, dist a x ≤ ε) (h : Hop P V b d) :
    ∃ k : C(X,X), T.Better P U w c g ε f k ∧ T.Slot w g k a d := by
  classical
  obtain ⟨v,hv⟩ := slot
  obtain ⟨γ,hγ,z,o,m,l⟩ := h
  let r := false::v
  let F (x : X) := if T.s v x = 0 then f x else γ (T.val r x)
  have alt (x) (hx : T.s r x = 0) : F x = f x := by
    unfold F
    split
    · rfl
    · rename_i nz
      rw [T.vz hx,z,(hv x nz).2.2]
  have act (x) (hx : T.s v x ≠ 0) : F x = γ (T.val r x) := if_neg hx
  have cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases ex : T.s v x = 0
    · apply f.continuous.continuousAt.congr
      filter_upwards [(T.cs v).continuousAt.eventually (eventually_ne_nhds
        (show T.s v x ≠ 1 by rw [ex]; norm_num))] with y hy
      exact (alt y (by by_contra ny; exact hy (T.parent _ _ _ ny))).symm
    · apply (hγ.comp (T.cv r)).continuousAt.congr
      filter_upwards [(T.cs v).continuousAt.eventually (eventually_ne_nhds ex)] with y hy
      exact (act y hy).symm
  let k : C(X,X) := ⟨F,cont⟩
  have ep := dist_nonneg.trans hd
  refine ⟨k,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · intro x y hxy
    change F x = F y
    have e : T.val r x = T.val r y := Subtype.ext (T.get hxy r)
    simp only [F,T.get hxy v,hf.1 x y hxy,e]
  · intro x hx
    have hh : T.s v x = 0 := by by_contra nh; exact hx (hv x nh).1
    change F x = c
    simp [F,hh,hf.2.1 _ hx]
  · intro x
    change F x ∈ U
    unfold F; split
    · exact hf.2.2.1 x
    · exact sub (m (mem_range_self _))
  · intro t ht lt x y near j
    change |P j (F x) - P j (F y)| ≤ _
    by_cases ex : T.s v x ≠ 0 ∧ T.s v y ≠ 0
    · rw [act x ex.1,act y ex.2]
      exact (l j _ _).trans (mul_le_mul_of_nonneg_left (near r) (by norm_num))
    have nx : T.s r x = 0 := by
      by_contra nr
      have a := T.parent false v x nr
      exact ex ⟨by rw [a]; norm_num, T.block near lt a⟩
    have ny : T.s r y = 0 := by
      by_contra nr
      have a := T.parent false v y nr
      exact ex ⟨T.block (T.flip near) lt a,by rw [a]; norm_num⟩
    rw [alt _ nx,alt _ ny]
    exact hf.2.2.2 t ht lt x y near j
  · rw [ContinuousMap.dist_le ep]
    intro x
    change dist (g x) (F x) ≤ ε
    unfold F; split
    · exact (ContinuousMap.dist_le ep).mp hd x
    · rename_i h
      rw [(hv x h).2.1]
      exact close _ (m (mem_range_self _))
  · rintro x y ⟨u,hu⟩
    by_cases eq : x = a ∧ y = b
    · refine ⟨true::v,fun t h => ?_⟩
      have s := T.parent _ _ _ h
      obtain ⟨hw,hg,hf'⟩ := hv t (by rw [s];norm_num)
      exact ⟨hw,hg.trans eq.1.symm,(alt t (T.excl true false v t (by decide) h)).trans
        (hf'.trans eq.2.symm)⟩
    refine ⟨u,fun t h => ?_⟩
    obtain ⟨hw,hg,hy⟩ := hu t h
    have ov : T.s v t = 0 := by
      by_contra ne
      exact eq ⟨hg.symm.trans (hv t ne).2.1,hy.symm.trans (hv t ne).2.2⟩
    exact ⟨hw,hg,(show F t = f t from if_pos ov).trans hy⟩
  · refine ⟨true::r,fun t h => ?_⟩
    have sr := T.parent _ _ _ h
    have nv : T.s v t ≠ 0 := by rw [T.parent false v t (by rw [show T.s (false::v) t = 1 from sr]; norm_num)]; norm_num
    exact ⟨(hv t nv).1,(hv t nv).2.1,(act t nv).trans (by rw [T.vo sr,o])⟩

lemma travel {g f : C(X,X)} {ε : ℝ} (hf : T.Controlled P U w c f) (hd : dist g f ≤ ε)
    {a b : X} (slot : T.Slot w g f a a) {V : Set X} (sub : V ⊆ U)
    (close : ∀ x ∈ V, dist a x ≤ ε) (h : Relation.ReflTransGen (Hop P V) a b) :
    ∃ k : C(X,X), T.Better P U w c g ε f k ∧ T.Slot w g k a b := by
  induction h with
  | refl => exact ⟨f,⟨hf,hd,fun _ _ t => t⟩,slot⟩
  | tail _ e ih =>
    obtain ⟨k,hk,s⟩ := ih
    obtain ⟨l,hl,hs⟩ := T.push P U w c hk.1 hk.2.1 s sub close e
    exact ⟨l,⟨hl.1,hl.2.1,fun _ _ t => hl.2.2 _ _ (hk.2.2 _ _ t)⟩,hs⟩

def Ready (D : Set X) (δ : ℝ) (g f : C(X,X)) (z : X) :=
  ∃ a b V, T.Slot w g f a b ∧ b ∈ D ∩ V ∧ z ∈ V ∧ V ⊆ U ∧ IsOpen V ∧ IsConnected V ∧
    ∀ x ∈ V, dist b x ≤ δ

variable [LocallyConnectedSpace X]

lemma refineSlots {D K : Set X} (dense : Dense D) (routes : Routes P D U)
    (compact : IsCompact K) {g : C(X,X)} {ε δ : ℝ} (hd : 0 < δ) (he : 0 ≤ ε)
    (cg : T.Controlled P U w c g) (rg : ∀ z ∈ K, T.Ready U w D ε g g z) :
    ∃ f : C(X,X), T.Controlled P U w c f ∧ dist g f ≤ ε ∧ ∀ z ∈ K, T.Ready U w D δ f f z := by
  classical
  let B := T.Better P U w c g ε
  let q (A : Set X) := ∀ f, B g f → ∃ k, B g k ∧ B f k ∧ ∀ z ∈ A, T.Ready U w D δ g k z
  have tr {f k l} (h : B f k) (h' : B k l) : B f l :=
    ⟨h'.1,h'.2.1,fun x y e => h'.2.2 x y (h.2.2 x y e)⟩
  have aux : q K := by
    refine compact.induction_on (p:=q) ?_ ?_ ?_ ?_
    · exact fun f h => ⟨f,h,⟨h.1,h.2.1,fun _ _ t => t⟩,by simp⟩
    · intro A G sub qq f h
      obtain ⟨k,b,d,r⟩ := qq f h
      exact ⟨k,b,d,fun z hz => r z (sub hz)⟩
    · intro A G pa pg f h
      obtain ⟨k,b,d,r⟩ := pa f h
      obtain ⟨l,b',d',r'⟩ := pg k b
      refine ⟨l,b',tr d d',?_⟩
      rintro z (ha|hg)
      · obtain ⟨a,t,V,s,j⟩ := r z ha
        exact ⟨a,t,V,d'.2.2 _ _ s,j⟩
      exact r' z hg
    intro z hz
    obtain ⟨a,b,V,⟨v,hv⟩,bd,zv,vs,vo,vc,close⟩ := rg z hz
    obtain ⟨u,hu⟩ := T.found v
    obtain ⟨_,h1,h2⟩ := hv u (by rw [hu]; norm_num)
    have ab := h1.symm.trans h2
    subst a
    obtain ⟨W,⟨wo,zw,wc⟩,ws⟩ := (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp
      (inter_mem (vo.mem_nhds zv) (Metric.ball_mem_nhds z (half_pos hd)))
    obtain ⟨d,dd,dw⟩ := dense.exists_mem_open wo ⟨z,zw⟩
    refine ⟨W,mem_nhdsWithin_of_mem_nhds (wo.mem_nhds zw),fun f hf => ?_⟩
    have p := routes V vs vo vc b bd d ⟨dd,(ws dw).1⟩
    obtain ⟨k,hk,slot⟩ := T.travel P U w c hf.1 hf.2.1
      (hf.2.2 b b ⟨v,fun x hx => ⟨(hv x hx).1,(hv x hx).2.2,(hv x hx).2.2⟩⟩) vs close p
    refine ⟨k,tr hf hk,hk,fun x hx => ⟨b,d,W,slot,⟨dd,dw⟩,hx,
      (ws.trans inter_subset_left).trans vs,wo,wc,?_⟩⟩
    intro y hy
    linarith [dist_triangle_right d y z,Metric.mem_ball.mp (ws dw).2,Metric.mem_ball.mp (ws hy).2]
  obtain ⟨k,hk,_,r⟩ := aux g ⟨cg,(dist_self _).le.trans he,fun _ _ h => h⟩
  refine ⟨k,hk.1,hk.2.1,fun z hz => ?_⟩
  obtain ⟨a,b,V,⟨v,hv⟩,hb⟩ := r z hz
  exact ⟨b,b,V,⟨v,fun x hx => ⟨(hv x hx).1,(hv x hx).2.2,(hv x hx).2.2⟩⟩,hb⟩

lemma fill {D K : Set X} (dense : Dense D) (routes : Routes P D U)
    (compact : IsCompact K) (sub : K ⊆ U) (uo : IsOpen U) (uc : IsConnected U)
    (cd : c ∈ D) (cu : c ∈ U) (cp : ∀ j, Continuous (P j)) :
    ∃ f : X → X, Continuous f ∧ T.Respects f ∧ (∀ x, T.s w x ≠ 1 → f x = c) ∧
      (∀ x, f x ∈ closure U) ∧ K ⊆ range f ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ x y, T.Near t x y →
        ∀ j, |P j (f x) - P j (f y)| ≤ (3/4:ℝ) * t := by
  classical
  obtain ⟨M,hm⟩ := Metric.isBounded_iff.mp (isCompact_univ (X:=X)).isBounded
  let b := |M|+1
  have bp : 0 < b := by unfold b; positivity
  let e (n : ℕ) := b*(1/2:ℝ)^n
  have ep n : 0 < e n := by unfold e; positivity
  let A (n : ℕ) := {f : C(X,X) // T.Controlled P U w c f ∧ ∀ z ∈ K, T.Ready U w D (e n) f f z}
  have initial : Nonempty (A 0) := by
    refine ⟨⟨ContinuousMap.const X c, ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ => cu,?_⟩,?_⟩⟩
    · intro t ht _ _ _ _ _
      simp; positivity
    · intro z hz
      refine ⟨c,c,U,⟨false::w,fun x h => ⟨T.parent _ _ _ h,rfl,rfl⟩⟩,
        ⟨cd,cu⟩,sub hz,Subset.rfl,uo,uc,fun x _ => ?_⟩
      have h := hm (mem_univ c) (mem_univ x)
      simp only [e,b,pow_zero,mul_one]; linarith [le_abs_self M]
  have step (n) (g : A n) : ∃ f : A (n+1), dist g.val f.val ≤ e n := by
    obtain ⟨f,hf,hd,r⟩ := T.refineSlots P U w c dense routes compact (ep (n+1))
      (ep n).le g.property.1 g.property.2
    exact ⟨⟨f,hf,r⟩,hd⟩
  choose next ns using step
  let seq (n : ℕ) : A n := Nat.rec (motive:=A) initial.some next n
  let F (n : ℕ) := (seq n).val
  have hstep (n) : dist (F n) (F (n+1)) ≤ b*(1/2:ℝ)^n := ns n (seq n)
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num : (1/2:ℝ)<1) hstep)
  have pt (x) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    ((continuous_eval_const x : Continuous (fun g : C(X,X) => g x)).tendsto f).comp hf
  have ctrl (n) : T.Controlled P U w c (F n) := (seq n).property.1
  refine ⟨f,f.continuous,fun x y h => tendsto_nhds_unique (pt x)
    ((pt y).congr' (Eventually.of_forall fun n => ((ctrl n).1 _ _ h).symm)),
    fun x h => tendsto_nhds_unique (pt x) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((ctrl n).2.1 _ h).symm)),
    fun x => mem_closure_of_tendsto (pt x) (Eventually.of_forall fun n => (ctrl n).2.2.1 _),?_,?_⟩
  · intro z hz
    rw [← (isCompact_range f.continuous).isClosed.closure_eq,Metric.mem_closure_iff]
    intro δ hδ
    have tend : Tendsto e atTop (𝓝 0) := by
      simpa [e] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul b
    obtain ⟨n,hn,dn⟩ := ((tend.eventually (gt_mem_nhds (half_pos hδ))).and
      (hf.eventually (Metric.ball_mem_nhds f (half_pos hδ)))).exists
    obtain ⟨_,a,V,⟨v,hv⟩,_,zv,_,_,_,cl⟩ := (seq n).property.2 z hz
    obtain ⟨x,hx⟩ := T.found v
    have eq : F n x = a := (hv x (by rw [hx]; norm_num)).2.2
    refine ⟨f x,mem_range_self _,?_⟩
    have hz' := cl _ zv
    rw [← eq,dist_comm] at hz'
    linarith [dist_triangle z (F n x) (f x), ContinuousMap.dist_apply_le_dist
      (f:=F n) (g:=f) x, Metric.mem_ball.mp dn]
  · intro t ht ho x y hn j
    apply le_of_tendsto ((((cp j).tendsto _).comp (pt x)).sub
      (((cp j).tendsto _).comp (pt y))).abs
    exact Eventually.of_forall fun n => (ctrl n).2.2.2 t ht ho x y hn j
end Tree

def larger (v : W) : ℝ := (7 + 1 / (rk v : ℝ)) / wt v
lemma rkpos (v : W) : 0 < rk v := by
  induction v with
  | nil => decide
  | cons i v ih => cases i <;> simp [rk] <;> omega
lemma largergt (v) : 1 < larger v := by
  have p : 0 < (rk v : ℝ) := by exact_mod_cast rkpos v
  rw [larger, lt_div_iff₀ (by linarith [wtLo v]),one_mul]
  unfold wt
  exact add_lt_add_right (one_div_lt_one_div_of_lt p (by linarith)) _
lemma largerle {u v} (h : rk u < rk v) : wt v * larger v ≤ wt u := by
  unfold larger
  rw [mul_div_cancel₀ _ (by linarith [wtLo v] : wt v ≠ 0)]
  have hle : (rk u : ℝ) + 1 ≤ rk v := by exact_mod_cast h
  unfold wt
  exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hle) _

def dest : Bool → W → W
  | false,w => false::w
  | true,w => false::true::w

def side (w : W) : W := true::true::w

structure Frame (X : Type*) [MetricSpace X] extends Tree X where
  V : W → Set X
  K : W → Set X
  a : W → X
  γ : Bool → W → I → X
  cγ : ∀ i v, Continuous (γ i v)
  start : ∀ i v, γ i v 0 = a v
  finish : ∀ i v, γ i v 1 = a (i::v)
  inV : ∀ v, a v ∈ V v
  within : ∀ i v, range (γ i v) ⊆ V v
  smaller : ∀ i v, V (i::v) ⊆ V v
  root : K [] = univ
  part : ∀ v, K v ⊆ V v
  diam : ∀ v, v ≠ [] → ∀ x ∈ V v, ∀ y ∈ V v, dist x y ≤ (1/2:ℝ)^v.length
  low : ∀ v x, x ∈ V v → 1/4 ≤ s v x
  top : ∀ v, s v (a v) = 1
  off : ∀ i v, s (i::v) (a v) = 0
  edge : ∀ i v t, s v (γ i v t) = 1
  aside : ∀ i k v t, i ≠ k → s (k::v) (γ i v t) = 0
  deep : ∀ k i v t, s (k::i::v) (γ i v t) = 0
  rate : ∀ i v t u, |s (i::v) (γ i v t) - s (i::v) (γ i v u)| ≤
    larger (i::v) * |(t:ℝ) - u|
  spare : ∀ v w, ∃ g : X → X, Continuous g ∧ toTree.Respects g ∧
    (∀ x, s (side w) x ≠ 1 → g x = a v) ∧ (∀ x, g x ∈ V v) ∧
    (∀ i x, s (i::v) (g x) ≤ 3/4) ∧ (∀ j, toTree.Small (s j ∘ g)) ∧
    (∀ z ∈ K v, z ∈ range g ∨ ∃ i, z ∈ K (i::v))

namespace Tree
variable (T : Tree X)
lemma descend {v j : W} (h : v <:+ j) (ne : v ≠ j) {x} (hx : T.s j x ≠ 0) :
    T.s v x = 1 := by
  induction j with
  | nil => exact False.elim (ne (by simpa using h))
  | cons i j ih =>
    have q := (List.suffix_cons_iff.mp h).resolve_left ne
    have w := T.parent i j x hx
    by_cases b : v = j
    · rwa [b]
    exact ih q b (by rw [w]; norm_num)
lemma splitS (v j : W) :
    (∃ a, ∀ x, T.s v x ≠ 0 → T.s j x = a) ∨ j = v ∨ ∃ i, (i::v) <:+ j := by
  induction v with
  | nil =>
    cases j using List.reverseRecOn with
    | nil => exact .inr (.inl rfl)
    | append_singleton l b => exact .inr (.inr ⟨b,l,rfl⟩)
  | cons i v ih =>
    rcases ih with ⟨a,k⟩|rfl|⟨b,h⟩
    · exact .inl ⟨a,fun x hx => k x (by rw [T.parent i v x hx]; norm_num)⟩
    · exact .inl ⟨1,fun x hx => T.parent i _ x hx⟩
    by_cases e : i = b
    · subst b
      obtain ⟨l,rfl⟩ := h
      cases l using List.reverseRecOn with
      | nil => exact .inr (.inl rfl)
      | append_singleton p a =>
        exact .inr (.inr ⟨a,p,by simp⟩)
    refine .inl ⟨0,fun x hx => ?_⟩
    have z := T.excl _ _ _ x e hx
    by_cases eq : b::v = j
    · rwa [← eq]
    by_contra h'
    have := T.descend h eq h'
    linarith
lemma destParent (i w x) (h : T.s (dest i w) x ≠ 0) : T.s w x = 1 := by
  cases i with
  | false => exact T.parent _ _ _ h
  | true => exact T.parent true w x (by rw [T.parent false _ x h]; norm_num)
lemma destNe (i j w x) (ne : i ≠ j) (h : T.s (dest i w) x ≠ 0) : T.s (dest j w) x = 0 := by
  cases i <;> cases j <;> try contradiction
  · have q := T.excl false true w x (by decide) h
    by_contra n
    exact zero_ne_one (q.symm.trans (T.parent false _ x n))
  exact T.excl true false w x (by decide) (by rw [T.parent false _ x h]; norm_num)
lemma sideNe (i w x) (h : T.s (side w) x ≠ 0) : T.s (dest i w) x = 0 := by
  cases i
  · exact T.excl true false w x (by decide) (by rw [T.parent true _ x h]; norm_num)
  · exact T.excl true false _ _ (by decide) h
lemma destRank {v w} (h : rk w < rk v) (i) : rk (dest i w) < rk (i::v) := by
  cases i <;> simp only [rk,dest] <;> omega
end Tree

namespace Frame
variable (B : Frame X)
def Node (v w : W) (f : X → X) :=
  B.Good f ∧ (∀ x, f x ∈ B.V v) ∧
  (∀ x, (∀ i, B.s (i::w) x = 0) → f x = B.a v) ∧
  B.Small (B.s v ∘ f) ∧ (∀ x, B.s (side w) x ≠ 1 → B.s v (f x) = 1)

lemma constNode (v w) : B.Node v w (fun _ => B.a v) := by
  refine ⟨⟨continuous_const,fun _ _ _ => rfl,fun j => B.constLaw j _⟩,
    fun _ => B.inV _,fun _ _ => rfl,?_,fun _ _ => B.top v⟩
  intro t ht _ _ _ _; simp; positivity

def arm (i : Bool) (v w : W) (f : X → X) (x : X) : X :=
  if B.s (dest i w) x = 1 then f x else B.γ i v (B.val (dest i w) x)

lemma armCont {i v w f} (h : B.Node (i::v) (dest i w) f) :
    Continuous (B.arm i v w f) := by
  refine Continuous.if ?_ h.1.1 ((B.cγ i v).comp (B.cv _))
  intro x hx
  have e : B.s (dest i w) x = 1 := (isClosed_eq (B.cs _) continuous_const).frontier_subset hx
  rw [B.vo e,B.finish]
  apply h.2.2.1
  intro j
  by_contra ne
  apply hx.2
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((B.cs _).continuousAt.eventually (eventually_ne_nhds ne)) (fun y hy => B.parent _ _ _ hy))

lemma armOff {i v w f x} (z : B.s (dest i w) x = 0) : B.arm i v w f x = B.a v := by
  unfold arm
  rw [if_neg (by rw [z]; norm_num), B.vz z, B.start]

lemma armLaw {i v w f} (lt : rk w < rk v) (h : B.Node (i::v) (dest i w) f) :
    B.Law (i::v) (B.s (i::v) ∘ B.arm i v w f) := by
  intro t ht ho x y near prev
  let j := i::v
  let u := dest i w
  let d (z) := B.s j (B.γ i v (B.val u z))
  have a : wt j * |d x - d y| ≤ 6*t := by
    refine le_trans (mul_le_mul_of_nonneg_left (B.rate i v _ _) (by linarith [wtLo j] : 0 ≤ wt j)) ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (largerle (Tree.destRank lt i)) (abs_nonneg _)).trans
      (prev u (Tree.destRank lt i))
  let k (z) := B.s j (B.arm i v w f z)
  have eq (z) (e : B.s (side u) z ≠ 1) : k z = d z := by
    unfold k d arm
    split
    · rename_i ex
      rw [B.vo (show B.s u z = 1 from ex),B.finish,h.2.2.2.2 z e]; exact (B.top _).symm
    · rfl
  have e1 (z) (e : B.s (side u) z = 1) : B.s u z = 1 := by
    have d' := B.parent true (true::u) z (show B.s (true::true::u) z ≠ 0 by change B.s (side u) z ≠ 0; rw [e];norm_num)
    exact B.parent true _ _ (by rw [d']; norm_num)
  change wt j * |k x - k y| ≤ _
  by_cases ex : B.s u x = 1
  · by_cases ey : B.s u y = 1
    · have hh := B.smallLaw j h.2.2.2.1 t ht ho x y near prev
      simpa only [k,arm, show B.s (dest i w) x = 1 from ex,show B.s (dest i w) y = 1 from ey,
        if_true,Function.comp_apply,j] using hh
    rw [eq y (fun e => ey (e1 _ e))]
    by_cases z : B.s (side u) x = 1
    · have tt : t = 1 := by
        apply le_antisymm ho; by_contra! lt'
        have ne := B.block near lt' z
        exact ey (B.parent true _ _ (by rw [B.parent true _ y ne];norm_num))
      have he : d x = 1 := by unfold d; rw [B.vo ex,B.finish]; exact B.top _
      have lo : 1/4 ≤ k x := by
        unfold k arm; rw [if_pos ex]; exact B.low j _ (h.2.1 x)
      have hi : k x ≤ 1 := (B.bd _ _).2
      have l : 0 ≤ d y := (B.bd _ _).1
      have r : d y ≤ 1 := (B.bd _ _).2
      by_cases hxy : d y ≤ k x
      · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
        rw [he,abs_of_nonneg (sub_nonneg.mpr r)] at a
        exact (mul_le_mul_of_nonneg_left (by linarith : k x - d y ≤ 1 - d y)
          (by linarith [wtLo j])).trans a
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hxy)),tt]
      nlinarith [wtHi j]
    rwa [eq x z]
  rw [eq x (fun e => ex (e1 _ e))]
  by_cases z : B.s (side u) y = 1
  · have tt : t = 1 := by
      apply le_antisymm ho; by_contra! lt'
      have ne := B.block (B.flip near) lt' z
      exact ex (B.parent true _ _ (by rw [B.parent true _ x ne];norm_num))
    have ey := e1 y z
    have he : d y = 1 := by unfold d; rw [B.vo ey,B.finish]; exact B.top _
    have lo : 1/4 ≤ k y := by
      unfold k arm; rw [if_pos ey]; exact B.low j _ (h.2.1 y)
    have hi : k y ≤ 1 := (B.bd _ _).2
    have r : d x ≤ 1 := (B.bd _ _).2
    rw [abs_sub_comm]
    by_cases hxy : d x ≤ k y
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      rw [he,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr r)] at a
      exact (mul_le_mul_of_nonneg_left (by linarith : k y - d x ≤ 1 - d x)
        (by linarith [wtLo j])).trans a
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hxy)),tt]
    nlinarith [wtHi j]
  rwa [eq y z]

def mix (v w : W) (f : Bool → X → X) (g : X → X) (x : X) : X :=
  if B.s (dest false w) x ≠ 0 then B.arm false v w (f false) x else
  if B.s (dest true w) x ≠ 0 then B.arm true v w (f true) x else g x

lemma active {v w f g x i} (h : B.s (dest i w) x ≠ 0) :
    B.mix v w f g x = B.arm i v w (f i) x := by
  cases i
  · exact if_pos h
  simp only [mix,B.destNe true false w x (by decide) h,h,ne_eq,not_true_eq_false,
    if_false,not_false_eq_true,if_true]

lemma base {v w f g x} (h : ∀ i, B.s (dest i w) x = 0) : B.mix v w f g x = g x := by
  simp [mix,h]

lemma big {v w f g x i} (h : B.s (dest i w) x = 1) :
    B.mix v w f g x = f i x := by rw [B.active (i:=i) (by rw [h]; norm_num),arm,if_pos h]

def SideMap (v w : W) (g : X → X) :=
  Continuous g ∧ B.Respects g ∧ (∀ x, B.s (side w) x ≠ 1 → g x = B.a v) ∧
  (∀ x, g x ∈ B.V v) ∧ (∀ i x, B.s (i::v) (g x) ≤ 3/4) ∧
  (∀ j, B.Small (B.s j ∘ g))

lemma sideZero {w x i} (h : B.s (dest i w) x ≠ 0) : B.s (side w) x = 0 := by
  by_contra e
  exact h (B.sideNe i w x e)

lemma armInside {i v w f} (h : B.Node (i::v) (dest i w) f) (x) :
    B.arm i v w f x ∈ B.V v := by
  unfold arm; split
  · exact B.smaller _ _ (h.2.1 x)
  · exact B.within _ _ (mem_range_self _)

lemma armOutside {i v w f} (h : B.Node (i::v) (dest i w) f) (x) (k) (ne : i ≠ k) :
    B.s (k::v) (B.arm i v w f x) = 0 := by
  unfold arm; split
  · exact B.excl i k v _ ne (ne_of_gt (by linarith [B.low _ _ (h.2.1 x)]))
  · exact B.aside i k _ _ ne

lemma parentObs {i v w f} (h : B.Node (i::v) (dest i w) f) (x) :
    B.s v (B.arm i v w f x) = 1 := by
  unfold arm; split
  · exact B.parent i v _ (ne_of_gt (by linarith [B.low _ _ (h.2.1 x)]))
  · exact B.edge i _ _

lemma childObs {v w f g} (hs : B.SideMap v w g)
    (hf : ∀ i, B.Node (i::v) (dest i w) (f i)) (i x)
    (e : B.s (side w) x ≠ 1) :
    B.s (i::v) (B.mix v w f g x) = B.s (i::v) (B.arm i v w (f i) x) := by
  by_cases h : B.s (dest i w) x ≠ 0
  · rw [B.active h]
  rw [B.armOff (not_ne_iff.mp h), B.off]
  by_cases ha : ∀ k, B.s (dest k w) x = 0
  · rw [B.base ha,hs.2.2.1 x e,B.off]
  push Not at ha
  obtain ⟨k,hk⟩ := ha
  have ne : k ≠ i := by rintro rfl; exact h hk
  rw [B.active hk,B.armOutside (hf k) x i ne]

lemma joinLaw {v w f g} (hs : B.SideMap v w g)
    (hf : ∀ i, B.Node (i::v) (dest i w) (f i)) (lt : rk w < rk v) (i) :
    B.Law (i::v) (B.s (i::v) ∘ B.mix v w f g) := by
  intro t ht ho x y near prev
  simp only [Function.comp_apply]
  by_cases h : B.s (side w) x ≠ 1 ∧ B.s (side w) y ≠ 1
  · rw [B.childObs hs hf _ _ h.1,B.childObs hs hf _ _ h.2]
    exact B.armLaw lt (hf i) _ ht ho _ _ near prev
  by_cases h0 : B.s (side w) x ≠ 0 ∧ B.s (side w) y ≠ 0
  · rw [B.base (fun j => B.sideNe j w x h0.1),B.base (fun j => B.sideNe j w y h0.2)]
    exact B.smallLaw _ (hs.2.2.2.2.2 _) _ ht ho _ _ near prev
  have e : t = 1 := by
    apply le_antisymm ho
    by_contra! r
    apply h
    constructor
    · intro he
      exact h0 ⟨by rw [he]; norm_num,B.block near r he⟩
    · intro he
      exact h0 ⟨B.block (B.flip near) r he,by rw [he];norm_num⟩
  have law := B.armLaw lt (hf i) _ ht ho _ _ near prev
  simp only [Function.comp_apply] at law
  have aux (z : X) (hz : B.s (side w) z = 1) :
      B.s (i::v) (B.arm i v w (f i) z) = 0 ∧
      B.s (i::v) (B.mix v w f g z) ≤ 3/4 := by
    have hn : B.s (side w) z ≠ 0 := by rw [hz];norm_num
    rw [B.armOff (B.sideNe i w z hn),B.off,B.base (fun j => B.sideNe j w z hn)]
    exact ⟨rfl,hs.2.2.2.2.1 i z⟩
  have wp := wtLo (i::v)
  have wu := wtHi (i::v)
  have xm := (B.bd (i::v) (B.mix v w f g x)).1
  have ym := (B.bd (i::v) (B.mix v w f g y)).1
  have xx : wt (i::v) * B.s (i::v) (B.mix v w f g x) ≤ 6*t := by
    by_cases hx : B.s (side w) x = 1
    · nlinarith [(aux x hx).2]
    have hy := not_not.mp (fun hy => h ⟨hx,hy⟩)
    rw [B.childObs hs hf i x hx]
    rw [(aux y hy).1,sub_zero,abs_of_nonneg (B.bd _ _).1] at law
    exact law
  have yy : wt (i::v) * B.s (i::v) (B.mix v w f g y) ≤ 6*t := by
    by_cases hy : B.s (side w) y = 1
    · nlinarith [(aux y hy).2]
    have hx := not_not.mp (fun hx => h ⟨hx,hy⟩)
    rw [B.childObs hs hf i y hy]
    rw [abs_sub_comm,(aux x hx).1,sub_zero,abs_of_nonneg (B.bd _ _).1] at law
    exact law
  rw [← abs_of_nonneg (show 0 ≤ wt (i::v) by linarith),← abs_mul,mul_sub]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

lemma join {v w f g} (hs : B.SideMap v w g)
    (hf : ∀ i, B.Node (i::v) (dest i w) (f i)) (lt : rk w < rk v) :
    B.Node v w (B.mix v w f g) := by
  have boundary (i : Bool) (x : X) (hx : x ∈ frontier {z | B.s (dest i w) z ≠ 0}) :
      B.s (dest i w) x = 0 ∧ g x = B.a v ∧ ∀ j, i ≠ j → B.s (dest j w) x = 0 := by
    have ex : B.s (dest i w) x = 0 := by
      by_contra ne
      exact hx.2 (mem_interior_iff_mem_nhds.mpr ((B.cs _).continuousAt.eventually
        (eventually_ne_nhds ne)))
    have z : B.s (side w) x = 0 :=
      closure_minimal (fun y hy => B.sideZero (i:=i) (w:=w) (x:=y) hy)
        (isClosed_eq (B.cs _) continuous_const) hx.1
    refine ⟨ex,hs.2.2.1 x (by rw [z];norm_num),fun j ne => ?_⟩
    exact closure_minimal (fun y hy => B.destNe i j w y ne hy)
      (isClosed_eq (B.cs _) continuous_const) hx.1
  have inside (x) : B.mix v w f g x ∈ B.V v := by
    by_cases e : ∀ i, B.s (dest i w) x = 0
    · rw [B.base e]; exact hs.2.2.2.1 x
    push Not at e; obtain ⟨i,hi⟩ := e
    rw [B.active hi]; exact B.armInside (hf i) x
  have par : B.s v ∘ B.mix v w f g = B.s v ∘ g := by
    funext x
    by_cases e : ∀ i, B.s (dest i w) x = 0
    · simp only [Function.comp_apply,B.base e]
    push Not at e; obtain ⟨i,hi⟩ := e
    have z := B.sideZero (i:=i) (x:=x) (w:=w) hi
    simp only [Function.comp_apply,B.active hi,B.parentObs (hf i),
      hs.2.2.1 x (by rw [z];norm_num),B.top]
  have neutral (x) (h : ∀ i, B.s (i::w) x = 0) : B.mix v w f g x = B.a v := by
    have z : B.s (side w) x ≠ 1 := by
      intro e
      have l := B.parent true (true::w) x (by change B.s (side w) x ≠ 0;rw [e];norm_num)
      exact zero_ne_one ((h true).symm.trans l)
    rw [B.base,hs.2.2.1 _ z]
    intro i
    cases i
    · exact h _
    by_contra ne
    exact zero_ne_one ((h true).symm.trans (B.parent false _ _ ne))
  refine ⟨⟨?_,?_,?_⟩,inside,neutral,par.symm ▸ hs.2.2.2.2.2 v,?_⟩
  · apply Continuous.if _ (B.armCont (hf false)) (Continuous.if _ (B.armCont (hf true)) hs.1)
    · intro x hx
      obtain ⟨z,e,k⟩ := boundary false x hx
      rw [B.armOff z,if_neg (not_not.mpr (k true (by decide))),e]
    intro x hx
    obtain ⟨z,e,k⟩ := boundary true x hx
    rw [B.armOff z,e]
  · intro x y h
    have he (i) : B.arm i v w (f i) x = B.arm i v w (f i) y := by
      have hh : B.val (dest i w) x = B.val (dest i w) y := Subtype.ext (B.get h _)
      simp only [arm,B.get h _,hh,(hf i).1.2.1 x y h]
    simp only [mix,B.get h _,he,hs.2.1 x y h]
  · intro j
    rcases B.splitS v j with ⟨a,ha⟩|rfl|⟨i,hi⟩
    · have con : B.s j ∘ B.mix v w f g = fun _ => a :=
        funext fun x => ha _ (ne_of_gt (by linarith [B.low _ _ (inside x)]))
      rw [con]; exact B.constLaw _ _
    · rw [par]; exact B.smallLaw _ (hs.2.2.2.2.2 _)
    by_cases eq : i::v = j
    · subst j; exact B.joinLaw hs hf lt i
    have nz (z) (h : B.s (i::v) z ≠ 1) : B.s j z = 0 := by
      by_contra ne; exact h (B.descend hi eq ne)
    have zj : B.s j (B.a (i::v)) = 0 := by
      obtain ⟨l,hl⟩ := hi
      cases l using List.reverseRecOn with
      | nil => exact False.elim (eq hl)
      | append_singleton p b =>
        have su : (b::i::v) <:+ j := ⟨p,by rw [← hl];simp⟩
        by_cases e : b::i::v = j
        · rw [← e]; exact B.off _ _
        by_contra ne
        exact zero_ne_one ((B.off b _).symm.trans (B.descend su e ne))
    have anc (t) : B.s j (B.γ i v t) = 0 := by
      obtain ⟨l,hl⟩ := hi
      cases l using List.reverseRecOn with
      | nil => exact False.elim (eq hl)
      | append_singleton p b =>
        have su : (b::i::v) <:+ j := ⟨p,by rw [← hl];simp⟩
        by_cases e : b::i::v = j
        · rw [← e]; exact B.deep _ _ _ _
        by_contra ne
        exact zero_ne_one ((B.deep b i v t).symm.trans (B.descend su e ne))
    have ej : B.s j ∘ B.mix v w f g = B.s j ∘ f i := by
      funext x
      simp only [Function.comp_apply]
      by_cases e : B.s (dest i w) x = 1
      · rw [B.big e]
      have no (b) : B.s (b::dest i w) x = 0 := by
        by_contra n; exact e (B.parent _ _ _ n)
      rw [(hf i).2.2.1 _ no,zj]
      by_cases h : B.s (dest i w) x ≠ 0
      · rw [B.active h, arm, if_neg e, anc]
      apply nz
      by_cases k : B.s (side w) x = 1
      · rw [B.base (fun b => B.sideNe b w x (by rw [k];norm_num))]
        linarith [hs.2.2.2.2.1 i x]
      rw [B.childObs hs hf _ _ k,B.armOff (not_ne_iff.mp h),B.off];norm_num
    rw [ej]; exact (hf i).1.2.2 j
  · intro x hx
    exact (congrFun par x).trans (by simp only [Function.comp_apply,hs.2.2.1 _ hx,B.top])

def g (v w : W) := (B.spare v w).choose
lemma gSpec (v w) : B.SideMap v w (B.g v w) := by
  obtain ⟨a,b,c,d,e,f,_⟩ := (B.spare v w).choose_spec
  exact ⟨a,b,c,d,e,f⟩
lemma coverK (v w) (z) (h : z ∈ B.K v) : z ∈ range (B.g v w) ∨ ∃ i, z ∈ B.K (i::v) :=
  (B.spare v w).choose_spec.2.2.2.2.2.2 _ h

def stage : ℕ → W → W → X → X
  | 0,v,_ => fun _ => B.a v
  | n+1,v,w => B.mix v w (fun i => stage n (i::v) (dest i w)) (B.g v w)

lemma spec (n v w) (l : rk w < rk v) : B.Node v w (B.stage n v w) := by
  induction n generalizing v w with
  | zero => exact B.constNode v w
  | succ n ih => exact B.join (B.gSpec v w) (fun i => ih _ _ (Tree.destRank l i)) l

lemma realized (n v w) (l : rk w < rk v) (x) :
    ∃ y, B.s w y = 1 ∧ B.stage n v w y = B.stage n v w x := by
  by_cases h : B.s w x = 1
  · exact ⟨x,h,rfl⟩
  have e (i) : B.s (i::w) x = 0 := by by_contra ne; exact h (B.parent _ _ _ ne)
  exact ⟨B.a w,B.top w,((B.spec n v w l).2.2.1 _ (fun i => B.off i w)).trans
    ((B.spec n v w l).2.2.1 _ e).symm⟩

lemma approx (n v w) (l : rk w < rk v) (ne : v ≠ []) {z} (h : z ∈ B.K v) :
    ∃ x, dist z (B.stage n v w x) ≤ (1/2:ℝ)^(n+v.length) := by
  induction n generalizing v w with
  | zero =>
    exact ⟨B.a v,by simpa only [stage,zero_add] using B.diam _ ne _ (B.part _ h) _ (B.inV v)⟩
  | succ n ih =>
    rcases B.coverK v w z h with ⟨x,rfl⟩|⟨i,hi⟩
    · by_cases e : B.s (side w) x = 1
      · refine ⟨x,?_⟩
        rw [stage,B.base (fun j => B.sideNe j w x (by rw [e];norm_num)),dist_self]
        positivity
      refine ⟨B.a w,?_⟩
      rw [(B.spec _ _ _ l).2.2.1 _ (fun i => B.off i w),(B.gSpec _ _).2.2.1 _ e,dist_self]
      positivity
    obtain ⟨x,hx⟩ := ih _ _ (Tree.destRank l i) (by simp) hi
    obtain ⟨y,sy,hy⟩ := B.realized n _ _ (Tree.destRank l i) x
    refine ⟨y,?_⟩
    rw [stage,B.big sy,hy]
    simpa only [List.length_cons,show n + (v.length+1) = n+1+v.length by omega] using hx

lemma diff (n v w) (l : rk w < rk v) (ne : v ≠ []) (x) :
    dist (B.stage n v w x) (B.stage (n+1) v w x) ≤ (1/2:ℝ)^(n+v.length) := by
  induction n generalizing v w with
  | zero =>
    simp only [zero_add]
    exact B.diam v ne _ ((B.spec 0 v w l).2.1 x) _ ((B.spec 1 v w l).2.1 x)
  | succ n ih =>
    by_cases e : ∀ i, B.s (dest i w) x = 0
    · rw [stage,B.base e,stage,B.base e,dist_self]; positivity
    push Not at e
    obtain ⟨i,hi⟩ := e
    rw [stage,B.active hi,stage,B.active hi]; simp only [arm]
    split
    · have p := ih _ _ (Tree.destRank l i) (by simp)
      simpa only [List.length_cons,show n + (v.length+1) = n+1+v.length by omega] using p
    rw [dist_self];positivity

lemma branch [CompactSpace X] (i : Bool) :
    ∃ f : X → X, B.Good f ∧ B.K [i] ⊆ range f := by
  have l : rk [] < rk [i] := by cases i <;> decide
  let F (n : ℕ) : C(X,X) := ⟨B.stage n [i] [], (B.spec n _ _ l).1.1⟩
  have b (n : ℕ) : dist (F n) (F (n+1)) ≤ (1/2:ℝ)*(1/2:ℝ)^n := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro x
    change dist (B.stage n [i] [] x) (B.stage (n+1) [i] [] x) ≤ _
    simpa only [List.length_cons,List.length_nil,zero_add,pow_succ,mul_comm] using
      B.diff n [i] [] l (by simp) x
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num : (1/2:ℝ)<1) b)
  refine ⟨f,B.closedGood hf (fun n => (B.spec _ _ _ l).1),?_⟩
  intro z hz
  rw [← (isCompact_range f.continuous).isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε hp
  have tn : Tendsto (fun n : ℕ => (1/2:ℝ)^(n+[i].length)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat _)
  obtain ⟨n,hn,dn⟩ := ((tn.eventually (gt_mem_nhds (half_pos hp))).and
    (hf.eventually (Metric.ball_mem_nhds f (half_pos hp)))).exists
  obtain ⟨x,hx⟩ := B.approx n [i] [] l (by simp) hz
  change dist z (F n x) ≤ _ at hx
  exact ⟨_,mem_range_self x,by linarith [dist_triangle z (F n x) (f x),
    ContinuousMap.dist_apply_le_dist (f:=F n) (g:=f) x,Metric.mem_ball.mp dn]⟩

include B in
lemma proofOfFrame [CompactSpace X] [Nonempty X] : IsTopologicalFractal X := by
  choose f hf hk using B.branch
  let g := B.g [] []
  have gg : B.Good g := ⟨(B.gSpec _ _).1,(B.gSpec _ _).2.1,
    fun j => B.smallLaw _ ((B.gSpec _ _).2.2.2.2.2 j)⟩
  let F : Fin 3 → X → X := ![g,f false,f true]
  apply B.conclude F
  · intro i; fin_cases i
    · exact gg
    · exact hf false
    exact hf true
  intro x
  rcases B.coverK [] [] x (by rw [B.root]; exact mem_univ _) with a|⟨i,h⟩
  · exact ⟨0,a⟩
  cases i
  · exact ⟨1,hk false h⟩
  exact ⟨2,hk true h⟩
end Frame

end
end Branch
end
open OMA.S_mo_313319
open Set Filter Topology
open scoped unitInterval NNReal
namespace Branch
noncomputable section
variable {X : Type*} [MetricSpace X]

def clip (x : ℝ) := min 1 (max 0 x)
lemma clipbd (x) : clip x ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
lemma clipzero {x} (h : x ≤ 0) : clip x = 0 := by
  rw [clip,max_eq_left h,min_eq_right zero_le_one]
lemma clipone {x} (h : 1 ≤ x) : clip x = 1 := min_eq_left (h.trans (le_max_right _ _))
lemma clipcont : Continuous clip := by unfold clip;fun_prop
lemma clipdiff (x y) : |clip x - clip y| ≤ |x - y| := by
  have h (x y : ℝ) : clip x - clip y ≤ |x-y| := by
    unfold clip
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
      simp only [max_eq_right hx,max_eq_left hx,max_eq_right hy,max_eq_left hy] <;>
      simp only [min_def] <;> split_ifs <;>
      linarith [le_abs_self (x-y),abs_nonneg (x-y)]
  exact abs_le.mpr ⟨by linarith [h y x,abs_sub_comm x y],h x y⟩

def cut (x : ℝ) : I := ⟨clip x,clipbd x⟩
lemma cutct : Continuous cut := clipcont.subtype_mk _
lemma cutval {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : (cut x:ℝ) = x := by
  change clip x = x; rw [clip,max_eq_right h.1,min_eq_right h.2]
lemma cut0 : cut 0 = 0 := Subtype.ext (clipzero le_rfl)
lemma cut1 : cut 1 = 1 := Subtype.ext (clipone le_rfl)

lemma lineIn (s t r : I) : line s t r ∈ uIcc s t := by
  rcases lt_trichotomy s t with l|rfl|g
  · rw [uIcc_of_le l.le]; exact lineMem l r
  · simp [line]
  rw [uIcc_comm,uIcc_of_le g.le]
  change Icc.convexComb s t r ∈ _
  rw [← Icc.convexComb_symm]
  exact lineMem g _

lemma lineDist (s t u v : I) :
    |(line s t u : ℝ) - line s t v| = |(s:ℝ)-t| * |(u:ℝ)-v| := by
  rw [abs_sub_comm (u:ℝ)]
  simp only [line,Icc.coe_convexComb]
  rw [show (1 - (u:ℝ))*s + u*t - ((1-(v:ℝ))*s + v*t) = ((s:ℝ)-t)*(v-u) by ring,abs_mul]

def Thin (A : Set X) := Dense Aᶜ
lemma Thin.sub {A E : Set X} (h : Thin A) (s : E ⊆ A) : Thin E := Dense.mono (compl_subset_compl.mpr s) h
lemma Thin.join {A E : Set X} (h : Thin A) (g : Thin E) (a : IsClosed A) : Thin (A ∪ E) := by
  rw [Thin,compl_union]
  exact Dense.inter_of_isOpen_left h g a.isOpen_compl
def Narrow (X : Type*) [MetricSpace X] := ∀ r : Road X, Thin (range r.p)

lemma linePath (b : Road X) (s t : I) :
    ∃ p : Path (b.p s) (b.p t), ∀ z, p z = b.p (line s t z) :=
  ⟨⟨⟨_,b.cp.comp (cline s t)⟩,congrArg b.p (lineZero s t),congrArg b.p (lineOne s t)⟩,fun _ => rfl⟩

lemma thinPoint (N : Narrow X) {R : Roads X} {V : Set X} {x y : X}
    (h : Walk R V x y) (ne : x ≠ y) : Thin ({x} : Set X) := by
  induction h with
  | refl => exact False.elim (ne rfl)
  | @tail b c _ e ih =>
    by_cases eq : x = b
    · obtain ⟨p,_,s,_,es,_⟩ := e
      exact (N p).sub (singleton_subset_iff.mpr ⟨s,es.trans eq.symm⟩)
    exact ih eq

lemma thinPath (N : Narrow X) {R : Roads X} {V : Set X} {x y : X}
    (h : Walk R V x y) (hx : x ∈ V) (ht : Thin ({x} : Set X)) :
    ∃ p : Path x y, range p ⊆ V ∧ Thin (range p) := by
  induction h with
  | refl => exact ⟨Path.refl x,by simpa, by simpa⟩
  | tail _ e ih =>
    obtain ⟨p,pm,pt⟩ := ih
    obtain ⟨b,_,s,t,es,et,st⟩ := e
    subst_vars
    obtain ⟨q,hq⟩ := linePath b s t
    refine ⟨p.trans q,?_,?_⟩
    · rw [Path.trans_range]
      exact union_subset pm (range_subset_iff.mpr (fun z => by rw [hq];exact st (lineIn s t z)))
    rw [Path.trans_range]
    exact pt.join ((N b).sub (range_subset_iff.mpr fun z => ⟨_,(hq z).symm⟩))
      (isCompact_range p.continuous).isClosed

lemma arrival (N : Narrow X) {R : Roads X} {V : Set X} {x d : X}
    (h : Walk R V x d) (hx : x ∈ V) (ne : x ≠ d) :
    ∃ b ∈ R.roads, ∃ s t : I, s ≠ t ∧ b.p t = d ∧ MapsTo b.p (uIcc s t) V ∧
      ∃ p : Path x (b.p s), range p ⊆ V ∧ Thin (range p) ∧ d ∉ range p := by
  let A := ∃ b ∈ R.roads, ∃ s t : I, s ≠ t ∧ b.p t = d ∧ MapsTo b.p (uIcc s t) V ∧
      ∃ p : Path x (b.p s), range p ⊆ V ∧ Thin (range p) ∧ d ∉ range p
  have ht := thinPoint N h ne
  have aux (y) (w : Walk R V x y) : A ∨
      ∃ p : Path x y, range p ⊆ V ∧ Thin (range p) ∧ d ∉ range p := by
    induction w with
    | refl => exact .inr ⟨Path.refl x,by simpa, by simpa,by simpa using ne.symm⟩
    | @tail y z _ e ih =>
      rcases ih with a|⟨p,pm,pt,pd⟩
      · exact .inl a
      obtain ⟨b,hb,s,t,es,et,st⟩ := e
      subst y; subst z
      obtain ⟨q,hq⟩ := linePath b s t
      by_cases he : d ∈ range q
      · obtain ⟨i,hi⟩ := he
        rw [hq] at hi
        refine .inl ⟨b,hb,s,line s t i,?_,hi,st.mono_left
          (uIcc_subset_uIcc left_mem_uIcc (lineIn s t i)),p,pm,pt,pd⟩
        exact fun e => pd ⟨1,p.target.trans ((congrArg b.p e).trans hi)⟩
      refine .inr ⟨p.trans q,?_,?_,?_⟩
      · rw [Path.trans_range]
        exact union_subset pm (range_subset_iff.mpr (fun z => by rw [hq]; exact st (lineIn s t z)))
      · rw [Path.trans_range]
        exact pt.join ((N b).sub (range_subset_iff.mpr fun z => ⟨_,(hq z).symm⟩))
          (isCompact_range p.continuous).isClosed
      rw [Path.trans_range]
      exact fun m => m.elim pd he
  exact (aux d h).resolve_right (fun ⟨p,_,_,pd⟩ => pd ⟨1,p.target⟩)

lemma splice {x y z : X} (p : Path x y) (q : Path y z) {δ : ℝ} (d : 0 < δ) (u : δ < 1)
    {g : X → ℝ} {L : ℝ} (hp : ∀ s t : I, |g (p s) - g (p t)| ≤ L * δ * |(s:ℝ)-t|)
    (hq : ∀ s t : I, |g (q s) - g (q t)| ≤ L * (1-δ) * |(s:ℝ)-t|) :
    ∃ r : Path x z, range r ⊆ range p ∪ range q ∧
      ∀ s t : I, |g (r s) - g (r t)| ≤ L * |(s:ℝ)-t| := by
  let f (t : I) := if (t:ℝ) ≤ δ then p (cut (t/δ)) else q (cut ((t-δ)/(1-δ)))
  have cont : Continuous f := by
    refine continuous_if_le continuous_subtype_val continuous_const
      (p.continuous.comp (cutct.comp (by fun_prop))).continuousOn
      (q.continuous.comp (cutct.comp (by fun_prop))).continuousOn ?_
    intro t ht
    change (t:ℝ) = δ at ht
    rw [ht,div_self d.ne',sub_self,zero_div,cut1,cut0,p.target,q.source]
  have a : f 0 = x := by simp [f,d.le,cut0]
  have b : f 1 = z := by simp [f,not_le.mpr u,div_self (show (1:ℝ)-δ ≠ 0 by linarith),cut1]
  refine ⟨⟨⟨f,cont⟩,a,b⟩,range_subset_iff.mpr ?_,?_⟩
  · intro t
    change f t ∈ _
    unfold f; split
    · exact Or.inl (mem_range_self _)
    exact Or.inr (mem_range_self _)
  change ∀ s t : I, |g (f s) - g (f t)| ≤ _
  have u' : 0 < 1-δ := by linarith
  have lo (t : I) (e : (t:ℝ) ≤ δ) : (cut (t/δ) : ℝ) = t/δ :=
    cutval ⟨div_nonneg t.property.1 d.le,(div_le_one d).mpr e⟩
  have hi (t : I) (e : δ ≤ (t:ℝ)) : (cut ((t-δ)/(1-δ)) : ℝ) = (t-δ)/(1-δ) :=
    cutval ⟨div_nonneg (sub_nonneg.mpr e) u'.le,(div_le_one u').mpr (by linarith [t.property.2])⟩
  have left (s t : I) (hs : (s:ℝ) ≤ δ) (ht : (t:ℝ) ≤ δ) :
      |g (f s) - g (f t)| ≤ L * |(s:ℝ)-t| := by
    unfold f
    rw [if_pos hs,if_pos ht]
    refine (hp _ _).trans ?_
    rw [lo s hs,lo t ht,← sub_div,abs_div,abs_of_pos d]; exact le_of_eq (by field_simp)
  have right (s t : I) (hs : δ ≤ (s:ℝ)) (ht : δ ≤ (t:ℝ)) :
      |g (f s) - g (f t)| ≤ L * |(s:ℝ)-t| := by
    have eq (r : I) (hr : δ ≤ (r:ℝ)) : f r = q (cut ((r-δ)/(1-δ))) := by
      unfold f; split
      · rename_i h
        rw [h.antisymm hr,div_self d.ne',sub_self,zero_div,cut1,cut0,p.target,q.source]
      rfl
    rw [eq s hs,eq t ht]
    refine (hq _ _).trans ?_
    rw [hi s hs,hi t ht,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos u']
    exact le_of_eq (by field_simp)
  have ord (s t : I) (st : (s:ℝ) ≤ t) : |g (f s) - g (f t)| ≤ L * |(s:ℝ)-t| := by
    by_cases e : (t:ℝ) ≤ δ
    · exact left s t (st.trans e) e
    by_cases a' : δ ≤ (s:ℝ)
    · exact right s t a' (a'.trans st)
    let m : I := ⟨δ,d.le,u.le⟩
    have h1 := left s m (le_of_not_ge a') le_rfl
    have h2 := right m t le_rfl (le_of_not_ge e)
    change |g (f s) - g (f m)| ≤ L * |(s:ℝ)-δ| at h1
    change |g (f m) - g (f t)| ≤ L * |δ-(t:ℝ)| at h2
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge a'))] at h1
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge e))] at h2
    rw [abs_of_nonpos (sub_nonpos.mpr st)]
    linarith [abs_sub_le (g (f s)) (g (f m)) (g (f t))]
  intro s t
  rcases le_total (s:ℝ) t with le|le
  · exact ord s t le
  rw [abs_sub_comm,abs_sub_comm (s:ℝ)]
  exact ord t s le

def Ramp (R : Roads X) (V O : Set X) (x d : X) (L : ℝ) (s : X → ℝ) (γ : Path x d) :=
  Continuous s ∧ R.Reg s ∧ (∀ y, s y ∈ Icc (0:ℝ) 1) ∧ (∀ y, y ∉ O → s y = 0) ∧
    (∀ᶠ y in 𝓝 d, s y = 1) ∧ s x = 0 ∧ range γ ⊆ V ∧ Thin (range γ) ∧
    ∀ u v, |s (γ u) - s (γ v)| ≤ L * |(u:ℝ)-v|

lemma betw (s t : I) (ne : s ≠ t) (r : ℝ) (hr : 0 < r) :
    ∃ m ∈ uIcc s t, 0 < |(m:ℝ)-t| ∧ |(m:ℝ)-t| < r ∧
    ∀ i : I, |(m:ℝ)-t| ≤ |(line s m i:ℝ)-t| := by
  rcases lt_or_gt_of_ne ne with l|l
  · let z := max (s:ℝ) (t-r/2)
    have zt : z < t := max_lt (show (s:ℝ)<t from l) (by linarith)
    have sz : (s:ℝ) ≤ z := le_max_left _ _
    let m : I := ⟨z,s.property.1.trans sz,zt.le.trans t.property.2⟩
    refine ⟨m,by rw [uIcc_of_le l.le]; exact ⟨sz,zt.le⟩,?_,?_,?_⟩
    · exact abs_pos.mpr (sub_ne_zero.mpr zt.ne)
    · rw [abs_of_neg (sub_neg.mpr zt)]
      change -(z - (t:ℝ)) < r
      linarith [show (t:ℝ)-r/2 ≤ z from le_max_right _ _]
    · intro i
      have h := lineIn s m i
      rw [uIcc_of_le (show s ≤ m from sz)] at h
      have hl : (line s m i:ℝ) ≤ m := h.2
      rw [abs_of_neg (sub_neg.mpr zt),abs_of_neg (sub_neg.mpr (hl.trans_lt zt))]
      linarith
  let z := min (s:ℝ) (t+r/2)
  have zt : (t:ℝ) < z := lt_min (show (t:ℝ)<s from l) (by linarith)
  have sz : z ≤ (s:ℝ) := min_le_left _ _
  let m : I := ⟨z,t.property.1.trans zt.le,sz.trans s.property.2⟩
  refine ⟨m,by rw [uIcc_of_ge l.le]; exact ⟨zt.le,sz⟩,?_,?_,?_⟩
  · exact abs_pos.mpr (sub_ne_zero.mpr zt.ne')
  · rw [abs_of_pos (sub_pos.mpr zt)]
    change z - (t:ℝ) < r
    linarith [show z ≤ (t:ℝ)+r/2 from min_le_right _ _]
  intro i
  have h := lineIn s m i
  rw [uIcc_of_ge (show m ≤ s from sz)] at h
  have hl : (m:ℝ) ≤ line s m i := h.1
  rw [abs_of_pos (sub_pos.mpr zt),abs_of_pos (sub_pos.mpr (zt.trans_le hl))]
  linarith

variable [CompactSpace X]

lemma makeRamp (N : Narrow X) {R : Roads X} {V O : Set X} {x d : X}
    (w : Walk R V x d) (xV : x ∈ V) (ne : x ≠ d) (o : IsOpen O) (od : d ∈ O)
    {L : ℝ} (l : 1 < L) : ∃ s γ, Ramp R V O x d L s γ := by
  obtain ⟨b,hb,s,t,st,bt,seg,p,pc,pt,pd⟩ := arrival N w xV ne
  let H := O \ range p
  have ho : IsOpen H := o.sdiff (isCompact_range p.continuous).isClosed
  have dh : d ∈ H := ⟨od,pd⟩
  obtain ⟨A,ao,ad,asub⟩ := normal_exists_closure_subset (isClosed_singleton (x:=d)) ho
    (singleton_subset_iff.mpr dh)
  obtain ⟨u,uz,uo,ub⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl
    isClosed_closure (disjoint_left.mpr (fun _ h e => h (asub e)))
  have at' : b.p t ∈ A := by rw [bt]; exact ad rfl
  obtain ⟨r,rp,rb⟩ := Metric.isOpen_iff.mp (ao.preimage b.cp) t at'
  obtain ⟨m,mm,mp,ml,mo⟩ := betw s t st (r/2) (half_pos rp)
  let ρ := |(m:ℝ)-t|
  let k := (1+L)/2
  have k1 : 1 < k := by unfold k;linarith
  have kp : 0 < k := by linarith
  have kl : k < L := by unfold k;linarith
  let C := k/ρ
  have cp : 0 < C := div_pos kp mp
  have ec : C*ρ = k := div_mul_cancel₀ _ mp.ne'
  let h (z : I) := k - C*|(z:ℝ)-t|
  have ch : Continuous h := by unfold h; fun_prop
  obtain ⟨q,hq⟩ := (⟨h,ch⟩ : C(I,ℝ)).exists_extension' (b.cp.isClosedEmbedding b.ip)
  let F : C(X,ℝ) := ⟨fun y => min (max (-1) (q y)) ((k+1)*u y-1),by fun_prop⟩
  have low (i : I) (e : ρ ≤ |(i:ℝ)-t|) : h i ≤ 0 := by
    unfold h; linarith [mul_le_mul_of_nonneg_left e cp.le]
  have eq (z : I) : F (b.p z) = max (-1) (h z) := by
    change min (max (-1) (q (b.p z))) ((k+1)*u (b.p z)-1) = _
    rw [show q (b.p z) = h z from congrFun hq z]
    apply min_eq_left
    have bo : -1 ≤ (k+1)*u (b.p z)-1 := by nlinarith [(ub (b.p z)).1]
    refine max_le bo ?_
    by_cases az : b.p z ∈ A
    · have e : u (b.p z) = 1 := uo (subset_closure az)
      rw [e]; unfold h; nlinarith [abs_nonneg ((z:ℝ)-t)]
    have e : r ≤ |(z:ℝ)-t| := by
      by_contra! e
      exact az (rb (by rwa [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]))
    have dm : ρ < r/2 := ml
    unfold h; linarith [mul_le_mul_of_nonneg_left (show 2*ρ ≤ |(z:ℝ)-t| by linarith) cp.le]
  have liph (i j : I) : |h i - h j| ≤ C * |(i:ℝ)-j| := by
    unfold h
    rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos cp]
    apply mul_le_mul_of_nonneg_left _ cp.le
    simpa only [sub_sub_sub_cancel_right,abs_sub_comm (j:ℝ) i] using
      abs_abs_sub_abs_le_abs_sub ((j:ℝ)-t) ((i:ℝ)-t)
  have lipF : Lip (F ∘ b.p) := by
    refine ⟨C,fun i j => ?_⟩
    simp only [Function.comp_apply,eq]
    have lm := abs_le.mp (liph i j)
    have nn := mul_nonneg cp.le (abs_nonneg ((i:ℝ)-j))
    rw [abs_le]
    simp only [max_def];split_ifs <;> constructor <;> linarith [lm.1,lm.2]
  obtain ⟨G,cG,rG,eG,bG⟩ := regularApprox R b hb F lipF (by norm_num : (0:ℝ)<1/2)
  let f := clip ∘ G
  have fp (z : I) : f (b.p z) = clip (h z) := by
    change clip (G (b.p z)) = _
    rw [eG (mem_range_self z), eq]
    rcases le_total (-1) (h z) with lz|lz
    · rw [max_eq_right lz]
    rw [max_eq_left lz, clipzero (by norm_num : (-1:ℝ) ≤ 0), clipzero (by linarith : h z ≤ 0)]
  have fz (y) (hy : y ∉ H) : f y = 0 := by
    have yu : u y = 0 := uz hy
    have hfy : F y ≤ -1 := (min_le_right _ _).trans (by rw [yu];linarith)
    exact clipzero (show G y ≤ 0 by linarith [(abs_le.mp (bG y)).2])
  have ge : 1 < G d := by
    rw [← bt,eG (mem_range_self _),eq]
    have e : h t = k := by simp [h]
    exact k1.trans_le (e.symm.le.trans (le_max_right _ _))
  obtain ⟨p₁,h₁⟩ := linePath b s m
  obtain ⟨p₂,h₂⟩ := linePath b m t
  let p' := p.trans p₁
  have fl (i) : f (p' i) = 0 := by
    have a : p' i ∈ range p ∪ range p₁ := by rw [← Path.trans_range]; exact mem_range_self _
    rcases a with a|⟨j,e⟩
    · exact fz _ (fun v => v.2 a)
    rw [← e,h₁,fp,clipzero (low _ (mo j))]
  let δ := 1 - k/L
  have lp : 0 < L := by linarith
  have dp : 0 < δ := sub_pos.mpr ((div_lt_one lp).mpr kl)
  have du : δ < 1 := sub_lt_self _ (div_pos kp lp)
  have flr (i j : I) : |f (p₂ i) - f (p₂ j)| ≤ L * (1-δ) * |(i:ℝ)-j| := by
    rw [h₂,h₂,fp,fp]
    refine (clipdiff _ _).trans ((liph _ _).trans ?_)
    rw [lineDist,← mul_assoc,ec,show L * (1-δ) = k by unfold δ; field_simp;ring]
  obtain ⟨p₃,s₃,l₃⟩ := splice p' p₂ dp du (g:=f) (L:=L) (fun i j => by
    rw [fl,fl,sub_self,abs_zero];positivity) flr
  have pr : range p₃ ⊆ range p ∪ range b.p := by
    apply s₃.trans
    rw [show range p' = _ from Path.trans_range p p₁]
    exact union_subset (union_subset subset_union_left
      (range_subset_iff.mpr (fun i => Or.inr ⟨_,(h₁ i).symm⟩)))
      (range_subset_iff.mpr (fun i => Or.inr ⟨_,(h₂ i).symm⟩))
  have pv : range p₃ ⊆ V := by
    apply s₃.trans
    rw [show range p' = _ from Path.trans_range p p₁]
    exact union_subset (union_subset pc (range_subset_iff.mpr fun i => by
      rw [h₁]; exact seg (uIcc_subset_uIcc left_mem_uIcc mm (lineIn _ _ _))))
      (range_subset_iff.mpr fun i => by
        rw [h₂]; exact seg (uIcc_subset_uIcc mm right_mem_uIcc (lineIn _ _ _)))
  have thin₃ := (pt.join (N b) (isCompact_range p.continuous).isClosed).sub pr
  have rg : R.Reg f := by
    intro a ha
    obtain ⟨K,hk⟩ := rG a ha
    exact ⟨K,fun i j => (clipdiff _ _).trans (hk i j)⟩
  have eo : ∀ᶠ y in 𝓝 d, f y = 1 :=
    ((cG.continuousAt.eventually (lt_mem_nhds ge))).mono fun y hy => clipone (le_of_lt hy)
  have fx : f x = 0 := fz x (fun h => h.2 ⟨0,p.source⟩)
  subst d
  exact ⟨f,p₃,clipcont.comp cG,rg,fun y => clipbd _,fun y hy => fz y (fun h => hy h.1),
    eo,fx,pv,thin₃,l₃⟩

variable [LocallyConnectedSpace X]
lemma connOpen {U : Set X} {z : X} (hu : U ∈ 𝓝 z) :
    ∃ V, IsOpen V ∧ IsConnected V ∧ z ∈ V ∧ closure V ⊆ U := by
  obtain ⟨F,hF,cF,fU⟩ := exists_mem_nhds_isClosed_subset hu
  obtain ⟨V,⟨o,m,c⟩,s⟩ := (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp hF
  exact ⟨V,o,c,m,(closure_minimal s cF).trans fU⟩

lemma tinyArea (N : Narrow X) (R : System X) {V : Set X} (vo : IsOpen V) (vc : IsConnected V)
    {K : Set X} (kc : IsCompact K) {L : Set X} (lc : IsClosed L) (ks : K ⊆ V \ L)
    {c : X} (dc : c ∈ R.D) (cv : c ∈ V) (ct : Thin ({c} : Set X)) :
    ∃ A E, IsCompact A ∧ IsConnected A ∧ c ∈ A ∧ K ⊆ A ∧ A ⊆ V ∧
      IsClosed E ∧ Thin E ∧ A ∩ L ⊆ E := by
  let P (S : Set X) := ∃ A E, IsCompact A ∧ IsConnected A ∧ c ∈ A ∧ S ⊆ A ∧ A ⊆ V ∧
    IsClosed E ∧ Thin E ∧ A ∩ L ⊆ E
  refine kc.induction_on (p:=P) ?_ ?_ ?_ ?_
  · exact ⟨{c},{c},isCompact_singleton,isConnected_singleton,rfl,empty_subset _,
      singleton_subset_iff.mpr cv,isClosed_singleton,ct,inter_subset_left⟩
  · rintro _ _ sub ⟨A,E,k,h,a,s,r,p,q,b⟩
    exact ⟨A,E,k,h,a,sub.trans s,r,p,q,b⟩
  · rintro _ _ ⟨A,E,k,h,a,s,r,p,q,b⟩ ⟨B,F,k',h',a',s',r',p',q',b'⟩
    refine ⟨A ∪ B,E ∪ F,k.union k',h.union ⟨c,a,a'⟩ h',Or.inl a,union_subset_union s s',
      union_subset r r',p.union p',q.join q' p,?_⟩
    rintro y ⟨u|v,m⟩
    · exact Or.inl (b ⟨u,m⟩)
    exact Or.inr (b' ⟨v,m⟩)
  intro z hz
  obtain ⟨O,o,k,m,s⟩ := connOpen ((vo.sdiff lc).mem_nhds (ks hz))
  obtain ⟨b,db,ob⟩ := R.dense.exists_mem_open o ⟨z,m⟩
  obtain ⟨p,ps,pt⟩ := thinPath N (R.travel vo vc dc db cv (s (subset_closure ob)).1) cv ct
  have c0 : c ∈ range p := ⟨0,p.source⟩
  have c1 : b ∈ range p := ⟨1,p.target⟩
  have pc := isCompact_range p.continuous
  refine ⟨O,mem_nhdsWithin_of_mem_nhds (o.mem_nhds m),
    closure O ∪ range p,range p,isClosed_closure.isCompact.union pc,
    k.closure.union ⟨b,subset_closure ob,c1⟩ (isConnected_range p.continuous),
    Or.inr c0,subset_closure.trans subset_union_left,union_subset (s.trans sdiff_subset) ps,
    pc.isClosed,pt,?_⟩
  rintro y ⟨uy|uy,hy⟩
  · exact ((s uy).2 hy).elim
  exact uy

structure Tile (R : System X) where
  V : Set X
  U : Set X
  K : Set X
  F : Set X
  a : X
  s : X → ℝ
  vo : IsOpen V
  vc : IsConnected V
  uo : IsOpen U
  uc : IsConnected U
  uv : U ⊆ V
  kc : IsCompact K
  kv : K ⊆ V
  fc : IsClosed F
  ft : Thin F
  af : a ∈ F
  ad : a ∈ R.D
  au : a ∈ U
  cs : Continuous s
  reg : R.Reg s
  bd : ∀ x, s x ∈ Icc (0:ℝ) 1
  lo : ∀ x ∈ V, 1/4 ≤ s x
  hi : ∀ x ∈ U, s x = 1

variable {R : System X}
structure Outer (B : Tile R) (L ε : ℝ) where
  O : Set X
  x : X
  V : Set X
  K : Set X
  H : Set X
  s : X → ℝ
  p : Path B.a x
  oo : IsOpen O
  ou : closure O ⊆ B.U \ B.F
  xd : x ∈ R.D
  vo : IsOpen V
  vc : IsConnected V
  vs : V ⊆ O
  xv : x ∈ V
  kc : IsCompact K
  kv : K ⊆ V
  hc : IsClosed H
  hx : x ∈ interior H
  hk : H ⊆ interior K
  diam : ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ ε
  ramp : Ramp R.toRoads B.U O B.a x L s p
  high : ∀ z ∈ V, s z = 1

namespace Outer
variable {B : Tile R} {L ε : ℝ}
lemma create (N : Narrow X) (B : Tile R) {W G : Set X} (wo : IsOpen W) (wc : IsConnected W)
    (wa : B.a ∈ W) (wu : W ⊆ B.U) (gc : IsClosed G) (gt : Thin G)
    (lp : 1 < L) (ep : 0 < ε) :
    ∃ Q : Outer B L ε, range Q.p ⊆ W ∧ closure Q.O ⊆ W \ G := by
  have ht := B.ft.join gt B.fc
  obtain ⟨d,wd,nd⟩ := (show Dense (B.F ∪ G)ᶜ from ht).inter_open_nonempty W wo ⟨B.a,wa⟩
  have op := wo.sdiff (B.fc.union gc)
  obtain ⟨x,dx,wx,nx⟩ := R.dense.exists_mem_open op ⟨d,wd,nd⟩
  have ne : B.a ≠ x := fun e => nx (Or.inl (e ▸ B.af))
  obtain ⟨O,oo,_,xo,os⟩ := connOpen (op.mem_nhds (show x ∈ W \ (B.F ∪ G) from ⟨wx,nx⟩))
  obtain ⟨s,p,cs,reg,bd,off,hi,low,ps,pt,rate⟩ := makeRamp N
    (R.travel wo wc B.ad dx wa wx) wa ne oo xo lp
  obtain ⟨V,vo,vc,xv,vs⟩ := connOpen (inter_mem (oo.mem_nhds xo)
    (inter_mem (Metric.ball_mem_nhds x (half_pos ep)) hi))
  obtain ⟨K,km,kc,ks⟩ := exists_mem_nhds_isClosed_subset (vo.mem_nhds xv)
  obtain ⟨H,hm,hc,hs⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr km))
  have hdiam (y) (hy : y ∈ V) (z) (hz : z ∈ V) : dist y z ≤ ε := by
    linarith [dist_triangle_right y z x,Metric.mem_ball.mp (vs (subset_closure hy)).2.1,
      Metric.mem_ball.mp (vs (subset_closure hz)).2.1]
  refine ⟨⟨O,x,V,K,H,s,p,oo,?_,dx,vo,vc,(subset_closure.trans vs).trans inter_subset_left,
    xv,kc.isCompact,ks,hc,mem_interior_iff_mem_nhds.mpr hm,hs,hdiam,
    ⟨cs,reg,bd,off,hi,low,ps.trans wu,pt,rate⟩,
    fun z hz => (vs (subset_closure hz)).2.2⟩,ps,?_⟩
  · exact fun _ h => ⟨wu (os h).1,fun f => (os h).2 (Or.inl f)⟩
  exact fun _ h => ⟨(os h).1,fun f => (os h).2 (Or.inr f)⟩

lemma twins (N : Narrow X) (B : Tile R) (L : Bool → ℝ) (lp : ∀ i, 1 < L i)
    (ep : 0 < ε) :
    ∃ Q : ∀ i, Outer B (L i) ε, ∀ i j, i ≠ j →
      Disjoint (Q i).O (Q j).O ∧ Disjoint (range (Q i).p) (Q j).O := by
  obtain ⟨A,_,_⟩ := create N B B.uo B.uc B.au Subset.rfl B.fc B.ft (lp false) ep
  have an : B.a ∈ B.U \ closure A.O := ⟨B.au,fun h => (A.ou h).2 B.af⟩
  obtain ⟨W,wo,wc,wa,ws⟩ := connOpen ((B.uo.sdiff isClosed_closure).mem_nhds an)
  obtain ⟨_,_,_,_,_,_,_,at',_⟩ := A.ramp
  obtain ⟨D,dp,ds⟩ := create N B wo wc wa ((subset_closure.trans ws).trans sdiff_subset)
    (isCompact_range A.p.continuous).isClosed at' (lp true) ep
  have da : Disjoint D.O A.O := disjoint_left.mpr fun _ h k =>
    (ws (subset_closure (ds (subset_closure h)).1)).2 (subset_closure k)
  have dpa : Disjoint (range D.p) A.O := disjoint_left.mpr fun _ h k =>
    (ws (subset_closure (dp h))).2 (subset_closure k)
  have apd : Disjoint (range A.p) D.O := disjoint_left.mpr fun _ h k => (ds (subset_closure k)).2 h
  refine ⟨fun i => Bool.rec (motive:=fun i => Outer B (L i) ε) A D i,?_⟩
  intro i j h
  cases i <;> cases j <;> try contradiction
  · exact ⟨da.symm,apd⟩
  exact ⟨da,dpa⟩
end Outer
structure Link (B : Tile R) (L ε : ℝ) where
  next : Tile R
  O : Set X
  p : Path B.a next.a
  sub : next.V ⊆ O
  out : O ⊆ B.U \ B.F
  supp : ∀ x, x ∉ O → next.s x = 0
  within : range p ⊆ B.U
  arrive : range p ⊆ next.F
  diam : ∀ x ∈ next.V, ∀ y ∈ next.V, dist x y ≤ ε
  slope : ∀ t u, |next.s (p t) - next.s (p u)| ≤ L * |(t:ℝ)-u|

structure Split (B : Tile R) (L : Bool → ℝ) (ε : ℝ) where
  link : ∀ i, Link B (L i) ε
  avoid : ∀ i j, i ≠ j →
    Disjoint (link i).O (link j).O ∧ Disjoint (range (link i).p) (link j).O
  A : Set X
  G : Set X
  compact : IsCompact A
  go : IsOpen G
  gc : IsConnected G
  ga : B.a ∈ G
  ag : A ⊆ G
  gv : closure G ⊆ B.V
  cover : ∀ z ∈ B.K, z ∈ A ∨ ∃ i, z ∈ (link i).next.K
  bound : ∀ i x, x ∈ closure G → (link i).next.s x ≤ 3/4

set_option maxHeartbeats 1000000 in
lemma Outer.finish (N : Narrow X) {B : Tile R} {L ε : ℝ} (Q : Outer B L ε) (lp : 1 < L)
    {A E : Set X} (ac : IsCompact A) (ec : IsClosed E) (et : Thin E) (ae : A ∩ Q.H ⊆ E) :
    ∃ l : Link B L ε, l.O = Q.O ∧ l.next.K = Q.K ∧ range l.p ⊆ range Q.p ∪ Q.O ∧
      ∀ z ∈ A, l.next.s z ≤ 1/2 := by
  obtain ⟨sc,sr,sb,so,_,_,ps,pt,pr⟩ := Q.ramp
  have ht := et.join pt ec
  have pc := (isCompact_range Q.p.continuous).isClosed
  obtain ⟨z,hz,zn⟩ := (show Dense (E ∪ range Q.p)ᶜ from ht).inter_open_nonempty _
    isOpen_interior ⟨Q.x,Q.hx⟩
  obtain ⟨d,dd,dh,dn⟩ := R.dense.exists_mem_open
    (isOpen_interior.sdiff (ec.union pc)) ⟨z,hz,zn⟩
  have ne : Q.x ≠ d := fun e => dn (Or.inr ⟨1,Q.p.target.trans e⟩)
  have dv := Q.kv (interior_subset (Q.hk (interior_subset dh)))
  let D := Q.V \ (A ∪ range Q.p)
  have dm : d ∈ D := ⟨dv,fun h => dn (h.imp (fun da => ae ⟨da,interior_subset dh⟩) id)⟩
  obtain ⟨b,q,bc,br,bb,bo,bh,_,qs,qt,qr⟩ := makeRamp N
    (R.travel Q.vo Q.vc Q.xd dd Q.xv dv) Q.xv ne (Q.vo.sdiff (ac.isClosed.union pc)) dm lp
  let s (y : X) := (Q.s y + b y)/2
  have reg : R.Reg s := by
    intro a ha
    obtain ⟨k,hk⟩ := sr a ha
    obtain ⟨l,hl⟩ := br a ha
    refine ⟨(k+l)/2,fun x y => ?_⟩
    have h := abs_le.mp (hk x y)
    have j := abs_le.mp (hl x y)
    simp only [Function.comp_apply,s] at h j ⊢
    rw [abs_le]; constructor <;> linarith
  have sb' (y) : s y ∈ Icc (0:ℝ) 1 := by
    unfold s
    constructor <;> linarith [(sb y).1,(sb y).2,(bb y).1,(bb y).2]
  have bz (t) : b (Q.p t) = 0 := bo _ fun h => h.2 (Or.inr (mem_range_self _))
  have sz (t) : Q.s (q t) = 1 := Q.high _ (qs (mem_range_self _))
  have hp (t u : I) : |s (Q.p t) - s (Q.p u)| ≤ L * (1/2) * |(t:ℝ)-u| := by
    unfold s
    rw [bz,bz,abs_le]
    constructor <;> linarith [abs_le.mp (pr t u)]
  have hq (t u : I) : |s (q t) - s (q u)| ≤ L * (1-1/2) * |(t:ℝ)-u| := by
    unfold s
    rw [sz,sz,abs_le]
    constructor <;> linarith [abs_le.mp (qr t u)]
  obtain ⟨p,sub,rate⟩ := splice Q.p q (δ:=(1:ℝ)/2) (by norm_num) (by norm_num) hp hq
  obtain ⟨U,uo,uc,du,us⟩ := connOpen (inter_mem (Q.vo.mem_nhds dv) bh)
  have uv : U ⊆ Q.V := (subset_closure.trans us).trans inter_subset_left
  have ou : Q.O ⊆ B.U \ B.F := subset_closure.trans Q.ou
  have q' := qs.trans Q.vs
  let C : Tile R := ⟨Q.V,U,Q.K,range p,d,s,Q.vo,Q.vc,uo,uc,uv,Q.kc,Q.kv,
    (isCompact_range p.continuous).isClosed,(pt.join qt pc).sub sub,⟨1,p.target⟩,dd,du,
    (sc.add bc).div_const 2,reg,sb',fun y hy => by
      unfold s; rw [Q.high y hy]; linarith [(bb y).1], fun y hy => by
      have by' : b y = 1 := (us (subset_closure hy)).2
      unfold s; rw [Q.high y (uv hy),by']; norm_num⟩
  have supp (y : X) (ny : y ∉ Q.O) : s y = 0 := by
    unfold s
    rw [so _ ny,bo _ (fun h => ny (Q.vs h.1))]; norm_num
  refine ⟨⟨C,Q.O,p,Q.vs,ou,supp,sub.trans (union_subset ps (q'.trans (ou.trans sdiff_subset))),
    Subset.rfl,Q.diam,rate⟩,rfl,rfl,sub.trans (union_subset_union Subset.rfl q'),?_⟩
  intro y hy
  change (Q.s y + b y)/2 ≤ 1/2
  rw [bo y (fun h => h.2 (Or.inl hy))]
  linarith [(sb y).2]

lemma makeSplit (N : Narrow X) (B : Tile R) (L : Bool → ℝ) (lp : ∀ i, 1 < L i)
    {ε : ℝ} (ep : 0 < ε) : Nonempty (Split B L ε) := by
  obtain ⟨Q,dis⟩ := Outer.twins N B L lp ep
  let K := B.K \ ⋃ i, interior (Q i).K
  let H := ⋃ i, (Q i).H
  have kc : IsCompact K := B.kc.diff (isOpen_iUnion fun i => isOpen_interior)
  have hc : IsClosed H := isClosed_iUnion_of_finite fun i => (Q i).hc
  have ks : K ⊆ B.V \ H := by
    rintro x ⟨h,n⟩
    refine ⟨B.kv h,fun r => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp r
    exact n (mem_iUnion.mpr ⟨i,(Q i).hk hi⟩)
  obtain ⟨A,E,ac,con,aa,ka,av,ec,et,ae⟩ :=
    tinyArea N R B.vo B.vc kc hc ks B.ad (B.uv B.au) (B.ft.sub (singleton_subset_iff.mpr B.af))
  choose l lo lk ls lb using fun i => (Q i).finish N (lp i) ac ec et
    (fun _ h => ae ⟨h.1,mem_iUnion.mpr ⟨i,h.2⟩⟩)
  let D := B.V ∩ ⋂ i, {z | (l i).next.s z < 3/4}
  have op : IsOpen D := B.vo.inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt (l i).next.cs continuous_const)
  have ad : A ⊆ D := fun z hz =>
    ⟨av hz,mem_iInter.mpr fun i => (lb i z hz).trans_lt (by norm_num : (1:ℝ)/2 < 3/4)⟩
  obtain ⟨U,uo,au,us⟩ := normal_exists_closure_subset ac.isClosed op ad
  let G := connectedComponentIn U B.a
  have gs : closure G ⊆ D := (closure_mono (connectedComponentIn_subset _ _)).trans us
  refine ⟨⟨l,?_,A,G,ac,uo.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr (au aa),
    mem_connectedComponentIn (au aa),con.isPreconnected.subset_connectedComponentIn aa au,
    gs.trans inter_subset_left,?_,fun i z hz => le_of_lt (mem_iInter.mp (gs hz).2 i)⟩⟩
  · intro i j ne
    rw [lo i,lo j]
    exact ⟨(dis i j ne).1,Disjoint.mono_left (ls i)
      (disjoint_union_left.mpr ⟨(dis i j ne).2,(dis i j ne).1⟩)⟩
  intro z hz
  by_cases h : z ∈ ⋃ i, interior (Q i).K
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact Or.inr ⟨i,by rw [lk i]; exact interior_subset hi⟩
  exact Or.inl (ka ⟨hz,h⟩)

lemma networkRoutes (R : System X) (P : W → X → ℝ) (U : Set X)
    (reg : ∀ b ∈ R.roads, ∃ L : ℝ, 0 ≤ L ∧
      ∀ j x y, b.p x ∈ U → b.p y ∈ U → |P j (b.p x) - P j (b.p y)| ≤ L * |(x:ℝ)-y|) :
    Routes P R.D U := by
  intro V sub vo vc a ha c hc
  let H := Relation.ReflTransGen (Hop P V)
  suffices step : ∀ {x y}, segmentIn R.toRoads V x y → H x y by
    have travel := R.travel vo vc ha.1 hc.1 ha.2 hc.2
    clear hc
    induction travel with
    | refl => exact .refl
    | tail _ h ih => exact Relation.ReflTransGen.trans ih (step h)
  rintro _ _ ⟨b,hb,s,t,rfl,rfl,m⟩
  obtain ⟨L,ln,bd⟩ := reg b hb
  have hop (x y : I) (hx : x ∈ uIcc s t) (hy : y ∈ uIcc s t)
      (d : |(x:ℝ)-y| < (3/4)/(L+1)) : H (b.p x) (b.p y) := by
    have ins (u) := m (uIcc_subset_uIcc hx hy (lineIn x y u))
    refine Relation.ReflTransGen.single ⟨b.p ∘ line x y,b.cp.comp (cline _ _),
      by simp [lineZero],by simp [lineOne],range_subset_iff.mpr ins,?_⟩
    intro j u v
    refine (bd j _ _ (sub (ins u)) (sub (ins v))).trans ?_
    rw [lineDist,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith [(lt_div_iff₀ (by positivity : 0 < L+1)).mp d,abs_nonneg ((x:ℝ)-y)]
  suffices pair : H (b.p s) (b.p t) ∧ H (b.p t) (b.p s) from pair.1
  refine isPreconnected_uIcc.induction₂ (fun x y => H (b.p x) (b.p y) ∧ H (b.p y) (b.p x)) ?_
    (fun _ _ _ _ _ _ h k => ⟨Relation.ReflTransGen.trans h.1 k.1,
      Relation.ReflTransGen.trans k.2 h.2⟩) (fun _ _ _ _ h => h.symm) left_mem_uIcc right_mem_uIcc
  intro x hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x (by positivity : (0:ℝ) < (3/4)/(L+1)))] with y hy d
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq] at d
  exact ⟨hop x y hx hy (by rwa [abs_sub_comm]),hop y x hy hx d⟩

lemma Tree.few (T : Tree X) (v : W) {U : Set X} (lo : ∀ x ∈ U, 1/4 ≤ T.s v x)
    (hi : ∀ i x, x ∈ U → T.s (i::v) x ≤ 3/4) (j : W) :
    j = v ∨ (∃ i, j = i::v) ∨ ∃ a, ∀ x ∈ U, T.s j x = a := by
  rcases T.splitS v j with ⟨a,h⟩|rfl|⟨i,hs⟩
  · exact Or.inr (Or.inr ⟨a,fun x hx => h x (by linarith [lo x hx])⟩)
  · exact Or.inl rfl
  by_cases eq : i::v = j
  · exact Or.inr (Or.inl ⟨i,eq.symm⟩)
  refine Or.inr (Or.inr ⟨0,fun x hx => ?_⟩)
  by_contra nz
  linarith [T.descend hs eq nz,hi i x hx]

lemma treeRoutes (R : System X) (T : Tree X) (v : W) (G : Set X)
    (reg : ∀ j, R.Reg (T.s j))
    (lo : ∀ x ∈ closure G, 1/4 ≤ T.s v x)
    (hi : ∀ i x, x ∈ closure G → T.s (i::v) x ≤ 3/4) : Routes T.s R.D G := by
  apply networkRoutes
  intro b hb
  obtain ⟨k,hk⟩ := reg v b hb
  obtain ⟨l,hl⟩ := reg (false::v) b hb
  obtain ⟨m,hm⟩ := reg (true::v) b hb
  let L := |k|+|l|+|m|
  have lp : 0 ≤ L := by unfold L; positivity
  refine ⟨L,lp,?_⟩
  intro j x y xg yg
  have lift (j : W) (r : ℝ) (e : r ≤ L)
      (h : |(T.s j ∘ b.p) x - (T.s j ∘ b.p) y| ≤ r * |(x:ℝ)-y|) :
      |T.s j (b.p x) - T.s j (b.p y)| ≤ L * |(x:ℝ)-y| :=
    h.trans (mul_le_mul_of_nonneg_right e (abs_nonneg _))
  rcases T.few v lo hi j with rfl|⟨i,rfl⟩|⟨a,h⟩
  · exact lift _ k (by unfold L; linarith [le_abs_self k,abs_nonneg l,abs_nonneg m]) (hk x y)
  · cases i
    · exact lift _ l (by unfold L; linarith [le_abs_self l,abs_nonneg k,abs_nonneg m]) (hl x y)
    exact lift _ m (by unfold L; linarith [le_abs_self m,abs_nonneg k,abs_nonneg l]) (hm x y)
  rw [h _ (subset_closure xg),h _ (subset_closure yg),sub_self,abs_zero]
  exact mul_nonneg lp (abs_nonneg _)

lemma Tree.spareMap (T : Tree X) (R : System X) (reg : ∀ j, R.Reg (T.s j))
    (v w : W) (a : X) (ad : a ∈ R.D) {A G : Set X} (ac : IsCompact A)
    (ag : A ⊆ G) (go : IsOpen G) (gc : IsConnected G) (ga : a ∈ G)
    (lo : ∀ x ∈ closure G, 1/4 ≤ T.s v x)
    (hi : ∀ i x, x ∈ closure G → T.s (i::v) x ≤ 3/4) :
    ∃ g : X → X, Continuous g ∧ T.Respects g ∧ (∀ x, T.s (side w) x ≠ 1 → g x = a) ∧
      (∀ x, g x ∈ closure G) ∧ (∀ j, T.Small (T.s j ∘ g)) ∧ A ⊆ range g := by
  obtain ⟨g,cg,res,off,m,cov,small⟩ := T.fill T.s G (side w) a R.dense
    (treeRoutes R T v G reg lo hi) ac ag go gc ad ga T.cs
  refine ⟨g,cg,res,off,m,?_,cov⟩
  intro j t ht to1 x y near
  rcases to1.eq_or_lt with rfl|lt
  · simp only [Function.comp_apply,mul_one]
    have bx := T.bd j (g x)
    have by' := T.bd j (g y)
    rcases T.few v lo hi j with eq|⟨i,eq⟩|⟨b,h⟩
    · rw [eq] at bx by' ⊢
      rw [abs_le]; constructor <;> linarith [lo _ (m x),lo _ (m y),bx.2,by'.2]
    · rw [eq] at bx by' ⊢
      rw [abs_le]; constructor <;> linarith [hi i _ (m x),hi i _ (m y),bx.1,by'.1]
    rw [h _ (m x),h _ (m y)]; norm_num
  exact small t ht lt x y near j

lemma rootTile [ConnectedSpace X] [Nontrivial X] (R : System X) (N : Narrow X) :
    ∃ B : Tile R, B.K = univ := by
  obtain ⟨a,ad,_⟩ := R.dense.exists_mem_open isOpen_univ univ_nonempty
  obtain ⟨x,hx⟩ := exists_ne a
  obtain ⟨d,dd,hd⟩ := R.dense.exists_mem_open (isOpen_compl_singleton (x:=a)) ⟨x,hx⟩
  have ft := thinPoint N (R.travel isOpen_univ isConnected_univ ad dd (mem_univ _) (mem_univ _))
    (fun e => hd (mem_singleton_iff.mpr e.symm))
  refine ⟨⟨univ,univ,univ,{a},a,fun _ => 1,isOpen_univ,isConnected_univ,isOpen_univ,
    isConnected_univ,Subset.rfl,isCompact_univ,Subset.rfl,isClosed_singleton,ft,rfl,ad,
    mem_univ _,continuous_const,?_,fun _ => ⟨zero_le_one,le_rfl⟩,fun _ _ => by norm_num,
    fun _ _ => rfl⟩,rfl⟩
  exact fun _ _ => ⟨0,fun _ _ => by simp⟩

set_option maxHeartbeats 2000000 in
lemma narrowCase [ConnectedSpace X] [Nontrivial X] (R : System X) (N : Narrow X) :
    IsTopologicalFractal X := by
  classical
  obtain ⟨B₀,k₀⟩ := rootTile R N
  let L (v : W) (i : Bool) := larger (i::v)
  let eps (v : W) := (1/2:ℝ)^(v.length+1)
  let splitAt (v : W) (B : Tile R) : Split B (L v) (eps v) :=
    Classical.choice (makeSplit N B (L v) (fun i => largergt _) (by unfold eps; positivity))
  let B : W → Tile R := List.rec (motive:=fun _ => Tile R) B₀
    (fun i v b => ((splitAt v b).link i).next)
  let Z (v) := splitAt v (B v)
  let l (i : Bool) (v : W) := (Z v).link i
  have act (i v x) (h : (B (i::v)).s x ≠ 0) : x ∈ (l i v).O := by
    by_contra n
    exact h ((l i v).supp x n)
  let T : Tree X := {
    s := fun w => (B w).s
    cs := fun w => (B w).cs
    bd := fun w => (B w).bd
    parent := fun i w x h => (B w).hi _ ((l i w).out (act i w x h)).1
    excl := fun i j w x ne h => (l j w).supp x
      (fun m => disjoint_left.mp ((Z w).avoid i j ne).1 (act i w x h) m)
    found := fun w => ⟨(B w).a,(B w).hi _ (B w).au⟩ }
  suffices h : Nonempty (Frame X) by exact h.some.proofOfFrame
  refine ⟨⟨T,fun v => (B v).V,fun v => (B v).K,fun v => (B v).a,fun i v => (l i v).p,
    fun i v => (l i v).p.continuous,fun i v => (l i v).p.source,fun i v => (l i v).p.target,
    fun v => (B v).uv (B v).au,fun i v => (l i v).within.trans (B v).uv,
    fun i v => (l i v).sub.trans ((l i v).out.trans (sdiff_subset.trans (B v).uv)),
    k₀,fun v => (B v).kv,?_,fun v => (B v).lo,fun v => (B v).hi _ (B v).au,
    fun i v => (l i v).supp _ (fun h => ((l i v).out h).2 (B v).af),
    fun i v t => (B v).hi _ ((l i v).within (mem_range_self _)),
    fun i k v t h => (l k v).supp _ (fun m =>
      disjoint_left.mp ((Z v).avoid i k h).2 (mem_range_self _) m),
    fun k i v t => (l k (i::v)).supp _ (fun m =>
      ((l k (i::v)).out m).2 ((l i v).arrive (mem_range_self _))),
    fun i v => (l i v).slope,?_⟩⟩
  · rintro (_|⟨i,v⟩) h
    · contradiction
    exact (l i v).diam
  intro v w
  obtain ⟨g,cg,res,off,m,small,cov⟩ := T.spareMap R (fun j => (B j).reg) v w
    (B v).a (B v).ad (Z v).compact (Z v).ag (Z v).go (Z v).gc (Z v).ga
    (fun x hx => (B v).lo _ ((Z v).gv hx)) (Z v).bound
  refine ⟨g,cg,res,off,fun x => (Z v).gv (m x),fun i x => (Z v).bound i _ (m x),
    small,fun z hz => ?_⟩
  exact ((Z v).cover z hz).imp (fun h => cov h) (fun h => h)

def dial (p : X → I) : W → X → ℝ
  | [], x => 2 * (p x:ℝ) - 1
  | i::v, x => 4 * dial p v x + if i then 1 else -1

lemma dialTree {p : X → I} (cp : Continuous p) (sur : Function.Surjective p) :
    ∃ T : Tree X, ∀ x y, p x = p y → T.Near 0 x y := by
  let s (v : W) (x : X) := clip (2 - 2 * |dial p v x|)
  have ct (v : W) : Continuous (dial p v) := by
    induction v with
    | nil => change Continuous (fun x => 2 * (p x:ℝ) - 1); fun_prop
    | cons i v ih =>
      change Continuous (fun x => 4 * dial p v x + if i then (1:ℝ) else -1)
      exact (continuous_const.mul ih).add continuous_const
  have inside (v x) (h : s v x ≠ 0) : |dial p v x| < 1 := by
    by_contra! e
    exact h (clipzero (by linarith))
  have all (v : W) (r : ℝ) (hr : |r| ≤ 1) : ∃ x, dial p v x = r := by
    induction v generalizing r with
    | nil =>
      obtain ⟨x,h⟩ := sur ⟨(r+1)/2,by constructor <;> linarith [abs_le.mp hr]⟩
      refine ⟨x,?_⟩
      rw [dial,h]; change 2*((r+1)/2)-1 = r; ring
    | cons i v ih =>
      obtain ⟨x,h⟩ := ih ((r - if i then 1 else -1)/4)
        (by cases i <;> norm_num [abs_le] <;> constructor <;> linarith [abs_le.mp hr])
      refine ⟨x,?_⟩
      rw [dial,h]; ring
  have same (v x y) (h : p x = p y) : dial p v x = dial p v y := by
    induction v with
    | nil => simp [dial,h]
    | cons i v ih => rw [dial,dial,ih]
  have parent (i : Bool) (v : W) (x) (h : s (i::v) x ≠ 0) : s v x = 1 := by
    have a := abs_lt.mp (inside _ _ h)
    apply clipone
    suffices |dial p v x| ≤ 1/2 by linarith
    rw [abs_le]
    cases i <;> norm_num [dial] at a <;> constructor <;> linarith
  have excl (i j : Bool) (v : W) (x) (ne : i ≠ j) (h : s (i::v) x ≠ 0) : s (j::v) x = 0 := by
    by_contra n
    have a := abs_lt.mp (inside _ _ h)
    have b := abs_lt.mp (inside _ _ n)
    cases i <;> cases j <;> try contradiction
    all_goals norm_num [dial] at a b; linarith
  have found v : ∃ x, s v x = 1 := by
    obtain ⟨x,hx⟩ := all v 0 (by norm_num)
    refine ⟨x,clipone ?_⟩
    rw [hx]; norm_num
  refine ⟨⟨s,fun w => clipcont.comp (continuous_const.sub
    (continuous_const.mul (ct w).abs)),fun _ _ => clipbd _,parent,excl,found⟩,?_⟩
  intro x y e j
  change |s j x - s j y| ≤ 0
  simp [s,same j x y e]

lemma tent [ConnectedSpace X] (b : Road X) {U : Set X} (uo : IsOpen U) (un : U.Nonempty) (us : U ⊆ range b.p) :
    ∃ (p : X → I) (C : ℝ) (A : Set X), Continuous p ∧ Function.Surjective p ∧
      0 < C ∧ IsClosed A ∧ A ⊆ U ∧ (∀ x, x ∉ A → p x = 0) ∧
      ∀ t z, |(p (b.p t):ℝ) - p (b.p z)| ≤ C * |(t:ℝ)-z| := by
  obtain ⟨x,xu⟩ := un
  obtain ⟨t,rfl⟩ := us xu
  obtain ⟨W,wo,wt,ws⟩ := normal_exists_closure_subset (isClosed_singleton (x:=b.p t))
    uo (singleton_subset_iff.mpr xu)
  obtain ⟨A,ao,at',asub⟩ := normal_exists_closure_subset (isClosed_singleton (x:=b.p t))
    wo wt
  obtain ⟨u,uz,uo',ub⟩ := exists_continuous_zero_one_of_isClosed wo.isClosed_compl
    isClosed_closure (disjoint_left.mpr (fun _ h e => h (asub e)))
  obtain ⟨r,rp,rb⟩ := Metric.isOpen_iff.mp (ao.preimage b.cp) t (at' rfl)
  obtain ⟨z,hz⟩ := exists_ne t
  have pos : 0 < |(z:ℝ)-t| := abs_pos.mpr (sub_ne_zero.mpr (fun e => hz (Subtype.ext e)))
  let ρ := min r |(z:ℝ)-t|
  have dp : 0 < ρ := lt_min rp pos
  let C := 1/ρ
  have cp : 0 < C := by unfold C; positivity
  have ce : C * ρ = 1 := one_div_mul_cancel dp.ne'
  let h (i : I) := 1-C*|(i:ℝ)-t|
  have ch : Continuous h := by unfold h; fun_prop
  obtain ⟨q,hq⟩ := (⟨h,ch⟩ : C(I,ℝ)).exists_extension' (b.cp.isClosedEmbedding b.ip)
  let p (x : X) := cut (min (q x) (u x))
  have pc : Continuous p := cutct.comp (q.continuous.min u.continuous)
  have low (i : I) (e : ρ ≤ |(i:ℝ)-t|) : h i ≤ 0 := by
    unfold h; linarith [mul_le_mul_of_nonneg_left e cp.le]
  have eq (i : I) : p (b.p i) = cut (h i) := by
    unfold p
    rw [show q (b.p i) = h i from congrFun hq i]
    congr 1
    apply min_eq_left
    by_cases a : b.p i ∈ A
    · rw [show u (b.p i) = 1 from uo' (subset_closure a)]
      exact sub_le_self _ (mul_nonneg cp.le (abs_nonneg _))
    apply le_trans _ (ub _).1
    apply low
    refine le_trans (min_le_left _ _) ?_
    by_contra! e
    exact a (rb (by rwa [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]))
  have pz : p (b.p z) = 0 := (eq z).trans (Subtype.ext (clipzero (low z (min_le_right _ _))))
  have pt : p (b.p t) = 1 := by rw [eq]; simp [h,cut1]
  refine ⟨p,C,closure W,pc,fun y => intermediate_value_univ (b.p z) (b.p t) pc
    (by rw [pz,pt]; exact ⟨y.property.1,y.property.2⟩),cp,isClosed_closure,ws,?_,?_⟩
  · intro y ny
    apply Subtype.ext
    change clip (min (q y) (u y)) = 0
    exact clipzero ((min_le_right _ _).trans (le_of_eq (uz (fun h => ny (subset_closure h)))))
  intro i j
  rw [eq,eq]
  refine (clipdiff (h i) (h j)).trans ?_
  unfold h
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos cp]
  apply mul_le_mul_of_nonneg_left _ cp.le
  simpa only [sub_sub_sub_cancel_right,abs_sub_comm (j:ℝ) i] using
    abs_abs_sub_abs_le_abs_sub ((j:ℝ)-t) ((i:ℝ)-t)

def Piece (p : X → I) (x : X) :=
  ∃ f : X → X, Continuous f ∧ (∀ y z, p y = p z → f y = f z) ∧
    (∀ y z, |(p (f y):ℝ) - p (f z)| ≤ 1/2 * |(p y:ℝ) - p z|) ∧ x ∈ interior (range f)

lemma onArc (b : Road X) {U : Set X} (uo : IsOpen U) (us : U ⊆ range b.p)
    {p : X → I} (cp : Continuous p) (sur : Function.Surjective p) {C : ℝ} (hc : 0 < C)
    (lip : ∀ t z, |(p (b.p t):ℝ) - p (b.p z)| ≤ C * |(t:ℝ)-z|)
    {x : X} (hx : x ∈ U) : Piece p x := by
  obtain ⟨q,hq⟩ := (⟨Subtype.val,continuous_subtype_val⟩ : C(I,ℝ)).exists_extension'
    (b.cp.isClosedEmbedding b.ip)
  have eq (t : I) : q (b.p t) = (t:ℝ) := congrFun hq t
  let k := (1/2)/C
  have kp : 0 < k := by unfold k; positivity
  have ck : C*k = 1/2 := mul_div_cancel₀ _ hc.ne'
  let r (y : X) := q x + k * ((p y:ℝ)-1/2)
  have cr : Continuous r := by unfold r; fun_prop
  let f (y : X) := b.p (cut (r y))
  refine ⟨f,b.cp.comp (cutct.comp cr),fun y z e => by simp [f,r,e],?_,?_⟩
  · intro y z
    refine (lip (cut (r y)) (cut (r z))).trans ?_
    refine (mul_le_mul_of_nonneg_left (clipdiff (r y) (r z)) hc.le).trans ?_
    unfold r
    rw [add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos kp,
      ← mul_assoc,ck]
  apply mem_interior_iff_mem_nhds.mpr
  have nh : {y | |q y - q x| < k/2} ∈ 𝓝 x :=
    (isOpen_lt (q.continuous.sub continuous_const).abs continuous_const).mem_nhds
      (by simp; exact kp)
  refine mem_of_superset (inter_mem (uo.mem_nhds hx) nh) ?_
  rintro y ⟨yu,hy⟩
  obtain ⟨t,rfl⟩ := us yu
  change |q (b.p t) - q x| < k/2 at hy
  let a := (q (b.p t) - q x)/k
  have ab : |a| < 1/2 := by
    unfold a; rw [abs_div,abs_of_pos kp,div_lt_iff₀ kp]
    linarith
  obtain ⟨y,py⟩ := sur ⟨a+1/2,by constructor <;> linarith [abs_lt.mp ab]⟩
  refine ⟨y,congrArg b.p (show cut (r y) = t from ?_)⟩
  have h : r y = t.val := by
    unfold r
    rw [py]
    change q x + k*(a+1/2-1/2) = _
    rw [add_sub_cancel_right,show k*a = q (b.p t) - q x from mul_div_cancel₀ _ kp.ne',eq]
    ring
  rw [h]
  exact Subtype.ext (cutval t.property)

lemma offArc (R : System X) {p : X → I} (cp : Continuous p) (sur : Function.Surjective p)
    {A : Set X} (ac : IsClosed A) (out : ∀ x, x ∉ A → p x = 0) {x : X} (hx : x ∉ A) :
    Piece p x := by
  obtain ⟨G,go,gc,xg,gs⟩ := connOpen (ac.isOpen_compl.mem_nhds hx)
  obtain ⟨K,kn,kc,ks⟩ := exists_mem_nhds_isClosed_subset (go.mem_nhds xg)
  obtain ⟨d,dd,dg⟩ := R.dense.exists_mem_open go ⟨x,xg⟩
  obtain ⟨T,te⟩ := dialTree cp sur
  let P (_ : W) (_ : X) := (0:ℝ)
  have rt : Routes P R.D G := by
    apply networkRoutes
    exact fun _ _ => ⟨0,le_rfl,fun _ _ _ _ _ => by simp [P]⟩
  obtain ⟨f,cf,same,_,m,cov,_⟩ := T.fill P G [] d R.dense rt kc.isCompact ks go gc
    dd dg (fun _ => continuous_const)
  refine ⟨f,cf,fun y z h => same y z (te y z h),?_,
    mem_interior_iff_mem_nhds.mpr (mem_of_superset kn cov)⟩
  intro y z
  rw [out _ (gs (m y)),out _ (gs (m z)),sub_self,abs_zero]
  positivity

lemma byPieces [Nonempty X] (p : X → I) (cp : Continuous p) (all : ∀ x, Piece p x) :
    IsTopologicalFractal X := by
  classical
  unfold Piece at all
  choose f cf same lip cov using all
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => interior (range (f x))) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,cov x⟩)
  let e := Fintype.equivFin (↥s)
  let d (x y : X) := |(p x:ℝ) - p y|
  refine conclude ⟨Fintype.card (↥s),fun i => f (e.symm i),fun _ => cf _,?_,
    d,?_,fun _ _ => abs_nonneg _,fun x => by simp [d],?_,?_⟩
  · intro x
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨m,hm⟩ := mem_iUnion.mp hz
    refine ⟨e ⟨z,m⟩,?_⟩
    rw [e.symm_apply_apply]
    exact (show x ∈ range (f z) from interior_subset hm)
  · change Continuous (fun z : X × X => |(p z.1:ℝ) - p z.2|)
    fun_prop
  · intro i x y pos
    unfold d at *
    linarith [lip (e.symm i) x y]
  intro i x y h
  exact same _ x y (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h)))

lemma freeCase [ConnectedSpace X] (R : System X) (nh : ¬Narrow X) :
    IsTopologicalFractal X := by
  obtain ⟨b,hb⟩ := not_forall.mp nh
  unfold Thin at hb
  rw [dense_iff_inter_open] at hb
  obtain ⟨U,hn⟩ := not_forall.mp hb
  obtain ⟨uo,hn'⟩ := _root_.not_imp.mp hn
  obtain ⟨un,h⟩ := _root_.not_imp.mp hn'
  have us : U ⊆ range b.p := by
    intro x hx
    by_contra n
    exact h ⟨x,hx,n⟩
  obtain ⟨p,C,A,cp,sur,hc,ac,asub,out,lip⟩ := tent b uo un us
  apply byPieces p cp
  intro x
  by_cases hx : x ∈ U
  · exact onArc b uo us cp sur hc lip hx
  exact offArc R cp sur ac out (fun a => hx (asub a))

end
end Branch

open Branch OMA.S_mo_313319 Set

theorem OMA.solution : type_of% @OMA.S_mo_313319.main := by
  intro X _ _ _ _
  cases subsingleton_or_nontrivial X with
  | inl h => exact singletonCase h
  | inr h =>
    have paths : ∀ {U : Set X}, IsOpen U → IsConnected U →
        ∀ {x y}, x ∈ U → y ∈ U → x ≠ y → ∃ a : Road X, a.p 0 = x ∧ a.p 1 = y ∧
          range a.p ⊆ U := by
      intro U vo vc x y hx hy ne
      obtain ⟨p,pm⟩ :=
        (LocallyConnectedSpace.isPathConnected_of_isOpen_isConnected vo vc).joinedIn x hx y hy
      obtain ⟨γ,inj,sub⟩ := p.exists_injective_of_ne ne
      exact ⟨⟨γ,γ.continuous,inj⟩,γ.source,γ.target,sub.trans (range_subset_iff.mpr pm)⟩
    obtain ⟨R⟩ := buildSystem paths
    by_cases hn : Narrow X
    · exact narrowCase R hn
    exact freeCase R hn
