import OMAReductions.R_mo_424953_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob

-- Credit: @bigdegenenergy

open Set Topology Filter

namespace OMA.P_mo_424953_R1_H3_R1_H1

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def e1ToReal : E1 ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

private structure GoodInterval (M : Type*) [TopologicalSpace M] where
  f : ℝ → M
  cont : ContinuousOn f (Icc 0 1)
  inj : InjOn f (Icc 0 1)
  open_img : IsOpen (f '' Ioo 0 1)

private lemma GoodInterval.isEmbedding {M : Type*} [TopologicalSpace M] [T2Space M]
    (I : GoodInterval M) : IsEmbedding (fun t : Icc (0 : ℝ) 1 => I.f t) := by
  have hcont : Continuous (fun t : Icc (0 : ℝ) 1 => I.f t) := I.cont.comp_continuous continuous_subtype_val (fun t => t.2)
  have hinj : Function.Injective (fun t : Icc (0 : ℝ) 1 => I.f t) := fun a b h =>
    Subtype.ext (I.inj a.2 b.2 h)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

private lemma GoodInterval.open_subimage {M : Type*} [TopologicalSpace M] [T2Space M]
    (I : GoodInterval M) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsOpen (I.f '' Ioo a b) := by
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  have hsub_icc : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self
  let g : Icc (0 : ℝ) 1 → M := fun t => I.f t
  have hg_emb : IsEmbedding g := I.isEmbedding
  have hU_open : IsOpen (g ⁻¹' (I.f '' Ioo 0 1)) := I.open_img.preimage hg_emb.continuous
  let V : Set (Icc (0 : ℝ) 1) := {t | t.1 ∈ Ioo a b}
  have hV_open : IsOpen V := isOpen_Ioo.preimage continuous_subtype_val
  have hopen_in_range : ∃ W : Set M, IsOpen W ∧ g ⁻¹' W = V :=
    hg_emb.isInducing.isOpen_iff.mp hV_open
  obtain ⟨W, hW_open, hW_eq⟩ := hopen_in_range
  have heq : I.f '' Ioo a b = W ∩ (I.f '' Ioo 0 1) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := hsub ht
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := hsub_icc ht01
      have hmem : (⟨t, ht_icc⟩ : Icc (0 : ℝ) 1) ∈ g ⁻¹' W := by
        rw [hW_eq]
        exact ht
      exact ⟨hmem, ⟨t, ht01, rfl⟩⟩
    · rintro ⟨hyW, ⟨t, ht01, rfl⟩⟩
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := hsub_icc ht01
      have hmem : (⟨t, ht_icc⟩ : Icc (0 : ℝ) 1) ∈ V := by
        rw [← hW_eq]
        exact hyW
      exact ⟨t, hmem, rfl⟩
  rw [heq]
  exact hW_open.inter I.open_img

private def GoodInterval.rev {M : Type*} [TopologicalSpace M]
    (I : GoodInterval M) : GoodInterval M where
  f := fun t => I.f (1 - t)
  cont := I.cont.comp (continuousOn_const.sub continuousOn_id) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  inj := fun a ha b hb h => by
    have h1 := I.inj ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩ h
    linarith
  open_img := by
    have heq : (fun t => I.f (1 - t)) '' Ioo (0 : ℝ) 1 = I.f '' Ioo (0 : ℝ) 1 := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring_nf⟩
    rw [heq]
    exact I.open_img

private lemma GoodInterval.rev_img {M : Type*} [TopologicalSpace M] (I : GoodInterval M) :
    I.rev.f '' Ioo 0 1 = I.f '' Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [GoodInterval.rev]⟩

private lemma exists_goodInterval_around {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E1 M] (x : M) :
    ∃ I : GoodInterval M, x ∈ I.f '' Ioo 0 1 := by
  let ψ : OpenPartialHomeomorph M ℝ := (chartAt E1 x).trans e1ToReal.toOpenPartialHomeomorph
  have hx : x ∈ ψ.source := by simp [ψ, mem_chart_source]
  have hψx : ψ x ∈ ψ.target := ψ.map_source hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ψ.open_target (ψ x) hψx
  let a : ℝ := ψ x - r / 2
  let b : ℝ := ψ x + r / 2
  have hsub : Icc a b ⊆ ψ.target := fun u hu => by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    simp only [a, b, mem_Icc] at hu
    constructor <;> linarith [hu.1, hu.2]
  let aff : ℝ → ℝ := fun t => a + t * (b - a)
  have haff_cont : Continuous aff := continuous_const.add (continuous_id.mul continuous_const)
  have haff_maps : MapsTo aff (Icc 0 1) (Icc a b) := fun t ht => by
    have hba : 0 ≤ b - a := by simp only [a, b]; linarith
    constructor <;> nlinarith [ht.1, ht.2]
  have haff_inj : InjOn aff (Icc 0 1) := fun s _ t _ h => by
    have hba : b - a ≠ 0 := by simp only [a, b]; linarith
    have : (s - t) * (b - a) = 0 := by simp only [aff] at h; linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact absurd h2 hba
  have haff_Ioo : aff '' Ioo (0 : ℝ) 1 = Ioo a b := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hba : 0 < b - a := by simp only [a, b]; linarith
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · intro hu
      have hba : 0 < b - a := by simp only [a, b]; linarith
      refine ⟨(u - a) / (b - a), ⟨by exact div_pos (by linarith [hu.1]) hba,
        (div_lt_one hba).mpr (by linarith [hu.2])⟩, ?_⟩
      simp only [aff]
      field_simp [hba.ne']
      ring
  refine ⟨{
    f := fun t => ψ.symm (aff t)
    cont := ψ.continuousOn_invFun.comp haff_cont.continuousOn (fun t ht => hsub (haff_maps ht))
    inj := fun s hs t ht h => haff_inj hs ht (ψ.symm.injOn (hsub (haff_maps hs)) (hsub (haff_maps ht)) h)
    open_img := by
      have heq : (fun t => ψ.symm (aff t)) '' Ioo (0 : ℝ) 1 = ψ.symm '' Ioo a b := by
        change (ψ.symm ∘ aff) '' Ioo (0 : ℝ) 1 = ψ.symm '' Ioo a b
        rw [image_comp, haff_Ioo]
      rw [heq]
      exact ψ.isOpen_image_symm_of_subset_target isOpen_Ioo (Ioo_subset_Icc_self.trans hsub)
  }, ?_⟩
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  change ψ.symm (aff (1 / 2)) = x
  have hhalf : aff (1 / 2) = ψ x := by simp only [aff, a, b]; ring
  rw [hhalf, ψ.left_inv hx]

private lemma open_image_strictMono_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioo a b)) (hmono : StrictMonoOn f (Ioo a b)) :
    IsOpen (f '' Ioo a b) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨t, ht, rfl⟩
  let t₁ := (a + t) / 2
  let t₂ := (t + b) / 2
  have ht₁ : t₁ ∈ Ioo a b := ⟨by simp only [t₁]; linarith [ht.1], by simp only [t₁]; linarith [ht.1, ht.2]⟩
  have ht₂ : t₂ ∈ Ioo a b := ⟨by simp only [t₂]; linarith [ht.1, ht.2], by simp only [t₂]; linarith [ht.2]⟩
  have hlt1 : t₁ < t := by simp only [t₁]; linarith [ht.1]
  have hlt2 : t < t₂ := by simp only [t₂]; linarith [ht.2]
  have hsub : Icc t₁ t₂ ⊆ Ioo a b := fun u hu =>
    ⟨lt_of_lt_of_le ht₁.1 hu.1, lt_of_le_of_lt hu.2 ht₂.2⟩
  have hmem : Ioo (f t₁) (f t₂) ∈ 𝓝 (f t) :=
    Ioo_mem_nhds (hmono ht₁ ht hlt1) (hmono ht ht₂ hlt2)
  refine Filter.mem_of_superset hmem fun z hz => ?_
  have hz' : z ∈ Icc (f t₁) (f t₂) := Ioo_subset_Icc_self hz
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (le_of_lt (hlt1.trans hlt2)) (hcont.mono hsub) hz'
  exact ⟨u, hsub hu, rfl⟩

private lemma open_image_injOn_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioo a b)) (hinj : InjOn f (Ioo a b)) :
    IsOpen (f '' Ioo a b) := by
  rcases hcont.strictMonoOn_of_injOn_Ioo hab hinj with hmono | hanti
  · exact open_image_strictMono_Ioo hab hcont hmono
  · have hmono : StrictMonoOn (fun t => -f t) (Ioo a b) :=
      fun x hx y hy hxy => neg_lt_neg (hanti hx hy hxy)
    have hopen : IsOpen ((fun t => -f t) '' Ioo a b) :=
      open_image_strictMono_Ioo hab hcont.neg hmono
    have heq : f '' Ioo a b = (fun y => -y) ⁻¹' ((fun t => -f t) '' Ioo a b) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, heq⟩
        exact ⟨t, ht, neg_inj.mp heq⟩
    rw [heq]
    exact hopen.preimage continuous_neg

private lemma homeomorph_of_continuous_injective_addCircle {M : Type*}
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [ChartedSpace E1 M]
    (γ : AddCircle (2 : ℝ) → M) (hcont : Continuous γ) (hinj : Function.Injective γ) :
    Nonempty (M ≃ₜ Circle) := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  have hopen : IsOpen (Set.range γ) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨z, rfl⟩
    obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective z
    let ψ : OpenPartialHomeomorph M ℝ :=
      (chartAt E1 (γ (t₀ : AddCircle (2 : ℝ)))).trans e1ToReal.toOpenPartialHomeomorph
    have hx : γ (t₀ : AddCircle (2 : ℝ)) ∈ ψ.source := by simp [ψ, mem_chart_source]
    let mapR : ℝ → M := fun u => γ ((t₀ + u : ℝ) : AddCircle (2 : ℝ))
    have hmapR_cont : Continuous mapR :=
      hcont.comp ((continuous_quot_mk).comp (continuous_const.add continuous_id))
    have hpre : mapR ⁻¹' ψ.source ∈ 𝓝 (0 : ℝ) := by
      have h0 : mapR 0 ∈ ψ.source := by simpa [mapR] using hx
      exact (ψ.open_source.preimage hmapR_cont).mem_nhds h0
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
    let δ : ℝ := min ε (1 / 2)
    have hδ_pos : 0 < δ := lt_min hε_pos (by norm_num)
    have hδ_sub : Ioo (-δ) δ ⊆ mapR ⁻¹' ψ.source := fun u hu => by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hu.1,
        lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
    have hmapR_inj : InjOn mapR (Ioo (-δ) δ) := fun u hu v hv heq => by
      have hq : ((t₀ + u : ℝ) : AddCircle (2 : ℝ)) = ((t₀ + v : ℝ) : AddCircle (2 : ℝ)) :=
        hinj heq
      rw [QuotientAddGroup.eq] at hq
      rcases hq with ⟨k, hk⟩
      have hdiff : (v - u : ℝ) = (k : ℝ) * 2 := by
        have hk' : (k : ℝ) * 2 = -(t₀ + u) + (t₀ + v) := by
          simpa [zsmul_eq_mul] using hk
        linarith
      have habs : |v - u| < 1 := by
        rw [abs_lt]
        have hδle : δ ≤ 1 / 2 := min_le_right _ _
        constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      have hk0 : k = 0 := by
        by_contra hne
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2 : (2 : ℝ) ≤ |(k : ℝ) * 2| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        rw [← hdiff] at h2
        linarith
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hdiff
      linarith
    let α : ℝ → ℝ := fun u => ψ (mapR u)
    have hα_cont : ContinuousOn α (Ioo (-δ) δ) :=
      ψ.continuousOn_toFun.comp hmapR_cont.continuousOn hδ_sub
    have hα_inj : InjOn α (Ioo (-δ) δ) := fun u hu v hv heq =>
      hmapR_inj hu hv (ψ.injOn (hδ_sub hu) (hδ_sub hv) heq)
    have hα_open : IsOpen (α '' Ioo (-δ) δ) :=
      open_image_injOn_Ioo (by linarith) hα_cont hα_inj
    have hα_sub : α '' Ioo (-δ) δ ⊆ ψ.target := by
      rintro _ ⟨u, hu, rfl⟩
      exact ψ.map_source (hδ_sub hu)
    have hW_open : IsOpen (ψ.symm '' (α '' Ioo (-δ) δ)) :=
      ψ.isOpen_image_symm_of_subset_target hα_open hα_sub
    have hW_mem : γ (t₀ : AddCircle (2 : ℝ)) ∈ ψ.symm '' (α '' Ioo (-δ) δ) := by
      refine ⟨α 0, ⟨0, ⟨by linarith, hδ_pos⟩, rfl⟩, ?_⟩
      change ψ.symm (ψ (mapR 0)) = γ (t₀ : AddCircle (2 : ℝ))
      rw [ψ.left_inv (by simpa [mapR] using hx)]
      simp [mapR]
    refine Filter.mem_of_superset (hW_open.mem_nhds hW_mem) ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    change ψ.symm (ψ (mapR u)) ∈ Set.range γ
    rw [ψ.left_inv (hδ_sub hu)]
    exact ⟨((t₀ + u : ℝ) : AddCircle (2 : ℝ)), rfl⟩
  have hclosed : IsClosed (Set.range γ) := (isCompact_range hcont).isClosed
  have hne : (Set.range γ).Nonempty := ⟨γ 0, ⟨0, rfl⟩⟩
  have hrange : Set.range γ = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  have hsurj : Function.Surjective γ := Set.range_eq_univ.mp hrange
  let eqv : AddCircle (2 : ℝ) ≃ M := Equiv.ofBijective γ ⟨hinj, hsurj⟩
  let e1 : AddCircle (2 : ℝ) ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := eqv) hcont
  exact ⟨e1.symm.trans (AddCircle.homeomorphCircle (by norm_num : (2 : ℝ) ≠ 0))⟩

private lemma exists_component_Ioo {W : Set ℝ} (hW_open : IsOpen W)
    (hW_sub : W ⊆ Ioo 0 1) {t₀ : ℝ} (ht₀ : t₀ ∈ W) :
    ∃ p q : ℝ, 0 ≤ p ∧ p < t₀ ∧ t₀ < q ∧ q ≤ 1 ∧
      p ∉ W ∧ q ∉ W ∧ Ioo p q ⊆ W := by
  let S_left : Set ℝ := Icc 0 t₀ ∩ Wᶜ
  have h0_le : 0 ≤ t₀ := le_of_lt (hW_sub ht₀).1
  have ht₀_le : t₀ ≤ 1 := le_of_lt (hW_sub ht₀).2
  have hSL_ne : S_left.Nonempty := ⟨0, ⟨⟨le_rfl, h0_le⟩, fun h => lt_irrefl 0 (hW_sub h).1⟩⟩
  have hSL_bdd : BddAbove S_left := ⟨t₀, fun x hx => hx.1.2⟩
  have hSL_closed : IsClosed S_left := isClosed_Icc.inter hW_open.isClosed_compl
  let p := sSup S_left
  have hp_mem : p ∈ S_left := hSL_closed.csSup_mem hSL_ne hSL_bdd
  have hp_lt : p < t₀ := lt_of_le_of_ne hp_mem.1.2 fun heq => hp_mem.2 (heq ▸ ht₀)
  let S_right : Set ℝ := Icc t₀ 1 ∩ Wᶜ
  have hSR_ne : S_right.Nonempty := ⟨1, ⟨⟨ht₀_le, le_rfl⟩, fun h => lt_irrefl 1 (hW_sub h).2⟩⟩
  have hSR_bdd : BddBelow S_right := ⟨t₀, fun x hx => hx.1.1⟩
  have hSR_closed : IsClosed S_right := isClosed_Icc.inter hW_open.isClosed_compl
  let q := sInf S_right
  have hq_mem : q ∈ S_right := hSR_closed.csInf_mem hSR_ne hSR_bdd
  have hq_gt : t₀ < q := lt_of_le_of_ne hq_mem.1.1 fun heq => hq_mem.2 (heq.symm ▸ ht₀)
  refine ⟨p, q, hp_mem.1.1, hp_lt, hq_gt, hq_mem.1.2, hp_mem.2, hq_mem.2, ?_⟩
  intro t ht
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · by_contra hnt
    have hmem : t ∈ S_left := ⟨⟨le_trans hp_mem.1.1 (le_of_lt ht.1), le_of_lt hlt⟩, hnt⟩
    exact not_le_of_gt ht.1 (le_csSup hSL_bdd hmem)
  · exact ht₀
  · by_contra hnt
    have hmem : t ∈ S_right := ⟨⟨le_of_lt hgt, le_trans (le_of_lt ht.2) hq_mem.1.2⟩, hnt⟩
    exact not_le_of_gt ht.2 (csInf_le hSR_bdd hmem)

private lemma strictMono_Ioo_image_and_limits {M : Type*} [TopologicalSpace M] [T2Space M]
    (I J : GoodInterval M) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    {h : ℝ → ℝ} (hh_maps : ∀ t ∈ Ioo p q, h t ∈ Ioo (0 : ℝ) 1)
    (hh_eq : ∀ t ∈ Ioo p q, J.f (h t) = I.f t)
    (hh_cont : ContinuousOn h (Ioo p q))
    (hh_mono : StrictMonoOn h (Ioo p q)) :
    let L := sInf (h '' Ioo p q)
    let R := sSup (h '' Ioo p q)
    0 ≤ L ∧ L < R ∧ R ≤ 1 ∧ h '' Ioo p q = Ioo L R ∧ I.f p = J.f L ∧ I.f q = J.f R := by
  intro L R
  have hne : (h '' Ioo p q).Nonempty := ⟨h ((p + q) / 2), ⟨(p + q) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  have hbddL : BddBelow (h '' Ioo p q) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact le_of_lt (hh_maps t ht).1⟩
  have hbddR : BddAbove (h '' Ioo p q) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact le_of_lt (hh_maps t ht).2⟩
  have hL0 : 0 ≤ L := le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact le_of_lt (hh_maps t ht).1)
  have hR1 : R ≤ 1 := csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact le_of_lt (hh_maps t ht).2)
  have hLR : L < R := by
    let t₁ := p + (q - p) / 3
    let t₂ := p + 2 * (q - p) / 3
    have ht₁ : t₁ ∈ Ioo p q := ⟨by simp only [t₁]; linarith, by simp only [t₁]; linarith⟩
    have ht₂ : t₂ ∈ Ioo p q := ⟨by simp only [t₂]; linarith, by simp only [t₂]; linarith⟩
    have h1 : L ≤ h t₁ := csInf_le hbddL ⟨t₁, ht₁, rfl⟩
    have h2 : h t₁ < h t₂ := hh_mono ht₁ ht₂ (by simp only [t₁, t₂]; linarith)
    have h3 : h t₂ ≤ R := le_csSup hbddR ⟨t₂, ht₂, rfl⟩
    linarith
  have himg : h '' Ioo p q = Ioo L R := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      let t₁ := (p + t) / 2
      let t₂ := (t + q) / 2
      have ht₁ : t₁ ∈ Ioo p q := ⟨by simp only [t₁]; linarith [ht.1], by simp only [t₁]; linarith [ht.1, ht.2]⟩
      have ht₂ : t₂ ∈ Ioo p q := ⟨by simp only [t₂]; linarith [ht.1, ht.2], by simp only [t₂]; linarith [ht.2]⟩
      have h1 : L ≤ h t₁ := csInf_le hbddL ⟨t₁, ht₁, rfl⟩
      have h2 : h t₁ < h t := hh_mono ht₁ ht (by simp only [t₁]; linarith [ht.1])
      have h3 : h t < h t₂ := hh_mono ht ht₂ (by simp only [t₂]; linarith [ht.2])
      have h4 : h t₂ ≤ R := le_csSup hbddR ⟨t₂, ht₂, rfl⟩
      exact ⟨lt_of_le_of_lt h1 h2, lt_of_lt_of_le h3 h4⟩
    · intro hy
      obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt1⟩ := exists_lt_of_csInf_lt hne hy.1
      obtain ⟨_, ⟨t₂, ht₂, rfl⟩, hlt2⟩ := exists_lt_of_lt_csSup hne hy.2
      have ht12 : t₁ < t₂ := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith
        · linarith [hh_mono ht₂ ht₁ hgt]
      have hsub : Icc t₁ t₂ ⊆ Ioo p q := fun u hu =>
        ⟨lt_of_lt_of_le ht₁.1 hu.1, lt_of_le_of_lt hu.2 ht₂.2⟩
      obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (le_of_lt ht12) (hh_cont.mono hsub)
        ⟨le_of_lt hlt1, le_of_lt hlt2⟩
      exact ⟨t, hsub ht, hty⟩
  have hfp : I.f p = J.f L := by
    let u : ℕ → ℝ := fun n => p + (q - p) / ((n : ℝ) + 2)
    have hu_mem (n : ℕ) : u n ∈ Ioo p q := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      constructor
      · simp only [u]; linarith [div_pos (sub_pos.mpr hpq) hpos]
      · simp only [u]
        have : (q - p) / ((n : ℝ) + 2) < q - p := by
          rw [div_lt_iff₀ hpos]; nlinarith
        linarith
    have hu_tendsto : Tendsto u atTop (𝓝 p) := by
      have h1 : Tendsto (fun n : ℕ => (q - p) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add h1
    have hhu_tendsto : Tendsto (fun n => h (u n)) atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
      have htp : 0 < t - p := sub_pos.mpr ht.1
      obtain ⟨N, hN⟩ := exists_nat_gt ((q - p) / (t - p))
      refine ⟨N, fun n hn => ?_⟩
      have hun_lt : u n < t := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hN_le : (q - p) / (t - p) < (n : ℝ) + 2 := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hdiv : (q - p) / ((n : ℝ) + 2) < t - p := by
          rw [div_lt_iff₀ hpos]
          rw [div_lt_iff₀ htp] at hN_le
          linarith
        simp only [u]; linarith
      have hleL : L ≤ h (u n) := csInf_le hbddL ⟨u n, hu_mem n, rfl⟩
      have hlt_t : h (u n) < h t := hh_mono (hu_mem n) ht hun_lt
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hleL)]
      linarith
    have hI_tendsto : Tendsto (fun n => I.f (u n)) atTop (𝓝 (I.f p)) := by
      have hp_icc : p ∈ Icc (0 : ℝ) 1 := ⟨hp, le_of_lt (lt_of_lt_of_le hpq hq)⟩
      have hmem_nhds : Tendsto u atTop (𝓝[Icc 0 1] p) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
          (Eventually.of_forall fun n => ⟨le_trans hp (le_of_lt (hu_mem n).1),
            le_trans (le_of_lt (hu_mem n).2) hq⟩)
      exact (I.cont p hp_icc).tendsto.comp hmem_nhds
    have hJ_tendsto : Tendsto (fun n => J.f (h (u n))) atTop (𝓝 (J.f L)) := by
      have hL_icc : L ∈ Icc (0 : ℝ) 1 := ⟨hL0, le_trans (le_of_lt hLR) hR1⟩
      have hmem_nhds : Tendsto (fun n => h (u n)) atTop (𝓝[Icc 0 1] L) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhu_tendsto
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (hh_maps (u n) (hu_mem n)))
      exact (J.cont L hL_icc).tendsto.comp hmem_nhds
    have hJ_eq : (fun n => J.f (h (u n))) = (fun n => I.f (u n)) :=
      funext fun n => hh_eq (u n) (hu_mem n)
    rw [hJ_eq] at hJ_tendsto
    exact tendsto_nhds_unique hI_tendsto hJ_tendsto
  have hfq : I.f q = J.f R := by
    let v : ℕ → ℝ := fun n => q - (q - p) / ((n : ℝ) + 2)
    have hv_mem (n : ℕ) : v n ∈ Ioo p q := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      constructor
      · simp only [v]
        have : (q - p) / ((n : ℝ) + 2) < q - p := by
          rw [div_lt_iff₀ hpos]; nlinarith
        linarith
      · simp only [v]; linarith [div_pos (sub_pos.mpr hpq) hpos]
    have hv_tendsto : Tendsto v atTop (𝓝 q) := by
      have h1 : Tendsto (fun n : ℕ => (q - p) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [v] using tendsto_const_nhds.sub h1
    have hhv_tendsto : Tendsto (fun n => h (v n)) atTop (𝓝 R) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨_, ⟨t, ht, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self R hε)
      have hqt : 0 < q - t := sub_pos.mpr ht.2
      obtain ⟨N, hN⟩ := exists_nat_gt ((q - p) / (q - t))
      refine ⟨N, fun n hn => ?_⟩
      have hvn_gt : t < v n := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hN_le : (q - p) / (q - t) < (n : ℝ) + 2 := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hdiv : (q - p) / ((n : ℝ) + 2) < q - t := by
          rw [div_lt_iff₀ hpos]
          rw [div_lt_iff₀ hqt] at hN_le
          linarith
        simp only [v]; linarith
      have hleR : h (v n) ≤ R := le_csSup hbddR ⟨v n, hv_mem n, rfl⟩
      have hgt_t : h t < h (v n) := hh_mono ht (hv_mem n) hvn_gt
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleR)]
      linarith
    have hI_tendsto : Tendsto (fun n => I.f (v n)) atTop (𝓝 (I.f q)) := by
      have hq_icc : q ∈ Icc (0 : ℝ) 1 := ⟨le_trans hp (le_of_lt hpq), hq⟩
      have hmem_nhds : Tendsto v atTop (𝓝[Icc 0 1] q) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tendsto
          (Eventually.of_forall fun n => ⟨le_trans hp (le_of_lt (hv_mem n).1),
            le_trans (le_of_lt (hv_mem n).2) hq⟩)
      exact (I.cont q hq_icc).tendsto.comp hmem_nhds
    have hJ_tendsto : Tendsto (fun n => J.f (h (v n))) atTop (𝓝 (J.f R)) := by
      have hR_icc : R ∈ Icc (0 : ℝ) 1 := ⟨le_trans hL0 (le_of_lt hLR), hR1⟩
      have hmem_nhds : Tendsto (fun n => h (v n)) atTop (𝓝[Icc 0 1] R) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhv_tendsto
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (hh_maps (v n) (hv_mem n)))
      exact (J.cont R hR_icc).tendsto.comp hmem_nhds
    have hJ_eq : (fun n => J.f (h (v n))) = (fun n => I.f (v n)) :=
      funext fun n => hh_eq (v n) (hv_mem n)
    rw [hJ_eq] at hJ_tendsto
    exact tendsto_nhds_unique hI_tendsto hJ_tendsto
  exact ⟨hL0, hLR, hR1, himg, hfp, hfq⟩

private lemma merge_case3 {M : Type*} [TopologicalSpace M] [T2Space M]
    (I J : GoodInterval M) {p R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hR0 : 0 < R) (hR1 : R < 1)
    (hfp : I.f p = J.f 0) (hf1 : I.f 1 = J.f R)
    (hoverlap : I.f '' Ioo p 1 = J.f '' Ioo 0 R) :
    (∃ γ : AddCircle (2 : ℝ) → M, Continuous γ ∧ Function.Injective γ) ∨
      (∃ K : GoodInterval M, K.f '' Ioo 0 1 = I.f '' Ioo 0 1 ∪ J.f '' Ioo 0 1) := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  have hno_le_R : ∀ t ∈ Ico (0 : ℝ) p, ∀ s ∈ Icc (0 : ℝ) R, I.f t ≠ J.f s := by
    intro t ht s hs heq
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [← hfp] at heq
      have := I.inj ⟨ht.1, le_of_lt (ht.2.trans hp1)⟩ ⟨le_of_lt hp0, le_of_lt hp1⟩ heq
      linarith [ht.2]
    · rcases eq_or_lt_of_le hs.2 with rfl | hsR
      · rw [← hf1] at heq
        have := I.inj ⟨ht.1, le_of_lt (ht.2.trans hp1)⟩ ⟨by norm_num, le_rfl⟩ heq
        linarith [ht.2]
      · have hmem : J.f s ∈ I.f '' Ioo p 1 := by
          rw [hoverlap]
          exact ⟨s, ⟨hs0, hsR⟩, rfl⟩
        rcases hmem with ⟨t', ht', ht'eq⟩
        have := I.inj ⟨ht.1, le_of_lt (ht.2.trans hp1)⟩
          ⟨le_trans (le_of_lt hp0) (le_of_lt ht'.1), le_of_lt ht'.2⟩ (heq.trans ht'eq.symm)
        linarith [ht.2, ht'.1]
  by_cases hmeet : ∃ t ∈ Ico (0 : ℝ) p, ∃ s ∈ Ioc R 1, I.f t = J.f s
  · left
    let A : Set ℝ := Icc 0 p ∩ I.f ⁻¹' (J.f '' Icc R 1)
    have hA_ne : A.Nonempty := by
      rcases hmeet with ⟨t, ht, s, hs, heq⟩
      exact ⟨t, ⟨⟨ht.1, le_of_lt ht.2⟩, ⟨s, ⟨le_of_lt hs.1, hs.2⟩, heq.symm⟩⟩⟩
    have hA_bdd : BddAbove A := ⟨p, fun t ht => ht.1.2⟩
    have hA_closed : IsClosed A := by
      have hK_compact : IsCompact (J.f '' Icc R 1) :=
        isCompact_Icc.image_of_continuousOn (J.cont.mono fun s hs => ⟨le_trans (le_of_lt hR0) hs.1, hs.2⟩)
      have hA_eq : A = (fun t : Icc (0 : ℝ) p => (t : ℝ)) ''
          ((fun t : Icc (0 : ℝ) p => I.f t) ⁻¹' (J.f '' Icc R 1)) := by
        ext t
        constructor
        · intro ht
          exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
        · rintro ⟨⟨t, ht1⟩, ht2, rfl⟩
          exact ⟨ht1, ht2⟩
      have hcomp_pre : IsCompact ((fun t : Icc (0 : ℝ) p => I.f t) ⁻¹' (J.f '' Icc R 1)) := by
        have hcont_sub : Continuous (fun t : Icc (0 : ℝ) p => I.f t) :=
          I.cont.comp_continuous continuous_subtype_val (fun t => ⟨t.2.1, le_trans t.2.2 (le_of_lt hp1)⟩)
        exact IsClosed.isCompact (hK_compact.isClosed.preimage hcont_sub)
      rw [hA_eq]
      exact (hcomp_pre.image continuous_subtype_val).isClosed
    let q' := sSup A
    have hq'_mem : q' ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
    have hq'_lt_p : q' < p := by
      refine lt_of_le_of_ne hq'_mem.1.2 ?_
      intro heq
      rcases hq'_mem.2 with ⟨s, hs, hseq⟩
      rw [heq, hfp] at hseq
      have hs0 : s = 0 := J.inj ⟨le_trans (le_of_lt hR0) hs.1, hs.2⟩ ⟨le_rfl, by norm_num⟩ hseq
      linarith [hs.1]
    rcases hq'_mem.2 with ⟨s', hs', hs'eq⟩
    have hs'_eq_1 : s' = 1 := by
      by_contra hne1
      have hs'_lt_1 : s' < 1 := lt_of_le_of_ne hs'.2 hne1
      have hs'_gt_R : R < s' := by
        refine lt_of_le_of_ne hs'.1 ?_
        intro heqR
        rw [← heqR, ← hf1] at hs'eq
        have hq'1 := I.inj ⟨hq'_mem.1.1, le_trans hq'_mem.1.2 (le_of_lt hp1)⟩ ⟨by norm_num, le_rfl⟩ hs'eq.symm
        linarith
      have hmemV : I.f q' ∈ J.f '' Ioo 0 1 := ⟨s', ⟨hR0.trans hs'_gt_R, hs'_lt_1⟩, hs'eq⟩
      have hcont_at : ContinuousWithinAt I.f (Icc 0 1) q' :=
        I.cont q' ⟨hq'_mem.1.1, le_trans hq'_mem.1.2 (le_of_lt hp1)⟩
      have hpre : I.f ⁻¹' (J.f '' Ioo 0 1) ∈ 𝓝[Icc 0 1] q' :=
        hcont_at (J.open_img.mem_nhds hmemV)
      rw [Metric.mem_nhdsWithin_iff] at hpre
      obtain ⟨ε, hε, hball⟩ := hpre
      let t := q' + min (ε / 2) ((p - q') / 2)
      have ht_gt : q' < t := by
        have : 0 < min (ε / 2) ((p - q') / 2) := lt_min (by linarith) (by linarith)
        linarith
      have ht_lt : t < p := by
        have : min (ε / 2) ((p - q') / 2) ≤ (p - q') / 2 := min_le_right _ _
        linarith
      have ht_in : t ∈ Metric.ball q' ε ∩ Icc 0 1 := by
        refine ⟨?_, ⟨le_trans hq'_mem.1.1 (le_of_lt ht_gt), le_of_lt (ht_lt.trans hp1)⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
        have : min (ε / 2) ((p - q') / 2) ≤ ε / 2 := min_le_left _ _
        linarith
      obtain ⟨s_t, hs_t, hst_eq⟩ := hball ht_in
      have hs_t_gt_R : R < s_t := by
        by_contra hle
        push Not at hle
        exact hno_le_R t ⟨le_trans hq'_mem.1.1 (le_of_lt ht_gt), ht_lt⟩ s_t ⟨le_of_lt hs_t.1, hle⟩ hst_eq.symm
      have htA : t ∈ A :=
        ⟨⟨le_trans hq'_mem.1.1 (le_of_lt ht_gt), le_of_lt ht_lt⟩,
          ⟨s_t, ⟨le_of_lt hs_t_gt_R, le_of_lt hs_t.2⟩, hst_eq⟩⟩
      exact not_le_of_gt ht_gt (le_csSup hA_bdd htA)
    subst hs'_eq_1
    have hdisj : ∀ t ∈ Ioo q' p, ∀ s ∈ Icc (0 : ℝ) 1, I.f t ≠ J.f s := by
      intro t ht s hs heq
      by_cases hsR : s ≤ R
      · exact hno_le_R t ⟨le_trans hq'_mem.1.1 (le_of_lt ht.1), ht.2⟩ s ⟨hs.1, hsR⟩ heq
      · push Not at hsR
        have htA : t ∈ A :=
          ⟨⟨le_trans hq'_mem.1.1 (le_of_lt ht.1), le_of_lt ht.2⟩,
            ⟨s, ⟨le_of_lt hsR, hs.2⟩, heq.symm⟩⟩
        exact not_le_of_gt ht.1 (le_csSup hA_bdd htA)
    let F : ℝ → M := fun u => if u ≤ 1 then I.f (q' + (p - q') * u) else J.f (u - 1)
    have hF0 : F 0 = I.f q' := by simp [F]
    have hF2 : F 2 = J.f 1 := by
      simp only [F, show ¬(2 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
      norm_num
    have hF02 : F 0 = F 2 := by rw [hF0, hF2, ← hs'eq]
    have hF_cont : ContinuousOn F (Icc 0 2) := by
      have h1 : ContinuousOn (fun u : ℝ => I.f (q' + (p - q') * u)) (Icc 0 1) :=
        I.cont.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          (fun u hu => ⟨by nlinarith [hq'_mem.1.1, hu.1, hu.2], by nlinarith [hp1, hu.1, hu.2]⟩)
      have h2 : ContinuousOn (fun u : ℝ => J.f (u - 1)) (Icc 1 2) :=
        J.cont.comp (continuousOn_id.sub continuousOn_const)
          (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hF1 : ContinuousOn F (Icc 0 1) := h1.congr fun u hu => by simp only [F, if_pos hu.2]
      have hF2' : ContinuousOn F (Icc 1 2) := h2.congr fun u hu => by
        by_cases hu1 : u ≤ 1
        · have heq1 : u = 1 := le_antisymm hu1 hu.1
          subst heq1
          simp only [F, if_pos le_rfl, mul_one, add_sub_cancel, sub_self, hfp]
        · simp only [F, if_neg hu1]
      have hunion : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 := by
        ext u
        simp only [mem_Icc, mem_union]
        constructor
        · intro hu
          rcases le_total u 1 with h | h
          · exact Or.inl ⟨hu.1, h⟩
          · exact Or.inr ⟨h, hu.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      rw [hunion]
      exact hF1.union_of_isClosed hF2' isClosed_Icc isClosed_Icc
    have hF_inj : InjOn F (Ico 0 2) := by
      intro u hu v hv heq
      have hcase : ∀ a ∈ Ico (0 : ℝ) 2, ∀ b ∈ Ico (0 : ℝ) 2, a ≤ 1 → ¬b ≤ 1 → F a = F b → False := by
        intro a ha b hb ha1 hb1 hfab
        simp only [F, if_pos ha1, if_neg hb1] at hfab
        rcases eq_or_lt_of_le ha.1 with rfl | ha0
        · simp only [mul_zero, add_zero] at hfab
          rw [← hs'eq] at hfab
          have := J.inj ⟨by norm_num, le_rfl⟩ ⟨by linarith, by linarith [hb.2]⟩ hfab
          linarith [hb.2]
        · rcases eq_or_lt_of_le ha1 with rfl | ha1'
          · simp only [mul_one, add_sub_cancel, hfp] at hfab
            have := J.inj ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith [hb.2]⟩ hfab
            linarith
          · exact hdisj (q' + (p - q') * a) ⟨by nlinarith, by nlinarith⟩ (b - 1)
              ⟨by linarith, by linarith [hb.2]⟩ hfab
      by_cases hu1 : u ≤ 1 <;> by_cases hv1 : v ≤ 1
      · simp only [F, if_pos hu1, if_pos hv1] at heq
        have h := I.inj ⟨by nlinarith [hq'_mem.1.1, hu.1, hu1], by nlinarith [hp1, hu.1, hu1]⟩
          ⟨by nlinarith [hq'_mem.1.1, hv.1, hv1], by nlinarith [hp1, hv.1, hv1]⟩ heq
        have hpq' : p - q' ≠ 0 := by linarith
        nlinarith
      · exact (hcase u hu v hv hu1 hv1 heq).elim
      · exact (hcase v hv u hu hv1 hu1 heq.symm).elim
      · simp only [F, if_neg hu1, if_neg hv1] at heq
        have h := J.inj ⟨by linarith, by linarith [hu.2]⟩ ⟨by linarith, by linarith [hv.2]⟩ heq
        linarith
    refine ⟨AddCircle.liftIco (2 : ℝ) 0 F, AddCircle.liftIco_zero_continuous hF02 hF_cont, ?_⟩
    intro x y hxy
    have hx := (AddCircle.equivIco (2 : ℝ) 0 x).2
    have hy := (AddCircle.equivIco (2 : ℝ) 0 y).2
    simp only [zero_add] at hx hy
    have hval : F (AddCircle.equivIco (2 : ℝ) 0 x) = F (AddCircle.equivIco (2 : ℝ) 0 y) := hxy
    have heq_sub : AddCircle.equivIco (2 : ℝ) 0 x = AddCircle.equivIco (2 : ℝ) 0 y :=
      Subtype.ext (hF_inj hx hy hval)
    exact (AddCircle.equivIco (2 : ℝ) 0).injective heq_sub
  · right
    push Not at hmeet
    have hdisj_all : ∀ t ∈ Ico (0 : ℝ) p, ∀ s ∈ Icc (0 : ℝ) 1, I.f t ≠ J.f s := by
      intro t ht s hs
      by_cases hsR : s ≤ R
      · exact hno_le_R t ht s ⟨hs.1, hsR⟩
      · push Not at hsR
        exact hmeet t ht s ⟨hsR, hs.2⟩
    let F : ℝ → M := fun u => if u ≤ 1 / 2 then I.f (2 * p * u) else J.f (2 * u - 1)
    have hF_cont : ContinuousOn F (Icc 0 1) := by
      have h1 : ContinuousOn (fun u : ℝ => I.f (2 * p * u)) (Icc 0 (1 / 2)) :=
        I.cont.comp (continuousOn_const.mul continuousOn_id)
          (fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hp1, hu.2]⟩)
      have h2 : ContinuousOn (fun u : ℝ => J.f (2 * u - 1)) (Icc (1 / 2) 1) :=
        J.cont.comp ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
          (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hF1 : ContinuousOn F (Icc 0 (1 / 2)) := h1.congr fun u hu => by simp only [F, if_pos hu.2]
      have hF2' : ContinuousOn F (Icc (1 / 2) 1) := h2.congr fun u hu => by
        by_cases hu1 : u ≤ 1 / 2
        · have heq : u = 1 / 2 := le_antisymm hu1 hu.1
          subst heq
          have hmul : 2 * p * (1 / 2) = p := by ring
          have hsub0 : 2 * (1 / 2 : ℝ) - 1 = 0 := by ring
          simp only [F, if_pos le_rfl, hmul, hsub0, hfp]
        · simp only [F, if_neg hu1]
      have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
        ext u
        simp only [mem_Icc, mem_union]
        constructor
        · intro hu
          rcases le_total u (1 / 2) with h | h
          · exact Or.inl ⟨hu.1, h⟩
          · exact Or.inr ⟨h, hu.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      rw [hunion]
      exact hF1.union_of_isClosed hF2' isClosed_Icc isClosed_Icc
    have hF_inj : InjOn F (Icc 0 1) := by
      intro u hu v hv heq
      have hcase : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ 1 / 2 → ¬b ≤ 1 / 2 → F a = F b → False := by
        intro a ha b hb ha1 hb1 hfab
        simp only [F, if_pos ha1, if_neg hb1] at hfab
        rcases eq_or_lt_of_le ha1 with rfl | ha1'
        · have : 2 * p * (1 / 2) = p := by ring
          rw [this, hfp] at hfab
          have := J.inj ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith [hb.2]⟩ hfab
          linarith
        · exact hdisj_all (2 * p * a) ⟨by nlinarith [ha.1], by nlinarith⟩ (2 * b - 1)
            ⟨by linarith, by linarith [hb.2]⟩ hfab
      by_cases hu1 : u ≤ 1 / 2 <;> by_cases hv1 : v ≤ 1 / 2
      · simp only [F, if_pos hu1, if_pos hv1] at heq
        have h := I.inj ⟨by nlinarith [hu.1], by nlinarith [hp1, hu1]⟩
          ⟨by nlinarith [hv.1], by nlinarith [hp1, hv1]⟩ heq
        nlinarith
      · exact (hcase u hu v hv hu1 hv1 heq).elim
      · exact (hcase v hv u hu hv1 hu1 heq.symm).elim
      · simp only [F, if_neg hu1, if_neg hv1] at heq
        have h := J.inj ⟨by linarith, by linarith [hu.2]⟩ ⟨by linarith, by linarith [hv.2]⟩ heq
        linarith
    have hF_img : F '' Ioo 0 1 = I.f '' Ioo 0 1 ∪ J.f '' Ioo 0 1 := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases hu1 : u ≤ 1 / 2
        · simp only [F, if_pos hu1]
          exact Or.inl ⟨2 * p * u, ⟨by nlinarith [hu.1], by nlinarith [hp1]⟩, rfl⟩
        · simp only [F, if_neg hu1]
          exact Or.inr ⟨2 * u - 1, ⟨by linarith, by linarith [hu.2]⟩, rfl⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩)
        · rcases lt_trichotomy t p with hlt | rfl | hgt
          · refine ⟨t / (2 * p), ⟨div_pos ht.1 (by linarith), ?_⟩, ?_⟩
            · rw [div_lt_one (by linarith)]; linarith
            · have hle : t / (2 * p) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              simp only [F, if_pos hle]
              congr 1; field_simp [hp0.ne']
          · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
            simp only [F, if_pos le_rfl]
            congr 1; ring
          · have hmem : I.f t ∈ J.f '' Ioo 0 R := by
              rw [← hoverlap]
              exact ⟨t, ⟨hgt, ht.2⟩, rfl⟩
            rcases hmem with ⟨s, hs, hseq⟩
            refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
            have hgt12 : ¬(s + 1) / 2 ≤ 1 / 2 := by linarith [hs.1]
            simp only [F, if_neg hgt12]
            have : 2 * ((s + 1) / 2) - 1 = s := by ring
            rw [this, hseq]
        · refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          have hgt12 : ¬(s + 1) / 2 ≤ 1 / 2 := by linarith [hs.1]
          simp only [F, if_neg hgt12]
          have : 2 * ((s + 1) / 2) - 1 = s := by ring
          rw [this]
    exact ⟨⟨F, hF_cont, hF_inj, hF_img.symm ▸ I.open_img.union J.open_img⟩, hF_img⟩

private lemma merge_or_circle {M : Type*} [TopologicalSpace M] [T2Space M]
    (I J : GoodInterval M)
    (hover : (I.f '' Ioo 0 1 ∩ J.f '' Ioo 0 1).Nonempty) :
    (∃ γ : AddCircle (2 : ℝ) → M, Continuous γ ∧ Function.Injective γ) ∨
      (∃ K : GoodInterval M, K.f '' Ioo 0 1 = I.f '' Ioo 0 1 ∪ J.f '' Ioo 0 1) := by
  classical
  let W : Set ℝ := Ioo 0 1 ∩ I.f ⁻¹' (J.f '' Ioo 0 1)
  have hW_sub : W ⊆ Ioo 0 1 := inter_subset_left
  have hW_open : IsOpen W := by
    have hcont_Ioo : ContinuousOn I.f (Ioo 0 1) := I.cont.mono Ioo_subset_Icc_self
    exact hcont_Ioo.isOpen_inter_preimage isOpen_Ioo J.open_img
  rcases hover with ⟨x₀, ⟨t₀, ht₀, rfl⟩, hx₀V⟩
  have ht₀W : t₀ ∈ W := ⟨ht₀, hx₀V⟩
  obtain ⟨p, q, hp0, hpt₀, ht₀q, hq1, hpW, hqW, hpqW⟩ := exists_component_Ioo hW_open hW_sub ht₀W
  have hpq : p < q := hpt₀.trans ht₀q
  have hex : ∀ t : Ioo p q, ∃ s : ℝ, s ∈ Ioo (0 : ℝ) 1 ∧ J.f s = I.f t.1 := fun t => (hpqW t.2).2
  let h : ℝ → ℝ := fun t => if ht : t ∈ Ioo p q then Classical.choose (hex ⟨t, ht⟩) else 0
  have hh_maps : ∀ t ∈ Ioo p q, h t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    simp only [h, dif_pos ht]
    exact (Classical.choose_spec (hex ⟨t, ht⟩)).1
  have hh_eq : ∀ t ∈ Ioo p q, J.f (h t) = I.f t := fun t ht => by
    simp only [h, dif_pos ht]
    exact (Classical.choose_spec (hex ⟨t, ht⟩)).2
  have hh_inj : InjOn h (Ioo p q) := fun a ha b hb heq => by
    have h1 : I.f a = I.f b := by rw [← hh_eq a ha, ← hh_eq b hb, heq]
    exact I.inj ⟨le_trans hp0 (le_of_lt ha.1), le_trans (le_of_lt ha.2) hq1⟩
      ⟨le_trans hp0 (le_of_lt hb.1), le_trans (le_of_lt hb.2) hq1⟩ h1
  have hh_cont : ContinuousOn h (Ioo p q) := by
    let gJ : Icc (0 : ℝ) 1 → M := fun s => J.f s
    have hgJ_emb : IsEmbedding gJ := J.isEmbedding
    let hSub : Ioo p q → Icc (0 : ℝ) 1 := fun t => ⟨h t.1, Ioo_subset_Icc_self (hh_maps t.1 t.2)⟩
    have hcomp_cont : Continuous (gJ ∘ hSub) := by
      have heq_f : gJ ∘ hSub = fun t : Ioo p q => I.f t.1 :=
        funext fun t => hh_eq t.1 t.2
      rw [heq_f]
      exact I.cont.comp_continuous continuous_subtype_val fun t =>
        ⟨le_trans hp0 (le_of_lt t.2.1), le_trans (le_of_lt t.2.2) hq1⟩
    have hhSub_cont : Continuous hSub := hgJ_emb.continuous_iff.mpr hcomp_cont
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp hhSub_cont
  have handle_mono : ∀ (I' J' : GoodInterval M) {p' q' : ℝ}
      (hp'0 : 0 ≤ p') (hp'q' : p' < q') (hq'1 : q' ≤ 1)
      (hp'W : p' = 0 ∨ I'.f p' ∉ J'.f '' Ioo 0 1)
      (hq'W : q' = 1 ∨ I'.f q' ∉ J'.f '' Ioo 0 1)
      (h' : ℝ → ℝ)
      (hh'_maps : ∀ t ∈ Ioo p' q', h' t ∈ Ioo (0 : ℝ) 1)
      (hh'_eq : ∀ t ∈ Ioo p' q', J'.f (h' t) = I'.f t)
      (hh'_cont : ContinuousOn h' (Ioo p' q'))
      (hh'_mono : StrictMonoOn h' (Ioo p' q')),
      (∃ γ : AddCircle (2 : ℝ) → M, Continuous γ ∧ Function.Injective γ) ∨
        (∃ K : GoodInterval M, K.f '' Ioo 0 1 = I'.f '' Ioo 0 1 ∪ J'.f '' Ioo 0 1) := by
    intro I' J' p' q' hp'0 hp'q' hq'1 hp'W hq'W h' hh'_maps hh'_eq hh'_cont hh'_mono
    obtain ⟨hL0, hLR, hR1, himg, hfp', hfq'⟩ :=
      strictMono_Ioo_image_and_limits I' J' hp'0 hp'q' hq'1 hh'_maps hh'_eq hh'_cont hh'_mono
    set L := sInf (h' '' Ioo p' q')
    set R := sSup (h' '' Ioo p' q')
    have hImgEq : I'.f '' Ioo p' q' = J'.f '' Ioo L R := by
      rw [← himg, image_image]
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, hh'_eq t ht⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (hh'_eq t ht).symm⟩
    have hp_or_L : p' = 0 ∨ L = 0 := by
      rcases hp'W with rfl | hnot
      · exact Or.inl rfl
      · right
        by_contra hLne
        have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLne)
        exact hnot ⟨L, ⟨hLpos, lt_of_lt_of_le hLR hR1⟩, hfp'.symm⟩
    have hq_or_R : q' = 1 ∨ R = 1 := by
      rcases hq'W with rfl | hnot
      · exact Or.inl rfl
      · right
        by_contra hRne
        have hRlt : R < 1 := lt_of_le_of_ne hR1 hRne
        exact hnot ⟨R, ⟨lt_of_le_of_lt hL0 hLR, hRlt⟩, hfq'.symm⟩
    by_cases hpz : p' = 0
    · by_cases hqo : q' = 1
      · right
        refine ⟨J', ?_⟩
        symm
        apply union_eq_right.mpr
        have hsub : I'.f '' Ioo 0 1 = J'.f '' Ioo L R := by
          rw [← hpz, ← hqo]
          exact hImgEq
        rw [hsub]
        exact image_mono fun s hs => ⟨lt_of_le_of_lt hL0 hs.1, lt_of_lt_of_le hs.2 hR1⟩
      · have hR_eq : R = 1 := hq_or_R.resolve_left hqo
        by_cases hLz : L = 0
        · right
          refine ⟨I', ?_⟩
          symm
          apply union_eq_left.mpr
          have hsub : J'.f '' Ioo 0 1 = I'.f '' Ioo p' q' := by
            rw [← hLz, ← hR_eq]
            exact hImgEq.symm
          rw [hsub]
          exact image_mono fun t ht => ⟨lt_of_le_of_lt hp'0 ht.1, lt_of_lt_of_le ht.2 hq'1⟩
        · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLz)
          have hqlt : q' < 1 := lt_of_le_of_ne hq'1 hqo
          have hres := merge_case3 I'.rev J'.rev (p := 1 - q') (R := 1 - L)
            (by linarith) (by linarith) (by linarith) (by linarith)
            (by simp only [GoodInterval.rev, sub_sub_cancel, sub_zero, hfq', hR_eq])
            (by simp only [GoodInterval.rev, sub_self, sub_sub_cancel, ← hpz, hfp'])
            (by
              ext y
              constructor
              · rintro ⟨t, ht, rfl⟩
                have ht' : 1 - t ∈ Ioo p' q' := ⟨by linarith [ht.2], by linarith [ht.1]⟩
                have hy : I'.f (1 - t) ∈ J'.f '' Ioo L R := hImgEq ▸ ⟨1 - t, ht', rfl⟩
                rcases hy with ⟨s, hs, hseq⟩
                exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp [GoodInterval.rev, hseq]⟩
              · rintro ⟨s, hs, rfl⟩
                have hs' : 1 - s ∈ Ioo L R := ⟨by linarith [hs.2], by linarith [hs.1]⟩
                have hy : J'.f (1 - s) ∈ I'.f '' Ioo p' q' := hImgEq.symm ▸ ⟨1 - s, hs', rfl⟩
                rcases hy with ⟨t, ht, hteq⟩
                exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [GoodInterval.rev, hteq]⟩)
          simpa only [GoodInterval.rev_img] using hres
    · have hL_eq : L = 0 := hp_or_L.resolve_left hpz
      have hppos : 0 < p' := lt_of_le_of_ne hp'0 (Ne.symm hpz)
      by_cases hRo : R = 1
      · right
        refine ⟨I', ?_⟩
        symm
        apply union_eq_left.mpr
        have hsub : J'.f '' Ioo 0 1 = I'.f '' Ioo p' q' := by
          rw [← hL_eq, ← hRo]
          exact hImgEq.symm
        rw [hsub]
        exact image_mono fun t ht => ⟨lt_of_le_of_lt hp'0 ht.1, lt_of_lt_of_le ht.2 hq'1⟩
      · have hq_eq : q' = 1 := hq_or_R.resolve_right hRo
        have hRlt : R < 1 := lt_of_le_of_ne hR1 hRo
        exact merge_case3 I' J' hppos (by linarith) (by linarith) hRlt
          (by rw [hfp', hL_eq]) (by rw [← hq_eq, hfq'])
          (by rw [← hq_eq, ← hL_eq, hImgEq])
  have hpW' : p = 0 ∨ I.f p ∉ J.f '' Ioo 0 1 := by
    by_cases hpz : p = 0
    · exact Or.inl hpz
    · right
      intro hmem
      exact hpW ⟨⟨lt_of_le_of_ne hp0 (Ne.symm hpz), hpq.trans_le hq1⟩, hmem⟩
  have hqW' : q = 1 ∨ I.f q ∉ J.f '' Ioo 0 1 := by
    by_cases hqo : q = 1
    · exact Or.inl hqo
    · right
      intro hmem
      exact hqW ⟨⟨hp0.trans_lt hpq, lt_of_le_of_ne hq1 hqo⟩, hmem⟩
  rcases hh_cont.strictMonoOn_of_injOn_Ioo hpq hh_inj with hmono | hanti
  · exact handle_mono I J hp0 hpq hq1 hpW' hqW' h hh_maps hh_eq hh_cont hmono
  · have hres := handle_mono I J.rev hp0 hpq hq1
      (by simpa [GoodInterval.rev_img] using hpW')
      (by simpa [GoodInterval.rev_img] using hqW')
      (fun t => 1 - h t)
      (fun t ht => ⟨by linarith [(hh_maps t ht).2], by linarith [(hh_maps t ht).1]⟩)
      (fun t ht => by simp [GoodInterval.rev, hh_eq t ht])
      (continuousOn_const.sub hh_cont)
      (fun a ha b hb hab => by linarith [hanti ha hb hab])
    simpa only [GoodInterval.rev_img] using hres

private lemma cover_induction {M : Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace E1 M] :
    ∀ k : ℕ, ∀ (L : List (GoodInterval M)), L.length = k →
      (⋃ I ∈ L, I.f '' Ioo 0 1) = univ →
      Nonempty (M ≃ₜ Circle) := by
  intro k
  induction k with
  | zero =>
    intro L hlen hcov
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have hx : x ∈ (⋃ I ∈ ([] : List (GoodInterval M)), I.f '' Ioo 0 1) := hcov.symm ▸ mem_univ x
    simp at hx
  | succ k ih =>
    intro L hlen hcov
    rcases L with _ | ⟨I₀, rest⟩
    · simp at hlen
    · rcases rest with _ | ⟨I₁, rest'⟩
      · exfalso
        have hmem : I₀.f 0 ∈ (⋃ I ∈ [I₀], I.f '' Ioo 0 1) := hcov.symm ▸ mem_univ (I₀.f 0)
        simp only [List.mem_singleton, iUnion_iUnion_eq_left] at hmem
        rcases hmem with ⟨t, ht, heq⟩
        have ht0 : t = 0 := I₀.inj (Ioo_subset_Icc_self ht) ⟨le_rfl, by norm_num⟩ heq
        linarith [ht.1]
      · let U₀ : Set M := I₀.f '' Ioo 0 1
        let Urest : Set M := ⋃ I ∈ (I₁ :: rest'), I.f '' Ioo 0 1
        have hU₀_open : IsOpen U₀ := I₀.open_img
        have hUrest_open : IsOpen Urest :=
          isOpen_biUnion fun I _ => I.open_img
        have hU₀_ne : U₀.Nonempty := ⟨I₀.f (1 / 2), ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
        have hUrest_ne : Urest.Nonempty :=
          ⟨I₁.f (1 / 2), mem_biUnion (List.mem_cons_self ..) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
        have hunion : U₀ ∪ Urest = univ := by
          rw [← hcov]
          ext x
          simp only [U₀, Urest, mem_union, mem_iUnion, List.mem_cons, exists_prop]
          constructor
          · rintro (h | ⟨I, hI, hx⟩)
            · exact ⟨I₀, Or.inl rfl, h⟩
            · exact ⟨I, Or.inr hI, hx⟩
          · rintro ⟨I, rfl | hI, hx⟩
            · exact Or.inl hx
            · exact Or.inr ⟨I, hI, hx⟩
        have hinter : (U₀ ∩ Urest).Nonempty := by
          by_contra hdisj
          rw [not_nonempty_iff_eq_empty] at hdisj
          have hsub := isPreconnected_univ U₀ Urest hU₀_open hUrest_open
            (by rw [hunion]) (by simpa [hunion] using hU₀_ne) (by simpa [hunion] using hUrest_ne)
          rcases hsub with ⟨x, _, hx1, hx2⟩
          have : x ∈ (∅ : Set M) := hdisj ▸ ⟨hx1, hx2⟩
          exact this
        rcases hinter with ⟨x, hx0, hxrest⟩
        simp only [Urest, mem_iUnion, exists_prop] at hxrest
        rcases hxrest with ⟨J, hJmem, hxJ⟩
        have hover : (I₀.f '' Ioo 0 1 ∩ J.f '' Ioo 0 1).Nonempty := ⟨x, hx0, hxJ⟩
        rcases merge_or_circle I₀ J hover with ⟨γ, hγ_cont, hγ_inj⟩ | ⟨K, hK_img⟩
        · exact homeomorph_of_continuous_injective_addCircle γ hγ_cont hγ_inj
        · obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hJmem
          let L' : List (GoodInterval M) := K :: (L₁ ++ L₂)
          have hL'_len : L'.length = k := by
            have h1 : (I₁ :: rest').length = k := by simpa using hlen
            rw [hsplit] at h1
            simp only [L', List.length_cons, List.length_append] at h1 ⊢
            omega
          have hL'_cov : (⋃ I ∈ L', I.f '' Ioo 0 1) = univ := by
            have hmem_rest (I : GoodInterval M) :
                I ∈ I₁ :: rest' ↔ I ∈ L₁ ∨ I = J ∨ I ∈ L₂ := by
              rw [hsplit]
              simp only [List.mem_append, List.mem_cons]
            rw [← hcov]
            ext y
            simp only [L', mem_iUnion, exists_prop]
            constructor
            · rintro ⟨I, hI, hy⟩
              rcases List.mem_cons.mp hI with rfl | hI'
              · rw [hK_img] at hy
                rcases hy with hy0 | hyJ
                · exact ⟨I₀, List.mem_cons_self .., hy0⟩
                · exact ⟨J, List.mem_cons_of_mem _ hJmem, hyJ⟩
              · rcases List.mem_append.mp hI' with h1 | h2
                · exact ⟨I, List.mem_cons_of_mem _ ((hmem_rest I).mpr (Or.inl h1)), hy⟩
                · exact ⟨I, List.mem_cons_of_mem _ ((hmem_rest I).mpr (Or.inr (Or.inr h2))), hy⟩
            · rintro ⟨I, hI, hy⟩
              rcases List.mem_cons.mp hI with rfl | hI'
              · exact ⟨K, List.mem_cons_self .., hK_img.symm ▸ Or.inl hy⟩
              · rcases (hmem_rest I).mp hI' with h1 | rfl | h2
                · exact ⟨I, List.mem_cons_of_mem _ (List.mem_append_left _ h1), hy⟩
                · exact ⟨K, List.mem_cons_self .., hK_img.symm ▸ Or.inr hy⟩
                · exact ⟨I, List.mem_cons_of_mem _ (List.mem_append_right _ h2), hy⟩
          exact ih L' hL'_len hL'_cov

end OMA.P_mo_424953_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1.H1 := by
  intro M _ _ _ _ _ _
  classical
  choose I hI using fun x : M => OMA.P_mo_424953_R1_H3_R1_H1.exists_goodInterval_around x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (I x).f '' Ioo 0 1)
    (fun x => (I x).open_img) (fun x _ => mem_iUnion.mpr ⟨x, hI x⟩)
  let L := t.toList.map I
  have hcov : (⋃ J ∈ L, J.f '' Ioo 0 1) = univ := by
    ext x
    simp only [mem_univ, iff_true, mem_iUnion, exists_prop]
    have hx := ht (mem_univ x)
    simp only [mem_iUnion, exists_prop] at hx
    rcases hx with ⟨y, hy, hxy⟩
    exact ⟨I y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩, hxy⟩
  exact OMA.P_mo_424953_R1_H3_R1_H1.cover_induction L.length L rfl hcov
