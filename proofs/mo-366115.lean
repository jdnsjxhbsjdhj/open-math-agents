import OMAStatements.S_mo_366115

open OMA.S_mo_366115 Topology

private theorem part1
    (M Mtilde H : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [TopologicalSpace Mtilde]
    [Group H] [MulAction H E3] [T2Space (QuotSpace H)]
    (d : ConeManifoldDevData M Mtilde H) :
    IsRamifiedCovering d := by
  classical
  let B : Set (QuotSpace H) := d.qM '' d.sing
  have hproper : IsProperMap d.qM := by
    rw [isProperMap_iff_isClosedMap_and_compact_fibers]
    exact ⟨d.hqM_cont, d.hqM_cont.isClosedMap,
      fun y => (isClosed_singleton.preimage d.hqM_cont).isCompact⟩
  have hB_closed : IsClosed B :=
    (d.hsing_closed.isCompact.image d.hqM_cont).isClosed
  have hfib_fin : ∀ y : {y : QuotSpace H // y ∉ B}, (d.qM ⁻¹' {y.1}).Finite := by
    intro y
    let F : Set M := d.qM ⁻¹' {y.1}
    have hF_compact : IsCompact F := (isClosed_singleton.preimage d.hqM_cont).isCompact
    have hnot_sing : ∀ x ∈ F, x ∉ d.sing := by
      intro x hx hxs
      exact y.2 ⟨x, hxs, hx⟩
    have hisol : ∀ x ∈ F, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ∩ F = {x} := by
      intro x hx
      rcases d.hloc_reg x (hnot_sing x hx) with ⟨e, hxs, hye⟩
      refine ⟨e.source, e.open_source, hxs, ?_⟩
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hzs, hzf⟩
        have heq : e z = e x := by
          rw [hye z hzs, hye x hxs]
          exact Eq.trans hzf hx.symm
        exact e.injOn hzs hxs heq
      · rintro rfl
        exact ⟨hxs, hx⟩
    choose U hU_open hU_mem hU_inter using hisol
    let U' : M → Set M := fun x => if hx : x ∈ F then U x hx else ∅
    have hU'_open : ∀ x : M, IsOpen (U' x) := by
      intro x
      by_cases hx : x ∈ F
      · simp only [U', dif_pos hx]
        exact hU_open x hx
      · simp only [U', dif_neg hx]
        exact isOpen_empty
    have hcover : F ⊆ ⋃ x ∈ F, U' x := by
      intro x hx
      exact Set.mem_biUnion hx (by simp only [U', dif_pos hx]; exact hU_mem x hx)
    rcases hF_compact.elim_finite_subcover_image (fun x _ => hU'_open x) hcover with
      ⟨t, htF, ht_fin, ht_cov⟩
    have hsub : F ⊆ t := by
      intro z hz
      have hmem := ht_cov hz
      simp only [Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨x, hxt, hzu⟩
      have hxF : x ∈ F := htF hxt
      simp only [U', dif_pos hxF] at hzu
      have hzx : z ∈ U x hxF ∩ F := ⟨hzu, hz⟩
      rw [hU_inter x hxF] at hzx
      rw [Set.mem_singleton_iff] at hzx
      rwa [hzx]
    exact ht_fin.subset hsub
  have hcov : IsCoveringMap (fun u : {x : M // d.qM x ∉ B} =>
      (⟨d.qM u.1, u.2⟩ : {y : QuotSpace H // y ∉ B})) := by
    let s : Set (QuotSpace H) := Bᶜ
    have hcovOn : IsCoveringMapOn d.qM s := by
      intro y₀ hy₀
      let F : Set M := d.qM ⁻¹' {y₀}
      have hF_fin : F.Finite := hfib_fin ⟨y₀, hy₀⟩
      haveI : Finite F := hF_fin.to_subtype
      haveI : DiscreteTopology F := Finite.instDiscreteTopology
      have hnot_sing : ∀ x : F, x.1 ∉ d.sing := fun x hxs => hy₀ ⟨x.1, hxs, x.2⟩
      choose e he_src he_eq using fun x : F => d.hloc_reg x.1 (hnot_sing x)
      -- Pairwise disjoint open neighborhoods around the finite fiber F in T2Space M
      have hsep : ∀ x y : F, x ≠ y → ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ x.1 ∈ U ∧ y.1 ∈ V ∧ Disjoint U V := by
        intro x y hne
        exact t2_separation (Subtype.coe_ne_coe.mpr hne)
      let sepL (x y : F) : Set M :=
        if h : x ≠ y then (hsep x y h).choose else Set.univ
      let sepR (x y : F) : Set M :=
        if h : x ≠ y then (hsep x y h).choose_spec.choose else Set.univ
      let V : F → Set M := fun x =>
        (⋂ y : F, sepL x y) ∩ (⋂ y : F, sepR y x)
      have hV_open : ∀ x : F, IsOpen (V x) := by
        intro x
        refine IsOpen.inter (isOpen_iInter_of_finite fun y => ?_) (isOpen_iInter_of_finite fun y => ?_)
        · by_cases h : x ≠ y
          · simp only [sepL, dif_pos h]
            exact (hsep x y h).choose_spec.choose_spec.1
          · simp only [sepL, dif_neg h]
            exact isOpen_univ
        · by_cases h : y ≠ x
          · simp only [sepR, dif_pos h]
            exact (hsep y x h).choose_spec.choose_spec.2.1
          · simp only [sepR, dif_neg h]
            exact isOpen_univ
      have hV_mem : ∀ x : F, x.1 ∈ V x := by
        intro x
        refine ⟨Set.mem_iInter.mpr fun y => ?_, Set.mem_iInter.mpr fun y => ?_⟩
        · by_cases h : x ≠ y
          · simp only [sepL, dif_pos h]
            exact (hsep x y h).choose_spec.choose_spec.2.2.1
          · simp only [sepL, dif_neg h]
            trivial
        · by_cases h : y ≠ x
          · simp only [sepR, dif_pos h]
            exact (hsep y x h).choose_spec.choose_spec.2.2.2.1
          · simp only [sepR, dif_neg h]
            trivial
      have hV_disj : ∀ x y : F, x ≠ y → Disjoint (V x) (V y) := by
        intro x y hne
        have h1 : V x ⊆ sepL x y :=
          Set.Subset.trans Set.inter_subset_left (Set.iInter_subset _ y)
        have h2 : V y ⊆ sepR x y :=
          Set.Subset.trans Set.inter_subset_right (Set.iInter_subset _ x)
        have hd : Disjoint (sepL x y) (sepR x y) := by
          simp only [sepL, sepR, dif_pos hne]
          exact (hsep x y hne).choose_spec.choose_spec.2.2.2.2
        exact hd.mono h1 h2
      let W : F → Set M := fun x => V x ∩ (e x).source
      have hW_open : ∀ x : F, IsOpen (W x) := fun x => (hV_open x).inter (e x).open_source
      have hW_mem : ∀ x : F, x.1 ∈ W x := fun x => ⟨hV_mem x, he_src x⟩
      have hW_disj : ∀ x y : F, x ≠ y → Disjoint (W x) (W y) := fun x y hne =>
        (hV_disj x y hne).mono Set.inter_subset_left Set.inter_subset_left
      let K : Set M := (⋃ x : F, W x)ᶜ
      have hK_closed : IsClosed K := (isOpen_iUnion hW_open).isClosed_compl
      have hqK_closed : IsClosed (d.qM '' K) := (hK_closed.isCompact.image d.hqM_cont).isClosed
      have hy0_not_qK : y₀ ∉ d.qM '' K := by
        rintro ⟨z, hzK, hzq⟩
        exact hzK (Set.mem_iUnion.mpr ⟨⟨z, hzq⟩, hW_mem ⟨z, hzq⟩⟩)
      have heW_eq : ∀ x : F, (e x) '' W x = (e x).target ∩ (e x).symm ⁻¹' W x := by
        intro x
        ext z
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hwsrc : w ∈ (e x).source := hw.2
          refine ⟨(e x).map_source hwsrc, ?_⟩
          rwa [(e x).left_inv hwsrc]
        · rintro ⟨hzt, hsw⟩
          exact ⟨(e x).symm z, hsw, (e x).right_inv hzt⟩
      have heW_open : ∀ x : F, IsOpen ((e x) '' W x) := by
        intro x
        rw [heW_eq x]
        exact (e x).continuousOn_symm.isOpen_inter_preimage (e x).open_target (hW_open x)
      let U : Set (QuotSpace H) := (d.qM '' K)ᶜ ∩ ⋂ x : F, (e x) '' W x
      have hU_open : IsOpen U :=
        hqK_closed.isOpen_compl.inter (isOpen_iInter_of_finite heW_open)
      have hy0_U : y₀ ∈ U := by
        refine ⟨hy0_not_qK, Set.mem_iInter.mpr fun x => ?_⟩
        refine ⟨x.1, hW_mem x, ?_⟩
        rw [he_eq x x.1 (he_src x)]
        exact x.2
      have hU_sub_img : ∀ x : F, U ⊆ (e x) '' W x := fun x =>
        Set.Subset.trans Set.inter_subset_right (Set.iInter_subset _ x)
      have hU_sub_tgt : ∀ x : F, U ⊆ (e x).target := fun x z hz => by
        have hmem := hU_sub_img x hz
        rw [heW_eq x] at hmem
        exact hmem.1
      have hsymm_mem_W : ∀ (x : F) (z : U), (e x).symm z.1 ∈ W x := by
        intro x z
        have hmem := hU_sub_img x z.2
        rw [heW_eq x] at hmem
        exact hmem.2
      have hsymm_qM : ∀ (x : F) (z : U), d.qM ((e x).symm z.1) = z.1 := by
        intro x z
        have hw := hsymm_mem_W x z
        rw [← he_eq x _ hw.2]
        exact (e x).right_inv (hU_sub_tgt x z.2)
      have hex_W : ∀ u : d.qM ⁻¹' U, ∃ x : F, u.1 ∈ W x := by
        intro u
        by_contra hnone
        have huK : u.1 ∈ K := by
          intro huU
          rcases Set.mem_iUnion.mp huU with ⟨x, hx⟩
          exact hnone ⟨x, hx⟩
        exact u.2.1 ⟨u.1, huK, rfl⟩
      have huniq_W : ∀ (u : M) (x₁ x₂ : F), u ∈ W x₁ → u ∈ W x₂ → x₁ = x₂ := by
        intro u x₁ x₂ h1 h2
        by_contra hne
        exact Set.disjoint_left.mp (hW_disj x₁ x₂ hne) h1 h2
      let idxOf : d.qM ⁻¹' U → F := fun u => Classical.choose (hex_W u)
      have hidx_mem : ∀ u : d.qM ⁻¹' U, u.1 ∈ W (idxOf u) :=
        fun u => Classical.choose_spec (hex_W u)
      have hidx_eq : ∀ (u : d.qM ⁻¹' U) (x : F), u.1 ∈ W x → idxOf u = x :=
        fun u x hx => huniq_W u.1 (idxOf u) x (hidx_mem u) hx
      have hidx_cont : Continuous idxOf := by
        rw [continuous_discrete_rng]
        intro x
        have hpre : idxOf ⁻¹' {x} = Subtype.val ⁻¹' W x := by
          ext u
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · rintro rfl
            exact hidx_mem u
          · intro hu
            exact hidx_eq u x hu
        rw [hpre]
        exact (hW_open x).preimage continuous_subtype_val
      let Hhomeo : d.qM ⁻¹' U ≃ₜ U × F :=
        { toFun := fun u => (⟨d.qM u.1, u.2⟩, idxOf u)
          invFun := fun p => ⟨(e p.2).symm p.1.1, by
            change d.qM ((e p.2).symm p.1.1) ∈ U
            rw [hsymm_qM p.2 p.1]
            exact p.1.2⟩
          left_inv := fun u => by
            apply Subtype.ext
            dsimp only
            have hw : u.1 ∈ W (idxOf u) := hidx_mem u
            rw [← he_eq (idxOf u) u.1 hw.2]
            exact (e (idxOf u)).left_inv hw.2
          right_inv := fun ⟨z, x⟩ => by
            apply Prod.ext
            · apply Subtype.ext
              exact hsymm_qM x z
            · exact hidx_eq _ x (hsymm_mem_W x z)
          continuous_toFun :=
            (Continuous.subtype_mk (d.hqM_cont.comp continuous_subtype_val) _).prodMk hidx_cont
          continuous_invFun := by
            rw [continuous_prod_of_discrete_right]
            intro x
            refine Continuous.subtype_mk ?_ _
            have hcontOn := (e x).continuousOn_symm.mono (hU_sub_tgt x)
            exact hcontOn.comp_continuous continuous_subtype_val (fun z => z.2) }
      refine ⟨inferInstance, U, hy0_U, hU_open, hU_open.preimage d.hqM_cont, Hhomeo, fun u => rfl⟩
    exact hcovOn.isCoveringMap_restrictPreimage
  exact ⟨hproper, hB_closed, hcov, hfib_fin⟩

namespace Part2

abbrev HGrp : Type := Multiplicative (ℝ × ℝ × ℤ)

noncomputable def vOf (h : HGrp) : E3 :=
  WithLp.toLp 2 ![h.toAdd.1, h.toAdd.2.1, (h.toAdd.2.2 : ℝ)]

private theorem vOf_one : vOf (1 : HGrp) = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [vOf]

private theorem vOf_mul (h₁ h₂ : HGrp) : vOf (h₁ * h₂) = vOf h₁ + vOf h₂ := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [vOf]

private noncomputable instance instMulActionH : MulAction HGrp E3 where
  smul h x := x + vOf h
  one_smul x := by
    change x + vOf 1 = x
    rw [vOf_one, add_zero]
  mul_smul h₁ h₂ x := by
    change x + vOf (h₁ * h₂) = (x + vOf h₂) + vOf h₁
    rw [vOf_mul]
    abel

private theorem smulH_eq (h : HGrp) (x : E3) : h • x = x + vOf h := rfl

private theorem isomH (h : HGrp) : Isometry (fun x : E3 => h • x) :=
  Isometry.of_dist_eq fun x y => by
    change dist (x + vOf h) (y + vOf h) = dist x y
    exact dist_add_right x y (vOf h)

private noncomputable def toCircFun : E3 → AddCircle (1 : ℝ) :=
  fun x => ((x.ofLp 2 : ℝ) : AddCircle (1 : ℝ))

private theorem toCircFun_cont : Continuous toCircFun := by
  have h1 : Continuous (fun x : E3 => x.ofLp 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  exact (continuous_quotient_mk' : Continuous (fun r : ℝ => (r : AddCircle (1 : ℝ)))).comp h1

private theorem toCircFun_inv (a b : E3) (h : (MulAction.orbitRel HGrp E3) a b) :
    toCircFun a = toCircFun b := by
  rcases h with ⟨g, hg⟩
  have hcoord : a.ofLp 2 = b.ofLp 2 + (g.toAdd.2.2 : ℝ) := by
    have hg' : b + vOf g = a := by simpa [smulH_eq] using hg
    have := congrArg (fun v : E3 => v.ofLp 2) hg'.symm
    simpa [vOf] using this
  dsimp only [toCircFun]
  rw [hcoord, QuotientAddGroup.mk_add]
  have hz : ((g.toAdd.2.2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨g.toAdd.2.2, by simp⟩
  rw [hz, add_zero]

private noncomputable def fromRealFun : ℝ → QuotSpace HGrp :=
  fun t => Quotient.mk (MulAction.orbitRel HGrp E3) (WithLp.toLp 2 ![0, 0, t])

private theorem fromRealFun_cont : Continuous fromRealFun := by
  have hvec : Continuous (fun t : ℝ => (WithLp.toLp 2 ![0, 0, t] : E3)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  exact continuous_quotient_mk'.comp hvec

private theorem fromRealFun_inv (t₁ t₂ : ℝ)
    (h : (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))) t₁ t₂) :
    fromRealFun t₁ = fromRealFun t₂ := by
  rw [QuotientAddGroup.leftRel_apply] at h
  rcases h with ⟨k, hk⟩
  have hdiff : t₂ = t₁ + (k : ℝ) := by
    have hk' : (k : ℝ) = -t₁ + t₂ := by simpa using hk
    linarith
  apply Quotient.sound
  refine ⟨Multiplicative.ofAdd (0, 0, -k), ?_⟩
  change (WithLp.toLp 2 ![0, 0, t₂] : E3) + vOf (Multiplicative.ofAdd (0, 0, -k)) =
    WithLp.toLp 2 ![0, 0, t₁]
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [vOf]
  · simp [vOf]
  · simp [vOf]
    linarith

private noncomputable def eQ : QuotSpace HGrp ≃ₜ AddCircle (1 : ℝ) where
  toFun := Quotient.lift toCircFun toCircFun_inv
  invFun := Quotient.lift fromRealFun fromRealFun_inv
  left_inv q := by
    induction q using Quotient.ind with
    | _ x =>
      change fromRealFun (x.ofLp 2) = Quotient.mk (MulAction.orbitRel HGrp E3) x
      apply Quotient.sound
      refine ⟨Multiplicative.ofAdd (-x.ofLp 0, -x.ofLp 1, 0), ?_⟩
      change x + vOf (Multiplicative.ofAdd (-x.ofLp 0, -x.ofLp 1, 0)) =
        WithLp.toLp 2 ![0, 0, x.ofLp 2]
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [vOf]
  right_inv c := by
    induction c using Quotient.ind with
    | _ t => rfl
  continuous_toFun := toCircFun_cont.quotient_lift toCircFun_inv
  continuous_invFun := fromRealFun_cont.quotient_lift fromRealFun_inv

private noncomputable def q0 : QuotSpace HGrp := eQ.symm (0 : AddCircle (1 : ℝ))
private noncomputable def q1 : QuotSpace HGrp := eQ.symm ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

private theorem q0_ne_q1 : q0 ≠ q1 := by
  intro heq
  have h01 : (0 : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    have := congrArg eQ heq
    simpa [q0, q1] using this
  have hmem : ((1 / 2 : ℝ) : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    have h0' : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := h01.symm
    rwa [QuotientAddGroup.eq_zero_iff] at h0'
  rcases hmem with ⟨k, hk⟩
  have hk' : (k : ℝ) = 1 / 2 := by simpa using hk
  have h2k : (2 * k : ℤ) = 1 := by
    have : ((2 * k : ℤ) : ℝ) = (1 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  omega

private theorem part2 :
    ∃ (M Mtilde H : Type)
      (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : TopologicalSpace Mtilde)
      (_ : Group H) (_ : MulAction H E3) (_ : T2Space (QuotSpace H))
      (_ : CompactSpace (QuotSpace H))
      (d : ConeManifoldDevData M Mtilde H),
      d.sing = ∅ ∧
      Function.Surjective d.qM ∧
      ¬ IsCoveringMap (fun u : {x : M // d.qM x ∉ d.qM '' d.sing} =>
        (⟨d.qM u.1, u.2⟩ : {y : QuotSpace H // y ∉ d.qM '' d.sing})) ∧
      ¬ IsProperMap d.qM := by
  classical
  haveI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  haveI hT2Q : T2Space (QuotSpace HGrp) := eQ.isEmbedding.t2Space
  haveI hCompQ : CompactSpace (QuotSpace HGrp) := eQ.symm.compactSpace
  haveI hConnQ : ConnectedSpace (QuotSpace HGrp) :=
    eQ.symm.surjective.connectedSpace eQ.symm.continuous
  let M : Type := {p : Bool × QuotSpace HGrp // p ≠ (true, q0)}
  let Mtilde : Type :=
    {p : Bool × E3 // (p.1, Quotient.mk (MulAction.orbitRel HGrp E3) p.2) ≠ (true, q0)}
  let pMap : Mtilde → M :=
    fun x => ⟨(x.1.1, Quotient.mk (MulAction.orbitRel HGrp E3) x.1.2), x.2⟩
  have hp_surj : Function.Surjective pMap := by
    rintro ⟨⟨b, q⟩, hq⟩
    rcases Quotient.exists_rep q with ⟨v, rfl⟩
    exact ⟨⟨(b, v), hq⟩, rfl⟩
  let devMap : Mtilde → E3 := fun x => x.1.2
  have hdev_equiv : ∀ a b : Mtilde, pMap a = pMap b → ∃ h : HGrp, h • devMap a = devMap b := by
    intro a b hab
    have hq : Quotient.mk (MulAction.orbitRel HGrp E3) a.1.2 =
        Quotient.mk (MulAction.orbitRel HGrp E3) b.1.2 := by
      have := congrArg (fun u : M => u.1.2) hab
      simpa [pMap] using this
    rcases Quotient.exact hq with ⟨h, hh⟩
    exact ⟨h⁻¹, by dsimp only [devMap]; rw [← hh, inv_smul_smul]⟩
  let qMMap : M → QuotSpace HGrp := fun u => u.1.2
  have hqM_cont : Continuous qMMap := continuous_snd.comp continuous_subtype_val
  have hloc_reg : ∀ x : M, x ∉ (∅ : Set M) →
      ∃ e : OpenPartialHomeomorph M (QuotSpace HGrp),
        x ∈ e.source ∧ ∀ y ∈ e.source, e y = qMMap y := by
    intro x _
    cases hb : x.1.1 with
    | false =>
      refine ⟨{
        toFun := qMMap
        invFun := fun q => ⟨(false, q), by simp⟩
        source := {u : M | u.1.1 = false}
        target := Set.univ
        map_source' := fun _ _ => trivial
        map_target' := fun _ _ => rfl
        left_inv' := fun u hu => by
          apply Subtype.ext
          exact Prod.ext hu.symm rfl
        right_inv' := fun _ _ => rfl
        open_source := (isOpen_discrete ({false} : Set Bool)).preimage
          (continuous_fst.comp continuous_subtype_val)
        open_target := isOpen_univ
        continuousOn_toFun := hqM_cont.continuousOn
        continuousOn_invFun :=
          (Continuous.subtype_mk (continuous_const.prodMk continuous_id)
            (fun _ => by simp)).continuousOn },
        hb, fun _ _ => rfl⟩
    | true =>
      have hne0 : x.1.2 ≠ q0 := by
        intro hq
        exact x.2 (Prod.ext hb hq)
      let invT : QuotSpace HGrp → M := fun q =>
        if h : q = q0 then ⟨(false, q0), by simp⟩
        else ⟨(true, q), fun heq => h (congrArg Prod.snd heq)⟩
      refine ⟨{
        toFun := qMMap
        invFun := invT
        source := {u : M | u.1.1 = true}
        target := {q : QuotSpace HGrp | q ≠ q0}
        map_source' := fun u hu hq => u.2 (Prod.ext hu hq)
        map_target' := fun q hq => by
          change (invT q).1.1 = true
          dsimp only [invT]
          rw [dif_neg hq]
        left_inv' := fun u hu => by
          have hne : u.1.2 ≠ q0 := fun hq => u.2 (Prod.ext hu hq)
          change invT u.1.2 = u
          dsimp only [invT]
          rw [dif_neg hne]
          apply Subtype.ext
          exact Prod.ext hu.symm rfl
        right_inv' := fun q hq => by
          change (invT q).1.2 = q
          dsimp only [invT]
          rw [dif_neg hq]
        open_source := (isOpen_discrete ({true} : Set Bool)).preimage
          (continuous_fst.comp continuous_subtype_val)
        open_target := isClosed_singleton.isOpen_compl
        continuousOn_toFun := hqM_cont.continuousOn
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hsub : Continuous (fun q : {q : QuotSpace HGrp // q ≠ q0} =>
              (⟨(true, q.1), fun heq => q.2 (congrArg Prod.snd heq)⟩ : M)) :=
            Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _
          refine hsub.congr fun q => ?_
          change _ = invT q.1
          dsimp only [invT]
          rw [dif_neg q.2] },
        hb, fun _ _ => rfl⟩
  let d : ConeManifoldDevData M Mtilde HGrp :=
    { isomH := isomH
      p := pMap
      hp_surj := hp_surj
      dev := devMap
      hdev_equiv := hdev_equiv
      qM := qMMap
      hqM_spec := fun _ => rfl
      hqM_cont := hqM_cont
      sing := ∅
      hsing_closed := isClosed_empty
      hloc_reg := hloc_reg }
  have hsurj : Function.Surjective d.qM := fun q => ⟨⟨(false, q), by simp⟩, rfl⟩
  have hnot_open_q0 : ¬ IsOpen ({q0} : Set (QuotSpace HGrp)) := by
    intro hopen
    have hclopen : IsClopen ({q0} : Set (QuotSpace HGrp)) := ⟨isClosed_singleton, hopen⟩
    have htop := hclopen.eq_univ (Set.singleton_nonempty q0)
    have : q1 ∈ ({q0} : Set (QuotSpace HGrp)) := htop ▸ Set.mem_univ q1
    exact q0_ne_q1 this.symm
  have hnot_cov : ¬ IsCoveringMap (fun u : {x : M // d.qM x ∉ d.qM '' d.sing} =>
      (⟨d.qM u.1, u.2⟩ : {y : QuotSpace HGrp // y ∉ d.qM '' d.sing})) := by
    intro hcov
    let f : {x : M // d.qM x ∉ d.qM '' d.sing} → {y : QuotSpace HGrp // y ∉ d.qM '' d.sing} :=
      fun u => ⟨d.qM u.1, u.2⟩
    have hq0_notB : q0 ∉ d.qM '' d.sing := by simp [d]
    rcases hcov ⟨q0, hq0_notB⟩ with ⟨_, U, hq0U, hUopen, _, Hh, hHh⟩
    let U0 : Set (QuotSpace HGrp) := Subtype.val '' U
    have hU0_open : IsOpen U0 := by
      have hU_pre : ∃ V : Set (QuotSpace HGrp), IsOpen V ∧ Subtype.val ⁻¹' V = U :=
        isOpen_induced_iff.mp hUopen
      rcases hU_pre with ⟨V, hVopen, rfl⟩
      have hEq : Subtype.val '' (Subtype.val ⁻¹' V : Set {y : QuotSpace HGrp // y ∉ d.qM '' d.sing}) = V := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨_, _, hyV, rfl⟩; exact hyV
        · intro hyV; exact ⟨y, by simp [d], hyV, rfl⟩
      dsimp only [U0]
      rw [hEq]
      exact hVopen
    have hne_sing : U0 ≠ {q0} := fun heq => hnot_open_q0 (heq ▸ hU0_open)
    have hq0_U0 : q0 ∈ U0 := ⟨⟨q0, hq0_notB⟩, hq0U, rfl⟩
    have hex_other : ∃ y ∈ U0, y ≠ q0 := by
      by_contra hall
      push Not at hall
      apply hne_sing
      ext y
      constructor
      · intro hy; exact hall y hy
      · intro hy; rw [Set.mem_singleton_iff] at hy; rwa [hy]
    rcases hex_other with ⟨y, ⟨⟨y', hy'B⟩, hy'U, rfl⟩, hyne⟩
    let uF : f ⁻¹' U := ⟨⟨⟨(false, y'), by simp⟩, by simp [d]⟩, hy'U⟩
    let uT : f ⁻¹' U := ⟨⟨⟨(true, y'), fun heq => hyne (congrArg Prod.snd heq)⟩, by simp [d]⟩, hy'U⟩
    have hu_ne : uF ≠ uT := by
      intro heq
      have := congrArg (fun w : f ⁻¹' U => w.1.1.1.1) heq
      simp [uF, uT] at this
    have hfib_sub : Subsingleton (f ⁻¹' {⟨q0, hq0_notB⟩}) := by
      constructor
      rintro ⟨⟨⟨⟨b₁, y₁⟩, hne₁⟩, _⟩, hf₁⟩ ⟨⟨⟨⟨b₂, y₂⟩, hne₂⟩, _⟩, hf₂⟩
      have hy1 : y₁ = q0 := congrArg Subtype.val hf₁
      have hy2 : y₂ = q0 := congrArg Subtype.val hf₂
      have hb1 : b₁ = false := by
        cases b₁ with
        | false => rfl
        | true => exact False.elim (hne₁ (Prod.ext rfl hy1))
      have hb2 : b₂ = false := by
        cases b₂ with
        | false => rfl
        | true => exact False.elim (hne₂ (Prod.ext rfl hy2))
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (hb1.trans hb2.symm) (hy1.trans hy2.symm)
    have h1 : (Hh uF).1 = (Hh uT).1 := by
      apply Subtype.ext
      rw [hHh uF, hHh uT]
    have h2 : (Hh uF).2 = (Hh uT).2 := Subsingleton.elim _ _
    exact hu_ne (Hh.injective (Prod.ext h1 h2))
  have hnot_proper : ¬ IsProperMap d.qM := by
    intro hprop
    have hcompM : IsCompact (Set.univ : Set M) := by
      have : (d.qM ⁻¹' Set.univ : Set M) = Set.univ := rfl
      rw [← this]
      exact hprop.isCompact_preimage isCompact_univ
    have himg : IsCompact (Subtype.val '' (Set.univ : Set M)) :=
      hcompM.image continuous_subtype_val
    have hclosed : IsClosed (Subtype.val '' (Set.univ : Set M)) := himg.isClosed
    have hcompl_eq : (Subtype.val '' (Set.univ : Set M))ᶜ = ({(true, q0)} : Set (Bool × QuotSpace HGrp)) := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists,
        Set.mem_singleton_iff, M]
      constructor
      · intro h
        by_contra hne
        exact h ⟨p, hne, rfl⟩
      · rintro rfl ⟨_, hne, heq⟩
        exact hne heq
    have hopen_pt : IsOpen ({(true, q0)} : Set (Bool × QuotSpace HGrp)) := by
      rw [← hcompl_eq]
      exact hclosed.isOpen_compl
    have hopen_q0 : IsOpen ({q0} : Set (QuotSpace HGrp)) := by
      have hpre : (fun q : QuotSpace HGrp => (true, q)) ⁻¹' ({(true, q0)} : Set (Bool × QuotSpace HGrp)) = {q0} := by
        ext q; simp
      rw [← hpre]
      exact hopen_pt.preimage (continuous_const.prodMk continuous_id)
    exact hnot_open_q0 hopen_q0
  exact ⟨M, Mtilde, HGrp, inferInstance, inferInstance, inferInstance,
    inferInstance, instMulActionH, hT2Q, hCompQ, d, rfl, hsurj, hnot_cov, hnot_proper⟩

end Part2

theorem OMA.solution : type_of% @OMA.S_mo_366115.main :=
  ⟨part1, Part2.part2⟩
