import OMAStatements.S_mo_426007

open OMA.S_mo_426007
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace P426007

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] (D : SlopeData C)

theorem ses_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance

theorem ses_epi {X Y : C} (g : X ⟶ Y) [Epi g] :
    (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel g) inferInstance inferInstance

theorem ses_sum (X Y : C) :
    (ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y) (by simp)).ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

theorem zero_of_isZero {T : C} (h : IsZero T) : D.rk T = 0 ∧ D.deg T = 0 := by
  have hs : (ShortComplex.mk (0 : T ⟶ T) (0 : T ⟶ T) (by simp)).ShortExact := by
    have : Mono (0 : T ⟶ T) := ⟨fun _ _ _ => h.eq_of_tgt _ _⟩
    have : Epi (0 : T ⟶ T) := ⟨fun _ _ _ => h.eq_of_src _ _⟩
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ h) inferInstance inferInstance
  have h1 := D.rk_add _ hs
  have h2 := D.deg_add _ hs
  dsimp only at h1 h2
  exact ⟨by omega, by linarith⟩

theorem iso_inv {X Y : C} (e : X ≅ Y) : D.rk X = D.rk Y ∧ D.deg X = D.deg Y := by
  have hs := ses_mono e.hom
  have hz : IsZero (cokernel e.hom) := isZero_cokernel_of_epi e.hom
  have h0 := zero_of_isZero D hz
  have h1 := D.rk_add _ hs
  have h2 := D.deg_add _ hs
  dsimp only at h1 h2
  exact ⟨by omega, by linarith⟩

theorem tf_of_mono {X Y : C} (m : X ⟶ Y) [Mono m] (h : TorsionFree D Y) : TorsionFree D X := by
  intro T f hT
  rw [← cancel_mono m, zero_comp]
  exact h T _ hT

/-- A map from a torsion free rank one object to a torsion free object is zero or injective. -/
theorem zero_or_mono {X Y : C} (hX : TorsionFree D X) (hY : TorsionFree D Y) (hr : D.rk X = 1) (f : X ⟶ Y) :
    f = 0 ∨ Mono f := by
  have h1 := D.rk_add _ (ses_epi (factorThruImage f))
  dsimp only at h1
  by_cases h0 : D.rk (Limits.image f) = 0
  · left
    rw [← Limits.image.fac f, hY _ (Limits.image.ι f) h0, comp_zero]
  · right
    have hk : D.rk (kernel (factorThruImage f)) = 0 := by omega
    have : Mono (factorThruImage f) := mono_of_kernel_ι_eq_zero _ (hX _ _ hk)
    rw [← Limits.image.fac f]
    exact mono_comp _ _

variable {E : C}

theorem quotSeq_exact (L : Subobject E) : (quotSeq L).ShortExact := ses_mono L.arrow

theorem quot_rk (L : Subobject E) : D.rk E = D.rk (L : C) + D.rk (cokernel L.arrow) :=
  D.rk_add _ (quotSeq_exact L)

theorem quot_deg (L : Subobject E) : D.deg E = D.deg (L : C) + D.deg (cokernel L.arrow) :=
  D.deg_add _ (quotSeq_exact L)

theorem le_of_zero {L L' : Subobject E} (h : L'.arrow ≫ cokernel.π L.arrow = 0) : L' ≤ L := by
  have : Mono (quotSeq L).f := (quotSeq_exact L).mono_f
  exact Subobject.le_of_comm ((quotSeq_exact L).exact.lift L'.arrow h) ((quotSeq_exact L).exact.lift_f _ _)

/-- An inclusion of saturated subobjects of the same rank is an equality. -/
theorem eq_of_le {L L' : Subobject E} (hL : IsLineSub D E L) (hL' : IsLineSub D E L') (h : L ≤ L') : L = L' := by
  refine le_antisymm h ?_
  have h1 := D.rk_add _ (ses_mono (Subobject.ofLE L L' h))
  dsimp only at h1
  have h0 : D.rk (cokernel (Subobject.ofLE L L' h)) = 0 := by
    have := hL.1; have := hL'.1; omega
  have hz : Subobject.ofLE L L' h ≫ L'.arrow ≫ cokernel.π L.arrow = 0 := by
    rw [← Category.assoc, Subobject.ofLE_arrow, cokernel.condition]
  have h2 : L'.arrow ≫ cokernel.π L.arrow = 0 := by
    rw [← cokernel.π_desc _ _ hz, hL.2 _ (cokernel.desc _ _ hz) h0, comp_zero]
  exact le_of_zero h2

/-- Two different saturated rank one subobjects meet trivially. -/
theorem sum_mono (hE : TorsionFree D E) {L L' : Subobject E} (hL : IsLineSub D E L) (hL' : IsLineSub D E L')
    (hne : L' ≠ L) : Mono (biprod.desc L.arrow L'.arrow) := by
  have hw : Mono (L'.arrow ≫ cokernel.π L.arrow) := by
    rcases zero_or_mono D (tf_of_mono D L'.arrow hE) hL.2 hL'.1 (L'.arrow ≫ cokernel.π L.arrow) with h | h
    · exfalso
      refine hne (eq_of_le D hL' hL ?_)
      exact le_of_zero h
    · exact h
  refine Preadditive.mono_of_cancel_zero _ fun {P} g hg => ?_
  have h1 : (g ≫ biprod.fst) ≫ L.arrow + (g ≫ biprod.snd) ≫ L'.arrow = 0 := by
    rw [← hg, biprod.desc_eq]
    simp
  have h2 : g ≫ biprod.snd = 0 := by
    rw [← cancel_mono (L'.arrow ≫ cokernel.π L.arrow), zero_comp]
    have := congrArg (· ≫ cokernel.π L.arrow) h1
    simpa using this
  have h3 : g ≫ biprod.fst = 0 := by
    rw [h2, zero_comp, add_zero] at h1
    rw [← cancel_mono L.arrow, zero_comp, h1]
  exact biprod.hom_ext _ _ (by rw [h3, zero_comp]) (by rw [h2, zero_comp])

theorem coker_data {L L' : Subobject E} (hr : D.rk E = 2) (hL : IsLineSub D E L) (hL' : IsLineSub D E L')
    [Mono (biprod.desc L.arrow L'.arrow)] :
    D.rk (cokernel (biprod.desc L.arrow L'.arrow)) = 0 ∧
      D.deg (cokernel (biprod.desc L.arrow L'.arrow)) = D.deg E - D.deg (L : C) - D.deg (L' : C) := by
  have h1 := D.rk_add _ (ses_mono (biprod.desc L.arrow L'.arrow))
  have h2 := D.deg_add _ (ses_mono (biprod.desc L.arrow L'.arrow))
  have h3 := D.rk_add _ (ses_sum (L : C) (L' : C))
  have h4 := D.deg_add _ (ses_sum (L : C) (L' : C))
  have h5 := hL.1
  have h6 := hL'.1
  dsimp only at h1 h2 h3 h4
  exact ⟨by omega, by linarith⟩

theorem deg_sum_le (hE : TorsionFree D E) (hr : D.rk E = 2) {L L' : Subobject E} (hL : IsLineSub D E L)
    (hL' : IsLineSub D E L') (hne : L' ≠ L) : D.deg (L : C) + D.deg (L' : C) ≤ D.deg E := by
  have := sum_mono D hE hL hL' hne
  obtain ⟨h1, h2⟩ := coker_data D hr hL hL'
  have := D.deg_nonneg_of_rk_zero _ h1
  linarith

variable [HasExt.{w} C]

theorem ext_sub {T : C} (hT : D.rk T = 0) (h0 : ∀ x : Ext.{w} T E 1, x = 0) {L : Subobject E}
    (hL : IsLineSub D E L) (x : Ext.{w} T (L : C) 1) : x = 0 := by
  obtain ⟨x₃, h3⟩ := Ext.covariant_sequence_exact₁ T (quotSeq_exact L) x (h0 _) (zero_add 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₃
  have hf : f = 0 := hL.2 _ f hT
  rw [← h3, hf, Ext.mk₀_zero, Ext.zero_comp]
  rfl

theorem split_of_extClass_zero {S : ShortComplex C} (hS : S.ShortExact)
    (h : (hS.extClass : Ext.{w} S.X₃ S.X₁ 1) = 0) : ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 _ := by
  obtain ⟨x₂, h2⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1)
    (by rw [h, Ext.comp_zero])
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
  refine ⟨s, (Ext.mk₀_bijective _ _).1 ?_⟩
  rw [← h2, Ext.mk₀_comp_mk₀]

theorem extClass_zero_of_retract {S : ShortComplex C} (hS : S.ShortExact) (r : S.X₂ ⟶ S.X₁)
    (hr : S.f ≫ r = 𝟙 _) : (hS.extClass : Ext.{w} S.X₃ S.X₁ 1) = 0 := by
  have h1 := Ext.comp_mk₀_id (hS.extClass : Ext.{w} S.X₃ S.X₁ 1)
  rw [← hr, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.zero_comp] at h1
  exact h1.symm

/-- If the degrees add up to the degree of E, then E is the direct sum of the two subobjects. -/
theorem sum_iso (hE : IsBundle.{w} D E) (hr : D.rk E = 2) {L L' : Subobject E} (hL : IsLineSub D E L)
    (hL' : IsLineSub D E L') (hne : L' ≠ L) (hd : D.deg (L : C) + D.deg (L' : C) = D.deg E) :
    IsIso (biprod.desc L.arrow L'.arrow) := by
  have hm := sum_mono D hE.1 hL hL' hne
  obtain ⟨h1, h2⟩ := coker_data D hr hL hL'
  have h0 := hE.2 _ h1 (by rw [h2]; linarith)
  have hS := ses_mono (biprod.desc L.arrow L'.arrow)
  have hx : (hS.extClass : Ext.{w} _ _ 1) = 0 := by
    obtain ⟨x₁, h3⟩ := Ext.covariant_sequence_exact₂ _ (ses_sum (L : C) (L' : C)) hS.extClass
      (ext_sub D h1 h0 hL' _)
    rw [← h3, ext_sub D h1 h0 hL x₁, Ext.zero_comp]
  obtain ⟨s, hs⟩ := split_of_extClass_zero hS hx
  dsimp only at s hs
  have hs0 : s = 0 := hE.1 _ s h1
  rw [hs0, zero_comp] at hs
  have hepi : Epi (biprod.desc L.arrow L'.arrow) := by
    refine epi_of_cokernel_π_eq_zero _ ?_
    rw [← Category.comp_id (cokernel.π _), ← hs, comp_zero]
  exact isIso_of_mono_of_epi _

omit [HasExt.{w} C] in
/-- The quotient by a subobject given by a short exact sequence. -/
theorem lineSub_mk {S : ShortComplex C} (hS : S.ShortExact) [Mono S.f] (h1 : D.rk S.X₁ = 1)
    (h3 : TorsionFree D S.X₃) :
    IsLineSub D S.X₂ (Subobject.mk S.f) ∧ D.deg ((Subobject.mk S.f : Subobject S.X₂) : C) = D.deg S.X₁ := by
  have hi := iso_inv D (Subobject.underlyingIso S.f)
  refine ⟨⟨hi.1.trans h1, ?_⟩, hi.2⟩
  let e1 : cokernel (Subobject.mk S.f).arrow ≅ cokernel S.f :=
    cokernel.mapIso _ _ (Subobject.underlyingIso S.f) (Iso.refl _) (by simp)
  let e2 : cokernel S.f ≅ S.X₃ := (cokernelIsCokernel S.f).coconePointUniqueUpToIso hS.gIsCokernel
  exact tf_of_mono D (e1 ≪≫ e2).hom h3

omit [HasExt.{w} C] in
/-- The saturation of a rank one subobject. -/
theorem saturate (hr : D.rk E = 2) (F : Subobject E) (hF : D.rk (F : C) = 1) :
    ∃ L : Subobject E, IsLineSub D E L ∧ F ≤ L ∧ D.deg (F : C) ≤ D.deg (L : C) := by
  obtain ⟨T, hT, hTf⟩ := D.exists_torsion (cokernel F.arrow)
  let g : E ⟶ cokernel T.arrow := cokernel.π F.arrow ≫ cokernel.π T.arrow
  have hg : Epi g := epi_comp _ _
  have hS := ses_epi g
  have a1 := quot_rk D F
  have a2 := quot_deg D F
  have a3 := quot_rk D T
  have a4 := quot_deg D T
  have a5 := D.rk_add _ hS
  have a6 := D.deg_add _ hS
  have a7 := D.deg_nonneg_of_rk_zero _ hT
  dsimp only at a5 a6
  obtain ⟨b1, b2⟩ := lineSub_mk D hS (by dsimp only; omega) hTf
  refine ⟨Subobject.mk (kernel.ι g), b1, ?_, ?_⟩
  · refine Subobject.le_mk_of_comm (kernel.lift g F.arrow ?_) (kernel.lift_ι _ _ _)
    simp [g]
  · dsimp only at b2
    rw [b2]
    linarith

omit [HasExt.{w} C] in
theorem exists_destab (hr : D.rk E = 2) (hs : ¬ IsStable D E) : ∃ L, IsDestabilising D E L := by
  unfold IsStable at hs
  push Not at hs
  obtain ⟨F, h0, h2, h⟩ := hs
  have h1 : D.rk (F : C) = 1 := by omega
  rw [h1, hr] at h
  obtain ⟨L, hL, -, hd⟩ := saturate D hr F h1
  refine ⟨L, hL, le_trans ?_ hd⟩
  simpa using h

omit [HasExt.{w} C] in
theorem not_stable (hr : D.rk E = 2) {L : Subobject E} (hL : IsDestabilising D E L) : ¬ IsStable D E := by
  intro h
  have h1 := h L (by rw [hL.1.1]; norm_num) (by rw [hL.1.1, hr]; norm_num)
  rw [hL.1.1, hr] at h1
  have h2 := hL.2
  norm_num at h1
  linarith

omit [HasExt.{w} C] in
theorem isSum_of_iso {L L' : Subobject E} (hL : IsLineSub D E L) (hL' : IsLineSub D E L')
    (h : IsIso (biprod.desc L.arrow L'.arrow)) : IsSum D E :=
  ⟨_, _, hL.1, hL'.1, ⟨(asIso (biprod.desc L.arrow L'.arrow)).symm⟩⟩

theorem destab_unique (hE : IsBundle.{w} D E) (hr : D.rk E = 2) (hs : ¬ IsSum D E) {L L' : Subobject E}
    (hL : IsDestabilising D E L) (hL' : IsDestabilising D E L') : L' = L := by
  by_contra hne
  have h1 := deg_sum_le D hE.1 hr hL.1 hL'.1 hne
  have h2 := hL.2
  have h3 := hL'.2
  exact hs (isSum_of_iso D hL.1 hL'.1 (sum_iso D hE hr hL.1 hL'.1 hne (by linarith)))

omit [HasExt.{w} C] in
/-- The first summand of a decomposition is a saturated subobject, and a retract. -/
theorem summand (hE : TorsionFree D E) {A B : C} (e : E ≅ A ⊞ B) (hA : D.rk A = 1) :
    ∃ L : Subobject E, IsLineSub D E L ∧ D.deg (L : C) = D.deg A ∧ ∃ r : E ⟶ (L : C), L.arrow ≫ r = 𝟙 _ := by
  let S : ShortComplex C := ShortComplex.mk (biprod.inl ≫ e.inv) (e.hom ≫ biprod.snd) (by simp)
  have hS : S.ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ (ses_sum A B)
    exact ShortComplex.isoMk (Iso.refl _) e.symm (Iso.refl _) (by simp [S]) (by simp [S])
  have hm : Mono S.f := hS.mono_f
  have hB : TorsionFree D B := tf_of_mono D (biprod.inr ≫ e.inv) hE
  obtain ⟨h1, h2⟩ := lineSub_mk D hS hA hB
  refine ⟨Subobject.mk S.f, h1, h2, (e.hom ≫ biprod.fst) ≫ (Subobject.underlyingIso S.f).inv, ?_⟩
  have h3 : S.f ≫ e.hom ≫ biprod.fst = 𝟙 A := by simp [S]
  have h4 : (Subobject.mk S.f).arrow = (Subobject.underlyingIso S.f).hom ≫ S.f := by simp
  calc (Subobject.mk S.f).arrow ≫ (e.hom ≫ biprod.fst) ≫ (Subobject.underlyingIso S.f).inv
      = (Subobject.underlyingIso S.f).hom ≫ (S.f ≫ e.hom ≫ biprod.fst) ≫ (Subobject.underlyingIso S.f).inv := by
        rw [h4]; simp only [Category.assoc]
    _ = 𝟙 _ := by rw [h3, Category.id_comp, Iso.hom_inv_id]

theorem not_nonsplit {L : Subobject E} (r : E ⟶ (L : C)) (h : L.arrow ≫ r = 𝟙 _) : ¬ IsNonsplit.{w} L := by
  rintro ⟨hS, hne⟩
  exact hne (extClass_zero_of_retract hS r h)

theorem not_sum (hE : IsBundle.{w} D E) (hr : D.rk E = 2) {L : Subobject E} (hL : IsDestabilising D E L)
    (hn : IsNonsplit.{w} L) : ¬ IsSum D E := by
  have key : ∀ A B : C, D.rk A = 1 → (e : E ≅ A ⊞ B) → D.deg E / 2 ≤ D.deg A → False := by
    intro A B hA e hd
    obtain ⟨M, hM, hMd, r, hMr⟩ := summand D hE.1 e hA
    by_cases hne : M = L
    · subst hne
      exact not_nonsplit r hMr hn
    · have h1 := deg_sum_le D hE.1 hr hL.1 hM hne
      have h2 := hL.2
      have h3 := sum_iso D hE hr hL.1 hM hne (by linarith)
      refine not_nonsplit (inv (biprod.desc L.arrow M.arrow) ≫ biprod.fst) ?_ hn
      have h4 : L.arrow = biprod.inl ≫ biprod.desc L.arrow M.arrow := by simp
      calc L.arrow ≫ inv (biprod.desc L.arrow M.arrow) ≫ biprod.fst
          = (biprod.inl ≫ biprod.desc L.arrow M.arrow) ≫ inv (biprod.desc L.arrow M.arrow) ≫ biprod.fst := by
            rw [← h4]
        _ = 𝟙 _ := by rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inl_fst]
  rintro ⟨A, B, hA, hB, ⟨e⟩⟩
  have h1 := (iso_inv D e).2
  have h2 := D.deg_add _ (ses_sum A B)
  dsimp only at h2
  by_cases h : D.deg E / 2 ≤ D.deg A
  · exact key A B hA e h
  · exact key B A hB (e ≪≫ biprod.braiding A B) (by push Not at h; linarith)

theorem nonsplit_of_not_sum (hr : D.rk E = 2) (hs : ¬ IsSum D E) {L : Subobject E}
    (hL : IsLineSub D E L) : IsNonsplit.{w} L := by
  refine ⟨quotSeq_exact L, fun h => hs ?_⟩
  obtain ⟨s, hsg⟩ := split_of_extClass_zero (quotSeq_exact L) h
  have hq := quot_rk D L
  refine ⟨(L : C), cokernel L.arrow, hL.1, by have := hL.1; omega, ⟨?_⟩⟩
  exact (ShortComplex.Splitting.ofExactOfSection _ (quotSeq_exact L).exact s hsg
    (quotSeq_exact L).mono_f).isoBinaryBiproduct

omit [HasExt.{w} C] in
theorem destab_map {L : Subobject E} (hL : IsDestabilising D E L) {E' : C} (e : E ≅ E') :
    IsDestabilising D E' ((Subobject.map e.hom).obj L) := by
  let S : ShortComplex C := ShortComplex.mk (L.arrow ≫ e.hom) (e.inv ≫ cokernel.π L.arrow) (by simp)
  have hS : S.ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ (quotSeq_exact L)
    exact ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp [S, quotSeq]) (by simp [S, quotSeq])
  have hm : Mono S.f := hS.mono_f
  obtain ⟨h1, h2⟩ := lineSub_mk D hS hL.1.1 hL.1.2
  have h3 : (Subobject.map e.hom).obj L = Subobject.mk S.f := by
    conv_lhs => rw [← Subobject.mk_arrow L]
    exact Subobject.map_mk _ _
  rw [h3]
  refine ⟨h1, ?_⟩
  have h4 := hL.2
  rw [(iso_inv D e).2] at h4
  exact h4.trans_eq h2.symm

end P426007

open P426007

theorem OMA.solution : type_of% @OMA.S_mo_426007.main := by
  intro C _ _ _ D E hE hr
  refine ⟨⟨fun ⟨h1, h2⟩ => ?_, fun ⟨L, hL, hn⟩ => ⟨not_stable D hr hL, not_sum D hE hr hL hn⟩⟩, fun h1 h2 => ?_⟩
  · obtain ⟨L, hL⟩ := exists_destab D hr h1
    exact ⟨L, hL, nonsplit_of_not_sum D hr h2 hL.1⟩
  · obtain ⟨L, hL⟩ := exists_destab D hr h1
    have hq := quot_rk D L
    have hd := quot_deg D L
    have hu : ∀ L', IsDestabilising D E L' → L' = L := fun L' hL' => destab_unique D hE hr h2 hL hL'
    refine ⟨L, hL, hu, nonsplit_of_not_sum D hr h2 hL.1, by have := hL.1.1; omega,
      by have := hL.2; linarith, fun F hF hFd => ?_, fun L' hL' hne => ?_,
      fun φ => hu _ (destab_map D hL φ), fun E' e => destab_map D hL e⟩
    · obtain ⟨M, hM, hle, hMd⟩ := saturate D hr F hF
      rwa [hu M ⟨hM, hFd.trans hMd⟩] at hle
    · have h3 := deg_sum_le D hE.1 hr hL.1 hL' hne
      rcases h3.lt_or_eq with h4 | h4
      · linarith
      · exact absurd (isSum_of_iso D hL.1 hL' (sum_iso D hE hr hL.1 hL' hne h4)) h2
