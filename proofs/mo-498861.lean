import OMAStatements.S_mo_498861
import Mathlib

open CategoryTheory TopCat TopologicalSpace Opposite Topology OMA.S_mo_498861

namespace Aux498861
abbrev Ab0 := AddCommGrpCat.{0}
variable {T T' : TopCat.{0}}

noncomputable abbrev pb (h : T ⟶ T') : T'.Sheaf Ab0 ⥤ T.Sheaf Ab0 := Sheaf.pullback Ab0 h
noncomputable abbrev adj (h : T ⟶ T') := Sheaf.pullbackPushforwardAdjunction Ab0 h

/-- the map on stalks given by a morphism to a direct image -/
noncomputable def stp (h : T ⟶ T') {G : T'.Presheaf Ab0} {P : T.Presheaf Ab0} (u : G ⟶ (Presheaf.pushforward Ab0 h).obj P) (t : T) :
    G.stalk (h t) ⟶ P.stalk t :=
  (Presheaf.stalkFunctor Ab0 (h t)).map u ≫ Presheaf.stalkPushforward Ab0 h P t

theorem stp_germ (h : T ⟶ T') {G : T'.Presheaf Ab0} {P : T.Presheaf Ab0} (u : G ⟶ (Presheaf.pushforward Ab0 h).obj P) (t : T)
    (U : Opens T') (hU : h t ∈ U) (g : G.obj (op U)) :
    stp h u t (G.germ U (h t) hU g) = P.germ ((Opens.map h).obj U) t hU (u.app (op U) g) := by
  change Presheaf.stalkPushforward Ab0 h P t ((Presheaf.stalkFunctor Ab0 (h t)).map u (G.germ U (h t) hU g)) = _
  refine (congrArg (Presheaf.stalkPushforward Ab0 h P t) (Presheaf.stalkFunctor_map_germ_apply U (h t) hU u g)).trans ?_
  exact ConcreteCategory.congr_hom (Presheaf.stalkPushforward_germ Ab0 h P U t hU) (u.app (op U) g)

theorem stp_comp (h : T ⟶ T') {G : T'.Presheaf Ab0} {P Q : T.Presheaf Ab0} (u : G ⟶ (Presheaf.pushforward Ab0 h).obj P)
    (e : P ⟶ Q) (t : T) (x : G.stalk (h t)) :
    stp h (u ≫ (Presheaf.pushforward Ab0 h).map e) t x = (Presheaf.stalkFunctor Ab0 t).map e (stp h u t x) := by
  obtain ⟨U, hU, g, rfl⟩ := G.exists_germ_eq x
  rw [stp_germ, stp_germ]
  exact (Presheaf.stalkFunctor_map_germ_apply ((Opens.map h).obj U) t hU e (u.app (op U) g)).symm

noncomputable abbrev unitH (h : T ⟶ T') (G : T'.Sheaf Ab0) : G.presheaf ⟶ (Presheaf.pushforward Ab0 h).obj ((pb h).obj G).presheaf :=
  ((adj h).unit.app G).hom

theorem unit_factor (h : T ⟶ T') (G : T'.Sheaf Ab0) :
    ∃ (e : ((pb h).obj G).presheaf ⟶ (presheafToSheaf (Opens.grothendieckTopology T) Ab0 ⋙ sheafToPresheaf _ _).obj ((Presheaf.pullback Ab0 h).obj G.presheaf)), IsIso e ∧
      unitH h G ≫ (Presheaf.pushforward Ab0 h).map e = (Presheaf.pullbackPushforwardAdjunction Ab0 h).unit.app G.presheaf ≫
        (Presheaf.pushforward Ab0 h).map (toSheafify (Opens.grothendieckTopology T) ((Presheaf.pullback Ab0 h).obj G.presheaf)) := by
  let adj2 := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map h) Ab0 (Opens.grothendieckTopology T') (Opens.grothendieckTopology T)
  let e := (Adjunction.leftAdjointUniq ((Opens.map h).sheafAdjunctionContinuous Ab0 (Opens.grothendieckTopology T') (Opens.grothendieckTopology T)) adj2).app G
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app ((Opens.map h).sheafAdjunctionContinuous Ab0 (Opens.grothendieckTopology T') (Opens.grothendieckTopology T)) adj2 G
  have h2 := Adjunction.map_restrictFullyFaithful_unit_app (((Opens.map h).op.lanAdjunction Ab0).comp (sheafificationAdjunction (Opens.grothendieckTopology T) Ab0))
      (L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map h) Ab0 (Opens.grothendieckTopology T') (Opens.grothendieckTopology T))
      (R := (Opens.map h).sheafPushforwardContinuous Ab0 (Opens.grothendieckTopology T') (Opens.grothendieckTopology T))
      (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology T') Ab0) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _) G
  refine ⟨((sheafToPresheaf _ _).mapIso e).hom, Iso.isIso_hom _, ?_⟩
  refine (congrArg (fun z => z.hom) h1).trans (h2.trans ?_)
  ext U x
  simp
  rfl

theorem stalk_bij {P Q : T.Presheaf Ab0} (e : P ⟶ Q) [IsIso e] (t : T) : Function.Bijective ((Presheaf.stalkFunctor Ab0 t).map e) :=
  ConcreteCategory.bijective_of_isIso ((Presheaf.stalkFunctor Ab0 t).map e)

theorem st_bij (h : T ⟶ T') (G : T'.Sheaf Ab0) (t : T) : Function.Bijective (stp h (unitH h G) t) := by
  obtain ⟨e, he, h1⟩ := unit_factor h G
  have h2 : ∀ x, (Presheaf.stalkFunctor Ab0 t).map e (stp h (unitH h G) t x) =
      (Presheaf.stalkFunctor Ab0 t).map (toSheafify (Opens.grothendieckTopology T) ((Presheaf.pullback Ab0 h).obj G.presheaf))
        (stp h ((Presheaf.pullbackPushforwardAdjunction Ab0 h).unit.app G.presheaf) t x) := by
    intro x
    rw [← stp_comp, h1, stp_comp]
  have i1 : Function.Bijective (stp h ((Presheaf.pullbackPushforwardAdjunction Ab0 h).unit.app G.presheaf) t) :=
    haveI : IsIso (stp h ((Presheaf.pullbackPushforwardAdjunction Ab0 h).unit.app G.presheaf) t) :=
      (Presheaf.stalkPullbackIso Ab0 h G.presheaf t).isIso_hom
    ConcreteCategory.bijective_of_isIso _
  have i2 : Function.Bijective ((Presheaf.stalkFunctor Ab0 t).map (toSheafify (Opens.grothendieckTopology T) ((Presheaf.pullback Ab0 h).obj G.presheaf))) :=
    haveI := Presheaf.stalkFunctor_map_unit_toSheafify_isIso t Ab0 ((Presheaf.pullback Ab0 h).obj G.presheaf)
    ConcreteCategory.bijective_of_isIso _
  have h3 := i2.comp i1
  refine (Function.Bijective.of_comp_iff' (stalk_bij e t) _).1 ?_
  exact (congrArg Function.Bijective (funext h2)).mpr h3

theorem st_germ (h : T ⟶ T') (G : T'.Sheaf Ab0) (t : T) (U : Opens T') (hU : h t ∈ U) (g : G.presheaf.obj (op U)) :
    stp h (unitH h G) t (G.presheaf.germ U (h t) hU g) = ((pb h).obj G).presheaf.germ ((Opens.map h).obj U) t hU ((unitH h G).app (op U) g) :=
  stp_germ h (unitH h G) t U hU g

section etale
variable {Z : TopCat.{0}} (R : Z.Sheaf Ab0)

abbrev E := R.presheaf.EtaleSpace

variable {R} in
/-- the section of the etale space given by a section of the sheaf -/
noncomputable def gs {W : Opens Z} (s : R.presheaf.obj (op W)) (z : Z) (hz : z ∈ W) : E R := ⟨z, R.presheaf.germ W z hz s⟩

variable {R} in
theorem gs_inj {W W' : Opens Z} {s : R.presheaf.obj (op W)} {s' : R.presheaf.obj (op W')} {z : Z} {hz : z ∈ W} {hz' : z ∈ W'}
    (h : gs s z hz = gs s' z hz') : R.presheaf.germ W z hz s = R.presheaf.germ W' z hz' s' := by
  simpa [gs] using h

variable {R} in
theorem gs_cont {W : Opens Z} (s : R.presheaf.obj (op W)) : Continuous fun z : W => gs s z.1 z.2 := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, f, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨z, hz⟩ ⟨hzU, h⟩
  obtain ⟨V, hV, i1, i2, h3⟩ := R.presheaf.germ_eq z hz hzU s f h
  have : Subtype.val ⁻¹' (V : Set Z) ∈ 𝓝 (⟨z, hz⟩ : W) := (V.isOpen.preimage continuous_subtype_val).mem_nhds hV
  filter_upwards [this] with w hw
  refine ⟨i2.le hw, ?_⟩
  change R.presheaf.germ W w.1 w.2 s = R.presheaf.germ U w.1 _ f
  rw [← R.presheaf.germ_res_apply i1 w.1 hw, h3, R.presheaf.germ_res_apply]

variable {R} in
theorem exists_gs (e : E R) : ∃ (W : Opens Z) (hW : e.base ∈ W) (s : R.presheaf.obj (op W)), gs s e.base hW = e := by
  obtain ⟨W, hW, s, hs⟩ := R.presheaf.exists_germ_eq e.germ
  exact ⟨W, hW, s, by cases e; simp only [gs]; congr⟩

variable {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B] (φ : Z ≃ₜ Y × B)

/-- the sheaf is locally constant along the slices over the points of Y -/
def SliceConst : Prop :=
  ∀ z₀ : Z, ∃ (A : Type) (N : Opens Z) (τ : ∀ z : Z, R.presheaf.stalk z → A), z₀ ∈ N ∧
    (∀ z ∈ N, (φ z).1 = (φ z₀).1 → Function.Bijective (τ z)) ∧
    ∀ (W : Opens Z) (s : R.presheaf.obj (op W)) (z₁ : Z) (h₁ : z₁ ∈ W), z₁ ∈ N → (φ z₁).1 = (φ z₀).1 →
      ∃ O : Set Z, IsOpen O ∧ z₁ ∈ O ∧ ∀ z (hz : z ∈ W), z ∈ O → z ∈ N → (φ z).1 = (φ z₀).1 →
        τ z (R.presheaf.germ W z hz s) = τ z₁ (R.presheaf.germ W z₁ h₁ s)

abbrev Ey (y : Y) := {e : E R // (φ e.base).1 = y}

def py (y : Y) (e : Ey R φ y) : B := (φ e.1.base).2

theorem py_cont (y : Y) : Continuous (py R φ y) :=
  continuous_snd.comp (φ.continuous.comp ((Presheaf.EtaleSpace.continuous_base _).comp continuous_subtype_val))

variable {R φ} in
theorem py_base {y : Y} (e : Ey R φ y) : φ.symm (y, py R φ y e) = e.1.base := by
  rw [Homeomorph.symm_apply_eq]
  exact Prod.ext e.2.symm rfl

variable {R φ} in
theorem cov (hR : SliceConst R φ) (y : Y) : IsCoveringMap (py R φ y) := by
  intro b₀
  obtain ⟨A, N, τ, hN, hb, hl⟩ := hR (φ.symm (y, b₀))
  simp only [Homeomorph.apply_symm_apply] at hb hl
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  have hc : Continuous fun b : B => φ.symm (y, b) := φ.symm.continuous.comp (by fun_prop)
  let N' : Set B := {b | φ.symm (y, b) ∈ N}
  have hN' : IsOpen N' := N.isOpen.preimage hc
  have hin : ∀ e : py R φ y ⁻¹' N', e.1.1.base ∈ N := fun e => by
    have := e.2
    change φ.symm (y, py R φ y e.1) ∈ N at this
    rwa [py_base] at this
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := A) ⟨inferInstance, N', hN, hN', hN'.preimage (py_cont R φ y), ?_⟩
  have hbb : ∀ b : N', Function.Bijective (τ (φ.symm (y, b.1))) := fun b => hb _ b.2 (by simp)
  let inv : N' × A → py R φ y ⁻¹' N' := fun q =>
    ⟨⟨⟨φ.symm (y, q.1.1), Function.surjInv (hbb q.1).2 q.2⟩, by simp⟩, by
      change py R φ y _ ∈ N'
      simpa [py] using q.1.2⟩
  refine ⟨{ toFun := fun e => (⟨py R φ y e.1, e.2⟩, τ e.1.1.base e.1.1.germ)
            invFun := inv
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun _ => rfl⟩
  · rintro ⟨⟨⟨z, g⟩, hz⟩, hz'⟩
    subst hz
    apply Subtype.ext
    apply Subtype.ext
    have h1 : φ.symm ((φ z).1, (φ z).2) = z := φ.symm_apply_apply z
    have key : ∀ (z' : Z) (h : z' = z) (hs : Function.Surjective (τ z')) (hi : Function.Injective (τ z)),
        (⟨z', Function.surjInv hs (τ z g)⟩ : E R) = ⟨z, g⟩ := by
      rintro _ rfl hs hi
      congr 1
      exact hi (Function.surjInv_eq hs _)
    exact key _ h1 _ (hb z (hin ⟨⟨⟨z, g⟩, rfl⟩, hz'⟩) rfl).1
  · rintro ⟨b, a⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [inv, py]
    · exact Function.surjInv_eq (hbb b).2 a
  · refine Continuous.prodMk ((py_cont R φ y).comp continuous_subtype_val |>.subtype_mk _) ?_
    rw [continuous_iff_continuousAt]
    intro e
    obtain ⟨W, hW, s, hs⟩ := exists_gs e.1.1
    obtain ⟨O, hO, heO, h⟩ := hl W s e.1.1.base hW (hin e) e.1.2
    rw [ContinuousAt, nhds_discrete A, Filter.tendsto_pure]
    have h1 : R.presheaf.germ W e.1.1.base hW s = e.1.1.germ := by
      have h9 := hs
      rcases e with ⟨⟨⟨z, g⟩, hz⟩, hz'⟩
      simpa [gs] using h9
    have h2 := (Presheaf.EtaleSpace.eventually_nhds e.1.1 hW s h1)
    have h3 : ∀ᶠ g' in 𝓝 e.1.1, Presheaf.EtaleSpace.base g' ∈ O :=
      (Presheaf.EtaleSpace.continuous_base _).continuousAt.eventually (hO.mem_nhds heO)
    have hv : ContinuousAt (fun e : py R φ y ⁻¹' N' => e.1.1) e := (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    filter_upwards [hv.eventually h2, hv.eventually h3] with e' ⟨h4, h5⟩ h6
    rw [h5, ← h1]
    exact h _ h4 h6 (hin e') e'.1.2
  · rw [continuous_iff_continuousAt]
    rintro ⟨b, a⟩
    obtain ⟨W, hW, s, hs⟩ := exists_gs (inv (b, a)).1.1
    have hz : φ.symm (y, b.1) ∈ W := hW
    obtain ⟨O, hO, heO, h⟩ := hl W s _ hz b.2 (by simp)
    have h1 : τ _ (R.presheaf.germ W _ hz s) = a := by
      have h2 : R.presheaf.germ W _ hz s = Function.surjInv (hbb b).2 a := by simpa [gs, inv] using hs
      rw [h2]
      exact Function.surjInv_eq (hbb b).2 a
    have hcN : Continuous fun q : N' × A => φ.symm (y, q.1.1) := hc.comp (by fun_prop)
    have hsn : ∀ᶠ q : N' × A in 𝓝 (b, a), q.2 = a := by
      have h9 := (continuous_snd : Continuous (Prod.snd : N' × A → A)).continuousAt (x := (b, a))
      rw [ContinuousAt, nhds_discrete A, Filter.tendsto_pure] at h9
      exact h9
    have h3 : ∀ᶠ q : N' × A in 𝓝 (b, a), φ.symm (y, q.1.1) ∈ (W : Set Z) ∩ O ∧ q.2 = a :=
      (hcN.continuousAt.eventually ((W.isOpen.inter hO).mem_nhds ⟨hz, heO⟩)).and hsn
    have h4 : ∀ᶠ q : N' × A in 𝓝 (b, a), ∃ hq : φ.symm (y, q.1.1) ∈ W, (inv q).1.1 = gs s _ hq := by
      filter_upwards [h3] with q hq
      refine ⟨hq.1.1, ?_⟩
      have h5 := h _ hq.1.1 hq.1.2 q.1.2 (by simp)
      change (⟨_, _⟩ : E R) = ⟨_, _⟩
      congr 1
      apply (hbb q.1).1
      exact (Function.surjInv_eq (hbb q.1).2 q.2).trans (hq.2.trans (h5.trans h1).symm)
    rw [ContinuousAt, nhds_subtype_eq_comap, Filter.tendsto_comap_iff, nhds_subtype_eq_comap, Filter.tendsto_comap_iff]
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro M hM
    have h6 := (gs_cont s).continuousAt (x := ⟨φ.symm (y, b.1), hz⟩)
    rw [ContinuousAt] at h6
    have h7 : gs s _ hz = (inv (b, a)).1.1 := hs
    have h8 : ∀ᶠ w : W in 𝓝 ⟨φ.symm (y, b.1), hz⟩, gs s w.1 w.2 ∈ M := h6 (by dsimp only; rw [h7]; exact hM)
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h8
    filter_upwards [h4, hcN.continuousAt.eventually h8] with q ⟨hq, h9⟩ h10
    change (inv q).1.1 ∈ M
    rw [h9]
    exact h10 ⟨_, hq⟩ rfl

variable {R φ} in
/-- a continuous section of the etale space over the slice of y -/
def IsSec (y : Y) (t : C(B, Ey R φ y)) : Prop := ∀ b, (t b).1.base = φ.symm (y, b)

variable {R φ} in
theorem py_sec {y : Y} {t : C(B, Ey R φ y)} (ht : IsSec y t) (b : B) : py R φ y (t b) = b := by
  simp [py, ht b]

variable {R φ} in
theorem exists_sec [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] (hR : SliceConst R φ) (y : Y) (b₀ : B)
    (e : E R) (he : e.base = φ.symm (y, b₀)) : ∃ t : C(B, Ey R φ y), IsSec y t ∧ (t b₀).1 = e := by
  let e₀ : Ey R φ y := ⟨e, by rw [he]; simp⟩
  obtain ⟨t, ⟨h1, h2⟩, -⟩ := (cov hR y).existsUnique_continuousMap_lifts (ContinuousMap.id B) b₀ e₀ (by simp [py, e₀, he])
  refine ⟨t, fun b => ?_, by rw [h1]⟩
  rw [← py_base (t b)]
  congr 2
  exact congrFun h2 b

variable {R φ} in
/-- a continuous section that agrees with a section of the sheaf at a point agrees with it on connected sets -/
theorem box (hR : SliceConst R φ) {y : Y} {t : C(B, Ey R φ y)} (ht : IsSec y t) {W : Opens Z} (s : R.presheaf.obj (op W))
    {B₁ : Set B} (hB : IsPreconnected B₁) (hW : ∀ b ∈ B₁, φ.symm (y, b) ∈ W) {b₂ : B} (hb₂ : b₂ ∈ B₁)
    (h : (t b₂).1 = gs s _ (hW b₂ hb₂)) (b : B) (hb : b ∈ B₁) : (t b).1 = gs s _ (hW b hb) := by
  haveI : PreconnectedSpace B₁ := isPreconnected_iff_preconnectedSpace.1 hB
  let g : B₁ → Ey R φ y := fun b => ⟨gs s _ (hW b.1 b.2), by simp [gs]⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    exact (gs_cont s).comp (Continuous.subtype_mk (φ.symm.continuous.comp (by fun_prop)) fun b : B₁ => hW b.1 b.2)
  have := (cov hR y).eq_of_comp_eq (t.continuous.comp continuous_subtype_val) hg (by
    ext b
    change py R φ y (t b) = py R φ y (g b)
    rw [py_sec ht]
    simp [py, g, gs]) ⟨b₂, hb₂⟩ (Subtype.ext h)
  exact congrArg Subtype.val (congrFun this ⟨b, hb⟩)

/-- the projection to Y -/
def prY : Z ⟶ TopCat.of Y := TopCat.ofHom ⟨fun z => (φ z).1, continuous_fst.comp φ.continuous⟩

variable {R φ} in
theorem ext_inj [PreconnectedSpace B] (hR : SliceConst R φ) (z₀ : Z) (V : Opens (TopCat.of Y)) (hV : (φ z₀).1 ∈ V)
    (r r' : R.presheaf.obj (op ((Opens.map (prY φ)).obj V))) (h : gs r z₀ hV = gs r' z₀ hV) :
    ∃ (V' : Opens (TopCat.of Y)) (i : V' ⟶ V), (φ z₀).1 ∈ V' ∧
      R.presheaf.map ((Opens.map (prY φ)).map i).op r = R.presheaf.map ((Opens.map (prY φ)).map i).op r' := by
  obtain ⟨W, hW, i1, i2, h3⟩ := R.presheaf.germ_eq z₀ _ _ r r' (gs_inj h)
  have hc : Continuous fun y : Y => φ.symm (y, (φ z₀).2) := φ.symm.continuous.comp (by fun_prop)
  let V' : Opens (TopCat.of Y) := ⟨{y | φ.symm (y, (φ z₀).2) ∈ W} ∩ V, (W.isOpen.preimage hc).inter V.isOpen⟩
  have hz₀ : φ.symm ((φ z₀).1, (φ z₀).2) = z₀ := φ.symm_apply_apply z₀
  refine ⟨V', homOfLE fun y hy => hy.2, ⟨by change φ.symm ((φ z₀).1, (φ z₀).2) ∈ W; rw [hz₀]; exact hW, hV⟩, ?_⟩
  apply Presheaf.section_ext R
  intro z hz
  have hz1 : φ.symm ((φ z).1, (φ z₀).2) ∈ W := hz.1
  have hz2 : (φ z).1 ∈ V := hz.2
  rw [R.presheaf.germ_res_apply, R.presheaf.germ_res_apply]
  have hin : ∀ b : B, φ.symm ((φ z).1, b) ∈ (Opens.map (prY φ)).obj V := fun b => by
    change (φ (φ.symm ((φ z).1, b))).1 ∈ V
    simpa using hz2
  let t : C(B, Ey R φ (φ z).1) := ⟨fun b => ⟨gs r _ (hin b), by simp [gs]⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (gs_cont r).comp (Continuous.subtype_mk (φ.symm.continuous.comp (by fun_prop)) hin)⟩
  have h4 := box hR (t := t) (fun _ => rfl) r' isPreconnected_univ (fun b _ => hin b) (Set.mem_univ (φ z₀).2) (by
    change (⟨_, _⟩ : E R) = ⟨_, _⟩
    congr 1
    rw [← R.presheaf.germ_res_apply i1 _ hz1, h3, R.presheaf.germ_res_apply]) (φ z).2 (Set.mem_univ _)
  have h5 : φ.symm ((φ z).1, (φ z).2) = z := φ.symm_apply_apply z
  have h6 : ∀ (z' : Z) (_ : z' = z) (m : z' ∈ (Opens.map (prY φ)).obj V), gs r z' m = gs r' z' m → gs r z hz2 = gs r' z hz2 := by
    rintro _ rfl m hm; exact hm
  exact gs_inj (h6 _ h5 _ h4)

variable {R φ} in
theorem exists_box (W : Opens Z) (y : Y) (b : B) [LocallyConnectedSpace B] (h : φ.symm (y, b) ∈ W) :
    ∃ (V : Set Y) (B₁ : Set B), IsOpen V ∧ IsOpen B₁ ∧ y ∈ V ∧ b ∈ B₁ ∧ IsPreconnected B₁ ∧ ∀ y' ∈ V, ∀ b' ∈ B₁, φ.symm (y', b') ∈ W := by
  obtain ⟨V, B₂, hV, hB, hy, hb, hs⟩ := isOpen_prod_iff.1 (W.isOpen.preimage φ.symm.continuous) y b h
  obtain ⟨B₁, h1, h2, h3, h4⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› b B₂ (hB.mem_nhds hb)
  exact ⟨V, B₁, hV, h2, hy, h3, h4.isPreconnected, fun y' hy' b' hb' => hs ⟨hy', h1 hb'⟩⟩

variable {R φ} in
theorem ext_surj [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] (hR : SliceConst R φ) (z₀ : Z)
    (x : R.presheaf.stalk z₀) : ∃ (V : Opens (TopCat.of Y)) (hV : (φ z₀).1 ∈ V)
      (r : R.presheaf.obj (op ((Opens.map (prY φ)).obj V))), R.presheaf.germ _ z₀ hV r = x := by
  obtain ⟨W₀, hW₀, s₀, rfl⟩ := R.presheaf.exists_germ_eq x
  have hz₀ : φ.symm ((φ z₀).1, (φ z₀).2) = z₀ := φ.symm_apply_apply z₀
  obtain ⟨V₀, B₀, hV₀, hB₀, hy₀, hb₀, hBc, hbox⟩ := exists_box (φ := φ) W₀ (φ z₀).1 (φ z₀).2 (by rw [hz₀]; exact hW₀)
  choose t ht ht0 using fun y : V₀ => exists_sec hR y.1 (φ z₀).2 (gs s₀ _ (hbox y.1 y.2 _ hb₀)) rfl
  -- near every point the sections come from the sheaf
  let P : Y → B → Prop := fun y₁ b₁ => ∃ (O : Opens Z) (s : R.presheaf.obj (op O)), φ.symm (y₁, b₁) ∈ O ∧
    ∀ (y : V₀) (b : B) (h : φ.symm (y.1, b) ∈ O), (t y b).1 = gs s _ h
  have mkP : ∀ (y₁ : Y) (b₁ : B) (V : Set Y) (B₁ : Set B) (O₁ : Opens Z) (s : R.presheaf.obj (op O₁)), IsOpen V → IsOpen B₁ → y₁ ∈ V → b₁ ∈ B₁ →
      ∀ hO : (∀ y ∈ V, ∀ b ∈ B₁, φ.symm (y, b) ∈ O₁), (∀ (y : V₀) (hy : y.1 ∈ V) (b : B) (hb : b ∈ B₁), (t y b).1 = gs s _ (hO y.1 hy b hb)) → P y₁ b₁ := by
    intro y₁ b₁ V B₁ O₁ s hV hB hy hb hO h
    let O : Opens Z := ⟨φ ⁻¹' (V ×ˢ B₁), (hV.prod hB).preimage φ.continuous⟩
    have hle : O ≤ O₁ := by
      intro z hz
      have := hO (φ z).1 hz.1 (φ z).2 hz.2
      rwa [show φ.symm ((φ z).1, (φ z).2) = z from φ.symm_apply_apply z] at this
    refine ⟨O, R.presheaf.map (homOfLE hle).op s, by change φ (φ.symm (y₁, b₁)) ∈ V ×ˢ B₁; simpa using ⟨hy, hb⟩, ?_⟩
    intro y b hyb
    have hyb' : φ (φ.symm (y.1, b)) ∈ V ×ˢ B₁ := hyb
    rw [Homeomorph.apply_symm_apply] at hyb'
    rw [h y hyb'.1 b hyb'.2]
    change (⟨_, _⟩ : E R) = ⟨_, _⟩
    congr 1
    exact (R.presheaf.germ_res_apply (homOfLE hle) _ hyb s).symm
  have hP : ∀ y₁ : V₀, ∀ b₁, P y₁ b₁ := by
    intro y₁
    have hcl : IsClopen {b₁ | P y₁ b₁} := by
      constructor
      · rw [← closure_subset_iff_isClosed]
        intro b₁ hb₁
        obtain ⟨O₁, hO₁, s₁, hs₁⟩ := exists_gs (t y₁ b₁).1
        rw [ht y₁ b₁] at hO₁
        have hs₁' : gs s₁ _ hO₁ = (t y₁ b₁).1 := by
          rw [← hs₁]
          congr 1
          exact (ht y₁ b₁).symm
        obtain ⟨V₁, B₁, hV₁, hB₁, hyV, hbB, hBc₁, hbox₁⟩ := exists_box (φ := φ) O₁ y₁.1 b₁ hO₁
        obtain ⟨b₂, hb₂, O₂, s₂, hz₂, h₂⟩ := mem_closure_iff.1 hb₁ B₁ hB₁ hbB
        have h3 := box hR (ht y₁) s₁ hBc₁ (hbox₁ y₁.1 hyV) hbB hs₁'.symm b₂ hb₂
        have h4 := h₂ y₁ b₂ hz₂
        obtain ⟨M, hM, i1, i2, h5⟩ := R.presheaf.germ_eq _ _ _ s₁ s₂ (gs_inj (h3.symm.trans h4))
        have hc : Continuous fun y : Y => φ.symm (y, b₂) := φ.symm.continuous.comp (by fun_prop)
        refine mkP y₁.1 b₁ (V₁ ∩ {y | φ.symm (y, b₂) ∈ M}) B₁ O₁ s₁ (hV₁.inter (M.isOpen.preimage hc)) hB₁ ⟨hyV, hM⟩ hbB
          (fun y hy b hb => hbox₁ y hy.1 b hb) ?_
        intro y hy b hb
        refine box hR (ht y) s₁ hBc₁ (hbox₁ y.1 hy.1) hb₂ ?_ b hb
        rw [h₂ y b₂ (i2.le hy.2)]
        change (⟨_, _⟩ : E R) = ⟨_, _⟩
        congr 1
        rw [← R.presheaf.germ_res_apply i1 _ hy.2, h5, R.presheaf.germ_res_apply]
      · rw [isOpen_iff_mem_nhds]
        rintro b₁ ⟨O, s, hO, h⟩
        have hc : Continuous fun b : B => φ.symm (y₁.1, b) := φ.symm.continuous.comp (by fun_prop)
        filter_upwards [(O.isOpen.preimage hc).mem_nhds hO] with b hb
        exact ⟨O, s, hb, h⟩
    have hne : {b₁ | P y₁ b₁}.Nonempty := ⟨(φ z₀).2, mkP y₁.1 _ V₀ B₀ W₀ s₀ hV₀ hB₀ y₁.2 hb₀ hbox
      fun y hy b hb => box hR (ht y) s₀ hBc (hbox y.1 hy) hb₀ (ht0 y) b hb⟩
    intro b
    have := hcl.eq_univ hne
    have h9 : b ∈ {b₁ | P y₁ b₁} := by rw [this]; trivial
    exact h9
  choose O s hO hs using hP
  let V : Opens (TopCat.of Y) := ⟨V₀, hV₀⟩
  let W : Opens Z := (Opens.map (prY φ)).obj V
  let U : V₀ × B → Opens Z := fun q => O q.1 q.2 ⊓ W
  have hcov : W ≤ iSup U := by
    intro z hz
    refine Opens.mem_iSup.2 ⟨(⟨(φ z).1, hz⟩, (φ z).2), ?_, hz⟩
    have := hO ⟨(φ z).1, hz⟩ (φ z).2
    rwa [show φ.symm ((φ z).1, (φ z).2) = z from φ.symm_apply_apply z] at this
  -- the value of the glued section at a point
  have hval : ∀ (q : V₀ × B) (z : Z) (hz : z ∈ O q.1 q.2) (hzW : z ∈ W), gs (s q.1 q.2) z hz = (t ⟨(φ z).1, hzW⟩ (φ z).2).1 := by
    intro q z hz hzW
    have h1 : φ.symm ((φ z).1, (φ z).2) = z := φ.symm_apply_apply z
    rw [hs q.1 q.2 ⟨(φ z).1, hzW⟩ (φ z).2 (by rw [h1]; exact hz)]
    congr 1
    exact h1.symm
  obtain ⟨r, hr, -⟩ := R.existsUnique_gluing' U W (fun q => homOfLE inf_le_right) hcov
    (fun q => R.presheaf.map (homOfLE inf_le_left).op (s q.1 q.2)) (by
      intro q q'
      apply Presheaf.section_ext R
      intro z hz
      erw [R.presheaf.germ_res_apply, R.presheaf.germ_res_apply, R.presheaf.germ_res_apply, R.presheaf.germ_res_apply]
      exact gs_inj ((hval q z hz.1.1 hz.1.2).trans (hval q' z hz.2.1 hz.1.2).symm))
  refine ⟨V, hy₀, r, ?_⟩
  have hzW : z₀ ∈ W := hy₀
  have h1 := hO ⟨(φ z₀).1, hy₀⟩ (φ z₀).2
  have hz₁ : z₀ ∈ O ⟨(φ z₀).1, hy₀⟩ (φ z₀).2 := by rwa [hz₀] at h1
  have h2 := congrArg (R.presheaf.germ (U (⟨(φ z₀).1, hy₀⟩, (φ z₀).2)) z₀ ⟨hz₁, hzW⟩) (hr (⟨(φ z₀).1, hy₀⟩, (φ z₀).2))
  erw [R.presheaf.germ_res_apply, R.presheaf.germ_res_apply] at h2
  refine h2.trans (gs_inj ((hval (⟨(φ z₀).1, hy₀⟩, (φ z₀).2) z₀ hz₁ hzW).trans ?_))
  rw [ht0 ⟨(φ z₀).1, hy₀⟩]
  congr 1

end etale


section counit
variable {Z : TopCat.{0}} {R : Z.Sheaf Ab0} {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B] {φ : Z ≃ₜ Y × B}

theorem counit_iso [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] (hR : SliceConst R φ) :
    IsIso ((adj (prY φ)).counit.app R) := by
  let G := (Sheaf.pushforward Ab0 (prY φ)).obj R
  let ε : ((pb (prY φ)).obj G).presheaf ⟶ R.presheaf := ((adj (prY φ)).counit.app R).hom
  have htri : ∀ (V : Opens (TopCat.of Y)) (r : R.presheaf.obj (op ((Opens.map (prY φ)).obj V))),
      ε.app (op ((Opens.map (prY φ)).obj V)) ((unitH (prY φ) G).app (op V) r) = r := by
    intro V r
    have h1 := (adj (prY φ)).right_triangle_components R
    have h2 := congrArg (fun z => z.hom.app (op V)) h1
    exact ConcreteCategory.congr_hom h2 r
  have hst : ∀ (z : Z) (V : Opens (TopCat.of Y)) (hV : prY φ z ∈ V) (r : R.presheaf.obj (op ((Opens.map (prY φ)).obj V))),
      (Presheaf.stalkFunctor Ab0 z).map ε (stp (prY φ) (unitH (prY φ) G) z (G.presheaf.germ V (prY φ z) hV r)) =
        R.presheaf.germ ((Opens.map (prY φ)).obj V) z hV r := by
    intro z V hV r
    refine (congrArg ((Presheaf.stalkFunctor Ab0 z).map ε) (st_germ (prY φ) G z V hV r)).trans ?_
    refine (Presheaf.stalkFunctor_map_germ_apply ((Opens.map (prY φ)).obj V) z hV ε _).trans ?_
    rw [htri]
  have hb : ∀ z : Z, Function.Bijective ((Presheaf.stalkFunctor Ab0 z).map ε) := by
    intro z
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨g, rfl⟩ := (st_bij (prY φ) G z).2 a
      obtain ⟨V, hV, r, rfl⟩ := G.presheaf.exists_germ_eq g
      have h1 : R.presheaf.germ ((Opens.map (prY φ)).obj V) z hV r = 0 := (hst z V hV r).symm.trans ha
      obtain ⟨V', i, hV', h2⟩ := ext_inj hR z V hV r 0 (by
        change (⟨_, _⟩ : E R) = ⟨_, _⟩
        congr 1
        rw [map_zero]
        exact h1)
      have h3 : G.presheaf.map i.op r = 0 := h2.trans (map_zero _)
      have h4 : G.presheaf.germ V (prY φ z) hV r = 0 := by
        rw [← G.presheaf.germ_res_apply i (prY φ z) hV', h3, map_zero]
      exact (congrArg _ h4).trans (map_zero _)
    · intro x
      obtain ⟨V, hV, r, hr⟩ := ext_surj hR z x
      exact ⟨_, (hst z V hV r).trans hr⟩
  haveI : ∀ z : Z, IsIso ((Presheaf.stalkFunctor Ab0 z).map ((adj (prY φ)).counit.app R).1) := fun z =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hb z)
  exact Presheaf.isIso_of_stalkFunctor_map_iso ((adj (prY φ)).counit.app R)

end counit

section locconst
variable {X : TopCat.{0}} (F : X.Sheaf Ab0) (S : Set X)

/-- local constancy on a subspace, in terms of germs -/
theorem loc_germs (h : IsLocallyConstantOn F S) (x₀ : X) (hx₀ : x₀ ∈ S) :
    ∃ (A : Type) (N : Opens X) (τ : ∀ x : X, F.presheaf.stalk x → A), x₀ ∈ N ∧
    (∀ x ∈ N, x ∈ S → Function.Bijective (τ x)) ∧
    ∀ (W : Opens X) (s : F.presheaf.obj (op W)) (x₁ : X) (h₁ : x₁ ∈ W), x₁ ∈ N → x₁ ∈ S →
      ∃ O : Set X, IsOpen O ∧ x₁ ∈ O ∧ ∀ x (hx : x ∈ W), x ∈ O → x ∈ N → x ∈ S →
        τ x (F.presheaf.germ W x hx s) = τ x₁ (F.presheaf.germ W x₁ h₁ s) := by
  obtain ⟨N, hN, M, ⟨θ⟩⟩ := h x₀ hx₀
  let i := inclusionOf (S ∩ N)
  let c := toPoint (TopCat.of (S ∩ N : Set X))
  let A : Type := M.presheaf.stalk (PUnit.unit : TopCat.of PUnit.{1})
  let θ' : ((pb i).obj F).presheaf ⟶ ((pb c).obj M).presheaf := ((sheafToPresheaf _ _).mapIso θ).hom
  haveI : IsIso θ' := Iso.isIso_hom _
  let κ : ∀ x : TopCat.of (S ∩ N : Set X), A ≃ ((pb c).obj M).presheaf.stalk x := fun x =>
    Equiv.ofBijective (stp c (unitH c M) x) (st_bij c M x)
  let τ' : ∀ x : TopCat.of (S ∩ N : Set X), F.presheaf.stalk (i x) → A := fun x a =>
    (κ x).symm ((Presheaf.stalkFunctor Ab0 x).map θ' (stp i (unitH i F) x a))
  have hτ' : ∀ x, Function.Bijective (τ' x) := fun x =>
    (κ x).symm.bijective.comp ((stalk_bij θ' x).comp (st_bij i F x))
  classical
  refine ⟨A, N, fun x a => if hx : x ∈ S ∩ N then τ' ⟨x, hx⟩ a else (0 : M.presheaf.stalk (PUnit.unit : TopCat.of PUnit.{1})), hN, ?_, ?_⟩
  · intro x hx hxS
    simp only [show x ∈ S ∩ N from ⟨hxS, hx⟩, dif_pos]
    exact hτ' ⟨x, hxS, hx⟩
  · intro W s x₁ h₁ hx₁ hxS
    let y₁ : TopCat.of (S ∩ N : Set X) := ⟨x₁, hxS, hx₁⟩
    let s' : ((pb c).obj M).presheaf.obj (op ((Opens.map i).obj W)) := θ'.app _ ((unitH i F).app (op W) s)
    have hs' : ∀ (y : TopCat.of (S ∩ N : Set X)) (hy : i y ∈ W), (Presheaf.stalkFunctor Ab0 y).map θ' (stp i (unitH i F) y (F.presheaf.germ W (i y) hy s)) =
        ((pb c).obj M).presheaf.germ ((Opens.map i).obj W) y hy s' := by
      intro y hy
      refine (congrArg _ (st_germ i F y W hy s)).trans ?_
      exact Presheaf.stalkFunctor_map_germ_apply ((Opens.map i).obj W) y hy θ' _
    obtain ⟨m, hm⟩ := (κ y₁).surjective (((pb c).obj M).presheaf.germ ((Opens.map i).obj W) y₁ h₁ s')
    obtain ⟨V, hV, v, hv⟩ := M.presheaf.exists_germ_eq (x := c y₁) m
    have h2 : ((pb c).obj M).presheaf.germ ((Opens.map c).obj V) y₁ hV ((unitH c M).app (op V) v) =
        ((pb c).obj M).presheaf.germ ((Opens.map i).obj W) y₁ h₁ s' := by
      rw [← hm, ← hv]
      exact (st_germ c M y₁ V hV v).symm
    obtain ⟨O', hO', i1, i2, h3⟩ := ((pb c).obj M).presheaf.germ_eq y₁ _ _ _ _ h2
    obtain ⟨O, hO, hOO⟩ := isOpen_induced_iff.1 O'.isOpen
    have key : ∀ (y : TopCat.of (S ∩ N : Set X)) (hy : i y ∈ W), y ∈ O' → τ' y (F.presheaf.germ W (i y) hy s) = M.presheaf.germ V (PUnit.unit : TopCat.of PUnit.{1}) hV v := by
      intro y hy hyO
      change (κ y).symm _ = _
      refine (Equiv.symm_apply_eq (κ y)).2 ((hs' y hy).trans ?_)
      refine Eq.trans ?_ (st_germ c M y V hV v).symm
      rw [← ((pb c).obj M).presheaf.germ_res_apply i2 y hyO, ← h3, ((pb c).obj M).presheaf.germ_res_apply]
    refine ⟨O, hO, ?_, ?_⟩
    · have : y₁ ∈ Subtype.val ⁻¹' O := by rw [hOO]; exact hO'
      exact this
    · intro x hx hxO hxN hxS'
      have hxO' : (⟨x, hxS', hxN⟩ : TopCat.of (S ∩ N : Set X)) ∈ O' := by
        have : (⟨x, hxS', hxN⟩ : (S ∩ N : Set X)) ∈ Subtype.val ⁻¹' O := hxO
        rw [hOO] at this
        exact this
      simp only [show x ∈ S ∩ N from ⟨hxS', hxN⟩, show x₁ ∈ S ∩ N from ⟨hxS, hx₁⟩, dif_pos]
      exact (key ⟨x, hxS', hxN⟩ hx hxO').trans (key y₁ h₁ hO').symm

end locconst

section final
variable {X : TopCat.{0}} (F : X.Sheaf Ab0)

theorem slice_of_strata (D : Set X) {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B]
    (φ : TopCat.of D ≃ₜ Y × B) {I : Type} (S : I → Set X) (hS : ∀ x ∈ D, ∃ α, x ∈ S α)
    (hφ : ∀ α, ∃ Yα : Set Y, ∀ x : TopCat.of D, x.1 ∈ S α ↔ (φ x).1 ∈ Yα) (hF : ∀ α, IsLocallyConstantOn F (S α)) :
    SliceConst ((pb (inclusionOf D)).obj F) φ := by
  intro z₀
  obtain ⟨α, hα⟩ := hS z₀.1 z₀.2
  obtain ⟨Yα, hY⟩ := hφ α
  have hsl : ∀ z : TopCat.of D, (φ z).1 = (φ z₀).1 → z.1 ∈ S α := fun z hz => (hY z).2 (hz ▸ (hY z₀).1 hα)
  obtain ⟨A, N, τ, hN, hb, hl⟩ := loc_germs F (S α) (hF α) z₀.1 hα
  let j := inclusionOf D
  let κ : ∀ z : TopCat.of D, F.presheaf.stalk (j z) ≃ ((pb j).obj F).presheaf.stalk z := fun z =>
    Equiv.ofBijective (stp j (unitH j F) z) (st_bij j F z)
  refine ⟨A, (Opens.map j).obj N, fun z a => τ (j z) ((κ z).symm a), hN, ?_, ?_⟩
  · intro z hz hzs
    exact (hb _ hz (hsl z hzs)).comp (κ z).symm.bijective
  · intro W s z₁ h₁ hz₁ hzs
    obtain ⟨m, hm⟩ := (κ z₁).surjective (((pb j).obj F).presheaf.germ W z₁ h₁ s)
    obtain ⟨V, hV, v, rfl⟩ := F.presheaf.exists_germ_eq m
    obtain ⟨O', hO', i1, i2, h3⟩ := ((pb j).obj F).presheaf.germ_eq z₁ _ _ _ _ ((st_germ j F z₁ V hV v).symm.trans hm)
    obtain ⟨O, hO, hzO, h⟩ := hl V v _ hV hz₁ (hsl z₁ hzs)
    have key : ∀ (z : TopCat.of D) (hz : z ∈ W) (hzO : z ∈ O'), (κ z).symm (((pb j).obj F).presheaf.germ W z hz s) = F.presheaf.germ V (j z) (i1.le hzO) v := by
      intro z hz hzO
      rw [Equiv.symm_apply_eq]
      refine Eq.trans ?_ (st_germ j F z V (i1.le hzO) v).symm
      rw [← ((pb j).obj F).presheaf.germ_res_apply i2 z hzO, ← h3, ((pb j).obj F).presheaf.germ_res_apply]
    refine ⟨O' ∩ j ⁻¹' O, O'.isOpen.inter (hO.preimage j.hom.continuous), ⟨hO', hzO⟩, ?_⟩
    intro z hz hzO hzN hzs'
    dsimp only
    rw [key z hz hzO.1, key z₁ h₁ hO']
    exact h _ _ hzO.2 hzN (hsl z hzs')

theorem pullback_comp_iso {T T' T'' : TopCat.{0}} (a : T ⟶ T') (b : T' ⟶ T'') (G : T''.Sheaf Ab0) :
    Nonempty ((pb (a ≫ b)).obj G ≅ (pb a).obj ((pb b).obj G)) :=
  ⟨(Adjunction.leftAdjointUniq (adj (a ≫ b)) ((adj b).comp (adj a))).app G⟩

theorem ball_triv (f : X → ℂ) (U : Set ℂ) (Y : Type) [TopologicalSpace Y]
    (φ : (f ⁻¹' U : Set X) ≃ₜ Y × U) (hφ : ∀ x, ((φ x).2 : ℂ) = f x.1) (B : Set ℂ) (hB : B ⊆ U) :
    ∃ ψ : (f ⁻¹' B : Set X) ≃ₜ Y × B, (∀ x, ((ψ x).2 : ℂ) = f x.1) ∧ ∀ x, (ψ x).1 = (φ ⟨x.1, hB x.2⟩).1 := by
  have h1 : ∀ (y : Y) (b : B), f (φ.symm (y, ⟨b.1, hB b.2⟩)).1 = b := fun y b => by rw [← hφ]; simp
  refine ⟨{ toFun := fun x => ((φ ⟨x.1, hB x.2⟩).1, ⟨f x.1, x.2⟩)
            invFun := fun q => ⟨(φ.symm (q.1, ⟨q.2.1, hB q.2.2⟩)).1, by
              change f _ ∈ B
              rw [h1]; exact q.2.2⟩
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun _ => rfl, fun _ => rfl⟩
  · intro x
    apply Subtype.ext
    have : ((φ ⟨x.1, hB x.2⟩).1, (⟨f x.1, hB x.2⟩ : U)) = φ ⟨x.1, hB x.2⟩ := Prod.ext rfl (Subtype.ext (hφ ⟨x.1, hB x.2⟩).symm)
    simp only [this, Homeomorph.symm_apply_apply]
  · intro q
    refine Prod.ext ?_ (Subtype.ext (h1 _ _))
    simp
  · refine Continuous.prodMk ?_ ?_
    · exact continuous_fst.comp (φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
    · have : ∀ x : (f ⁻¹' B : Set X), f x.1 = (φ ⟨x.1, hB x.2⟩).2.1 := fun x => (hφ ⟨x.1, hB x.2⟩).symm
      refine Continuous.subtype_mk ?_ _
      simp only [this]
      exact continuous_subtype_val.comp (continuous_snd.comp (φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)))
  · refine Continuous.subtype_mk (continuous_subtype_val.comp (φ.symm.continuous.comp ?_)) _
    exact continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)

theorem finish {D : Set X} {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (φ : TopCat.of D ≃ₜ Y × B) (h : SliceConst ((pb (inclusionOf D)).obj F) φ) :
    ∃ G : (TopCat.of Y).Sheaf Ab0, Nonempty ((pb (inclusionOf D)).obj F ≅
      (pb (TopCat.ofHom ⟨φ, φ.continuous⟩ : TopCat.of D ⟶ TopCat.of (Y × B))).obj
        ((pb (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ : TopCat.of (Y × B) ⟶ TopCat.of Y)).obj G)) := by
  haveI := counit_iso h
  obtain ⟨e⟩ := pullback_comp_iso (TopCat.ofHom ⟨φ, φ.continuous⟩ : TopCat.of D ⟶ TopCat.of (Y × B))
    (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ : TopCat.of (Y × B) ⟶ TopCat.of Y)
    ((TopCat.Sheaf.pushforward Ab0 (prY φ)).obj ((pb (inclusionOf D)).obj F))
  exact ⟨_, ⟨(asIso ((adj (prY φ)).counit.app ((pb (inclusionOf D)).obj F))).symm ≪≫ e⟩⟩

end final

end Aux498861

open Aux498861 in
theorem OMA.solution : type_of% @OMA.S_mo_498861.main := by
  intro X f I S hS hT K hK t ht
  obtain ⟨U, hU, htU, hUD, Y, _, φ, hφ, hφS⟩ := hT t ht
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU t htU
  obtain ⟨ψ, h1, h2⟩ := ball_triv f U Y φ hφ (Metric.ball t ε) hb
  have hψS : ∀ α, ∃ Yα : Set Y, ∀ x, x.1 ∈ S α ↔ (ψ x).1 ∈ Yα := by
    intro α
    obtain ⟨Yα, h⟩ := hφS α
    exact ⟨Yα, fun x => by rw [h2]; exact h ⟨x.1, hb x.2⟩⟩
  refine ⟨Metric.ball t ε, Metric.isOpen_ball, Metric.mem_ball_self hε, hb.trans hUD, Y, _, ψ, h1, hψS, fun i => ?_⟩
  haveI : ContractibleSpace (Metric.ball t ε) := (convex_ball t ε).contractibleSpace ⟨t, Metric.mem_ball_self hε⟩
  haveI : LocallyPathConnectedSpace (Metric.ball t ε) := Metric.isOpen_ball.locallyPathConnectedSpace
  have hsl := slice_of_strata (K.homology i) (f ⁻¹' Metric.ball t ε) ψ S (fun x hx => hS x (hUD (hb hx))) hψS (hK i)
  exact finish (K.homology i) ψ hsl
