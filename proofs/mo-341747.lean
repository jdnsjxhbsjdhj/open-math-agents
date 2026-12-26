import OMAStatements.S_mo_341747

open CategoryTheory Pretriangulated DirectSum ZeroObject OMA.S_mo_341747

universe v u

section
variable {D : Type u} [Category.{v} D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

lemma cls_tri (T : Triangle D) (hT : T ∈ distTriang D) : cls T.obj₂ = cls T.obj₁ + cls T.obj₃ := by
  have h : Finsupp.single T.obj₂ (1 : ℤ) - Finsupp.single T.obj₁ 1 - Finsupp.single T.obj₃ 1 ∈ k0Rel D :=
    AddSubgroup.subset_closure ⟨T, hT, rfl⟩
  have h2 : (QuotientAddGroup.mk (Finsupp.single T.obj₂ (1 : ℤ) - Finsupp.single T.obj₁ 1 -
      Finsupp.single T.obj₃ 1) : K₀ D) = 0 := (QuotientAddGroup.eq_zero_iff _).2 h
  have h3 : cls T.obj₂ - cls T.obj₁ - cls T.obj₃ = 0 := h2
  rw [sub_sub, sub_eq_zero] at h3
  exact h3

lemma cls_iso {A B : D} (e : A ≅ B) : cls A = cls B := by
  have h1 := cls_tri _ (contractible_distinguished A)
  have h2 := cls_tri (Triangle.mk e.hom (0 : B ⟶ (0 : D)) 0) (isomorphic_distinguished _
    (contractible_distinguished A) _ (Triangle.isoMk _ _ (Iso.refl A) e.symm (Iso.refl (0 : D))
      (show e.hom ≫ e.inv = 𝟙 A ≫ 𝟙 A by simp)
      (show (0 : B ⟶ (0 : D)) ≫ 𝟙 (0 : D) = e.inv ≫ (0 : A ⟶ (0 : D)) by simp)
      (show (0 : (0 : D) ⟶ A⟦(1 : ℤ)⟧) ≫ (𝟙 A)⟦(1 : ℤ)⟧' = 𝟙 (0 : D) ≫ 0 by simp)))
  have h1' : cls A = cls A + cls (0 : D) := h1
  have h2' : cls B = cls A + cls (0 : D) := h2
  rw [h2', ← h1']

lemma k0_lift {G : Type*} [AddCommGroup G] (φ : D → G)
    (h : ∀ T ∈ distTriang D, φ T.obj₂ = φ T.obj₁ + φ T.obj₃) : ∃ f : K₀ D →+ G, ∀ E, f (cls E) = φ E := by
  let f₀ : (D →₀ ℤ) →+ G := Finsupp.liftAddHom fun E => (zmultiplesHom G) (φ E)
  have hf₀ : ∀ E, f₀ (Finsupp.single E 1) = φ E := by
    intro E
    simp [f₀]
  refine ⟨QuotientAddGroup.lift (k0Rel D) f₀ ?_, fun E => hf₀ E⟩
  intro x hx
  have : k0Rel D ≤ f₀.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨T, hT, rfl⟩
    show f₀ _ = 0
    rw [map_sub, map_sub, hf₀, hf₀, hf₀, h T hT]
    abel
  exact this hx

lemma k0_ext {G : Type*} [AddCommGroup G] (f g : K₀ D →+ G) (h : ∀ E, f (cls E) = g (cls E)) :
    f = g := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply Finsupp.addHom_ext'
  intro E
  apply AddMonoidHom.ext_int
  exact h E

variable [Linear ℂ D]

lemma tr_cyc {A B : D} (f : A ⟶ B) (g : B ⟶ A) : tr (f ≫ g) = tr (g ≫ f) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl ⟨A, B, f, g, rfl⟩))

lemma tr_tri (T : Triangle D) (hT : T ∈ distTriang D) :
    tr (𝟙 T.obj₂) = tr (𝟙 T.obj₁) + tr (𝟙 T.obj₃) := by
  classical
  have h : (Submodule.Quotient.mk (lof ℂ D (fun E => (E ⟶ E)) T.obj₂ (𝟙 _) -
        lof ℂ D (fun E => (E ⟶ E)) T.obj₁ (𝟙 _) - lof ℂ D (fun E => (E ⟶ E)) T.obj₃ (𝟙 _)) : Tr D) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ⟨T, hT, by congr!⟩))
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, sub_sub, sub_eq_zero] at h
  unfold tr
  convert h

lemma tr_conj {A B : D} (e : A ≅ B) (f : B ⟶ B) : tr (e.hom ≫ f ≫ e.inv) = tr f := by
  rw [tr_cyc, Category.assoc, e.inv_hom_id, Category.comp_id]

lemma tr_id_iso {A B : D} (e : A ≅ B) : tr (𝟙 A) = tr (𝟙 B) := by
  rw [← tr_conj e (𝟙 B), Category.id_comp, e.hom_inv_id]

lemma tr_lift {V : Type*} [AddCommGroup V] [Module ℂ V] (t : ∀ E : D, (E ⟶ E) →ₗ[ℂ] V)
    (h1 : ∀ (A B : D) (f : A ⟶ B) (g : B ⟶ A), t A (f ≫ g) = t B (g ≫ f))
    (h2 : ∀ T ∈ distTriang D, t T.obj₂ (𝟙 _) = t T.obj₁ (𝟙 _) + t T.obj₃ (𝟙 _)) :
    ∃ f : Tr D →ₗ[ℂ] V, ∀ (E : D) (g : E ⟶ E), f (tr g) = t E g := by
  classical
  let f₀ : (⨁ E : D, (E ⟶ E)) →ₗ[ℂ] V := DirectSum.toModule ℂ D V t
  have hf₀ : ∀ (E : D) (g : E ⟶ E), f₀ (lof ℂ D (fun E => (E ⟶ E)) E g) = t E g :=
    fun E g => DirectSum.toModule_lof (M := fun E : D => (E ⟶ E)) (φ := t) ℂ E g
  have key : trRel D ≤ LinearMap.ker f₀ := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨A, B, f, g, hx⟩ | ⟨T, hT, hx⟩)
    · have : x = lof ℂ D (fun E => (E ⟶ E)) A (f ≫ g) - lof ℂ D (fun E => (E ⟶ E)) B (g ≫ f) := by
        rw [hx]
      show f₀ x = 0
      rw [this, map_sub, hf₀, hf₀, h1, sub_self]
    · have : x = lof ℂ D (fun E => (E ⟶ E)) T.obj₂ (𝟙 _) -
        lof ℂ D (fun E => (E ⟶ E)) T.obj₁ (𝟙 _) - lof ℂ D (fun E => (E ⟶ E)) T.obj₃ (𝟙 _) := by
        rw [hx]
      show f₀ x = 0
      rw [this, map_sub, map_sub, hf₀, hf₀, hf₀, h2 T hT]
      abel
  refine ⟨(trRel D).liftQ f₀ key, fun E g => ?_⟩
  have e : tr g = Submodule.Quotient.mk (lof ℂ D (fun E => (E ⟶ E)) E g) := by unfold tr; congr!
  rw [e]
  exact hf₀ E g

lemma tr_ext {V : Type*} [AddCommGroup V] [Module ℂ V] (f g : Tr D →ₗ[ℂ] V)
    (h : ∀ (E : D) (x : E ⟶ E), f (tr x) = g (tr x)) : f = g := by
  classical
  apply Submodule.linearMap_qext
  apply DirectSum.linearMap_ext
  intro E
  ext x
  have e : tr x = Submodule.Quotient.mk (lof ℂ D (fun E => (E ⟶ E)) E x) := by unfold tr; congr!
  have := h E x
  rw [e] at this
  exact this

lemma chern_exists : ∃! ch : K₀ D →+ Tr D, IsChern ch := by
  obtain ⟨ch, h⟩ := k0_lift (fun E : D => tr (𝟙 E)) tr_tri
  exact ⟨ch, h, fun ch' h' => k0_ext _ _ fun E => (h' E).trans (h E).symm⟩
end

section
variable {D D' : Type u} [Category.{v} D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [Category.{v} D'] [Preadditive D'] [Limits.HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] [F.Additive]

omit [F.Additive] in
/-- Distinguished triangles lift along a triangulated equivalence. -/
lemma lift_tri [F.IsEquivalence] (T : Triangle D') (hT : T ∈ distTriang D') :
    ∃ T₀ ∈ distTriang D, Nonempty (F.obj T₀.obj₁ ≅ T.obj₁) ∧ Nonempty (F.obj T₀.obj₂ ≅ T.obj₂) ∧
      Nonempty (F.obj T₀.obj₃ ≅ T.obj₃) := by
  let a := F.objObjPreimageIso T.obj₁
  let b := F.objObjPreimageIso T.obj₂
  let f := F.preimage (a.hom ≫ T.mor₁ ≫ b.inv)
  obtain ⟨Z, g, h, mem⟩ := distinguished_cocone_triangle f
  have mem' := F.map_distinguished _ mem
  let e := isoTriangleOfIso₁₂ _ _ mem' hT a b (by
    show F.map f ≫ b.hom = a.hom ≫ T.mor₁
    simp [f])
  exact ⟨_, mem, ⟨a⟩, ⟨b⟩, ⟨Triangle.π₃.mapIso e⟩⟩

lemma k0_bij [F.IsEquivalence] (F₀ : K₀ D →+ K₀ D') (h : ∀ E, F₀ (cls E) = cls (F.obj E)) :
    Function.Bijective F₀ := by
  obtain ⟨G, hG⟩ := k0_lift (fun E' : D' => cls (F.objPreimage E')) (by
    intro T hT
    obtain ⟨T₀, h₀, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := lift_tri F T hT
    have key : ∀ {X : D} {Y : D'} (_ : F.obj X ≅ Y), cls (F.objPreimage Y) = cls X := fun {X Y} e =>
      cls_iso (F.preimageIso (F.objObjPreimageIso Y ≪≫ e.symm))
    show cls _ = cls _ + cls _
    rw [key a, key b, key c]
    exact cls_tri T₀ h₀)
  have h1 : G.comp F₀ = AddMonoidHom.id _ := k0_ext _ _ fun E => by
    show G (F₀ (cls E)) = cls E
    rw [h, hG]
    exact cls_iso (F.preimageIso (F.objObjPreimageIso _))
  have h2 : F₀.comp G = AddMonoidHom.id _ := k0_ext _ _ fun E => by
    show F₀ (G (cls E)) = cls E
    rw [hG, h]
    exact cls_iso (F.objObjPreimageIso _)
  exact ⟨Function.LeftInverse.injective (DFunLike.congr_fun h1),
    Function.RightInverse.surjective (DFunLike.congr_fun h2)⟩

variable [Linear ℂ D] [Linear ℂ D'] [F.Linear ℂ]

lemma tr_bij [F.IsEquivalence] (FT : Tr D →ₗ[ℂ] Tr D')
    (h : ∀ (E : D) (f : E ⟶ E), FT (tr f) = tr (F.map f)) : Function.Bijective FT := by
  let i : ∀ E' : D', F.obj (F.objPreimage E') ≅ E' := fun E' => F.objObjPreimageIso E'
  let s : ∀ E' : D', (E' ⟶ E') → (F.objPreimage E' ⟶ F.objPreimage E') := fun E' f =>
    F.preimage ((i E').hom ≫ f ≫ (i E').inv)
  have hs : ∀ E' f, F.map (s E' f) = (i E').hom ≫ f ≫ (i E').inv := fun E' f => F.map_preimage _
  let t₀ : ∀ E' : D', (E' ⟶ E') →ₗ[ℂ] (F.objPreimage E' ⟶ F.objPreimage E') := fun E' =>
    { toFun := s E'
      map_add' := fun x y => F.map_injective (by rw [F.map_add, hs, hs, hs]; simp)
      map_smul' := fun r x => F.map_injective (by
        rw [RingHom.id_apply, F.map_smul, hs, hs]; simp) }
  have trl : ∀ E : D, ∃ l : (E ⟶ E) →ₗ[ℂ] Tr D, ∀ f, l f = tr f := by
    classical
    intro E
    exact ⟨(Submodule.mkQ _).comp (lof ℂ D (fun E => (E ⟶ E)) E), fun f => by
      unfold tr
      show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr!⟩
  choose l hl using trl
  obtain ⟨G, hG⟩ := tr_lift (fun E' : D' => (l (F.objPreimage E')).comp (t₀ E')) (by
      intro A B f g
      show l _ (s A (f ≫ g)) = l _ (s B (g ≫ f))
      rw [hl, hl]
      let f' := F.preimage ((i A).hom ≫ f ≫ (i B).inv)
      let g' := F.preimage ((i B).hom ≫ g ≫ (i A).inv)
      have e1 : s A (f ≫ g) = f' ≫ g' := F.map_injective (by rw [hs, F.map_comp]; simp [f', g'])
      have e2 : s B (g ≫ f) = g' ≫ f' := F.map_injective (by rw [hs, F.map_comp]; simp [f', g'])
      rw [e1, e2, tr_cyc]) (by
      intro T hT
      obtain ⟨T₀, h₀, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := lift_tri F T hT
      have key : ∀ {X : D} {Y : D'} (_ : F.obj X ≅ Y), l _ (s Y (𝟙 Y)) = tr (𝟙 X) := fun {X Y} e => by
        have : s Y (𝟙 Y) = 𝟙 _ := F.map_injective (by rw [hs, F.map_id]; simp)
        rw [this, hl]
        exact tr_id_iso (F.preimageIso (F.objObjPreimageIso Y ≪≫ e.symm))
      show l _ (s _ _) = l _ (s _ _) + l _ (s _ _)
      rw [key a, key b, key c]
      exact tr_tri T₀ h₀)
  have hG' : ∀ (E' : D') f, G (tr f) = tr (s E' f) := fun E' f => (hG E' f).trans (hl _ _)
  have h1 : G ∘ₗ FT = LinearMap.id := tr_ext _ _ fun E f => by
    show G (FT (tr f)) = tr f
    rw [h, hG']
    let j := F.preimageIso (i (F.obj E))
    have : s (F.obj E) (F.map f) = j.hom ≫ f ≫ j.inv := F.map_injective (by
      rw [hs, F.map_comp, F.map_comp]; simp [j])
    rw [this, tr_conj]
  have h2 : FT ∘ₗ G = LinearMap.id := tr_ext _ _ fun E f => by
    show FT (G (tr f)) = tr f
    rw [hG', h, hs, tr_conj]
  exact ⟨Function.LeftInverse.injective (LinearMap.congr_fun h1),
    Function.RightInverse.surjective (LinearMap.congr_fun h2)⟩
end

theorem OMA.solution : type_of% @OMA.S_mo_341747.main := by
  refine ⟨fun D _ _ _ _ _ _ _ => chern_exists, ?_⟩
  intro D D' _ _ _ _ _ _ _ _ _ _ _ _ _ _ F _ _ _ _
  obtain ⟨F₀, hF₀⟩ := k0_lift (fun E : D => cls (F.obj E)) fun T hT =>
    cls_tri _ (F.map_distinguished T hT)
  have trl : ∀ E : D', ∃ l : (E ⟶ E) →ₗ[ℂ] Tr D', ∀ f, l f = tr f := by
    classical
    intro E
    exact ⟨(Submodule.mkQ _).comp (lof ℂ D' (fun E => (E ⟶ E)) E), fun f => by
      unfold tr
      show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr!⟩
  choose l hl using trl
  obtain ⟨FT, hFT⟩ := tr_lift (fun E : D => (l (F.obj E)).comp (F.mapLinearMap ℂ)) (by
      intro A B f g
      show l _ (F.map (f ≫ g)) = l _ (F.map (g ≫ f))
      rw [hl, hl, F.map_comp, F.map_comp, tr_cyc]) (by
      intro T hT
      show l _ (F.map (𝟙 _)) = l _ (F.map (𝟙 _)) + l _ (F.map (𝟙 _))
      rw [hl, hl, hl, F.map_id, F.map_id, F.map_id]
      exact tr_tri _ (F.map_distinguished T hT))
  have hFT' : ∀ (E : D) (f : E ⟶ E), FT (tr f) = tr (F.map f) := fun E f => (hFT E f).trans (hl _ _)
  refine ⟨F₀, FT, hF₀, hFT', ?_, fun _ => ⟨k0_bij F F₀ hF₀, tr_bij F FT hFT'⟩, ?_⟩
  · intro ch ch' h h' x
    have : FT.toAddMonoidHom.comp ch = ch'.comp F₀ := k0_ext _ _ fun E => by
      show FT (ch (cls E)) = ch' (F₀ (cls E))
      rw [h, hF₀, h', hFT', F.map_id]
    exact DFunLike.congr_fun this x
  · intro HX HY _ _ _ _ P Q c rX rY Φ hP hQ hc hΦ _ hreal O q hO hO0
    have first : ∀ p, ¬ (Q q).comap (Φ : HX →ₗ[ℂ] HY) ≤ P p := by
      intro p hp
      let L := F.objPreimage O
      have e : Φ (rX (tr (𝟙 L))) = rY (tr (𝟙 O)) := by
        rw [hΦ, hFT', F.map_id, tr_id_iso (F.objObjPreimageIso O)]
      have h1 : rX (tr (𝟙 L)) ∈ P p := hp (by
        show Φ (rX (tr (𝟙 L))) ∈ Q q
        rw [e]; exact hO)
      have h2 : rX (tr (𝟙 L)) ∈ P (Fin.rev p) := by
        have := hc p _ h1
        rwa [hreal] at this
      have hne : p ≠ Fin.rev p := (by decide : ∀ p : Fin 4, p ≠ Fin.rev p) p
      have h3 := (hP.submodule_iSupIndep.pairwiseDisjoint hne).le_bot ⟨h1, h2⟩
      rw [Submodule.mem_bot] at h3
      rw [h3, map_zero] at e
      exact hO0 e.symm
    refine ⟨first, fun hall => ?_⟩
    by_cases hex : ∃ p, (P p).map (Φ : HX →ₗ[ℂ] HY) = Q q
    · obtain ⟨p, hp⟩ := hex
      apply first p
      rw [← hp, Submodule.comap_map_eq_of_injective Φ.injective]
    · have h1 : (⊤ : Submodule ℂ HY) ≤ ⨆ j, ⨆ (_ : j ≠ q), Q j := by
        have : (⊤ : Submodule ℂ HY) = (⨆ p, P p).map (Φ : HX →ₗ[ℂ] HY) := by
          rw [hP.submodule_iSup_eq_top, Submodule.map_top, LinearEquiv.range]
        rw [this, Submodule.map_iSup]
        refine iSup_le fun p => ?_
        obtain ⟨q', hq'⟩ := hall p
        rw [hq']
        exact le_iSup₂_of_le q' (fun h => hex ⟨p, by rw [hq', h]⟩) le_rfl
      have h2 := (hQ.submodule_iSupIndep q).le_bot ⟨hO, h1 trivial⟩
      exact hO0 ((Submodule.mem_bot ℂ).1 h2)
