import OMAStatements.S_mo_459691

/-!
Source: https://mathoverflow.net/questions/459691
Credit: @Kay0k1

An exact functor commutes with homology of short complexes; the compatibilities give a natural
isomorphism between the image of the complex and the complex of the image.
-/

namespace OMA.P_mo_459691

open CategoryTheory CategoryTheory.Limits OMA.S_mo_459691

variable {A B : Type 1} [Category.{0} A] [Abelian A] [Category.{0} B] [Abelian B]
  (D : BGlue A) (E : BGlue B) (T : A ⥤ B) [T.Additive]

/-- The middle comparison. -/
noncomputable def mid (x : D.Xi ⋙ T ≅ T ⋙ E.Xi) (F : A) :
    T.obj (D.Xi.obj F ⊞ F) ≅ E.Xi.obj (T.obj F) ⊞ T.obj F where
  hom := biprod.lift (T.map biprod.fst ≫ x.hom.app F) (T.map biprod.snd)
  inv := biprod.desc (x.inv.app F ≫ T.map biprod.inl) (T.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, Category.assoc, Iso.hom_inv_id_app_assoc, ← T.map_comp, ← T.map_comp,
      ← T.map_add, biprod.total, T.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [← T.map_comp_assoc, ← T.map_comp]

lemma hom_square {S₁ S₂ S₃ S₄ : ShortComplex B} (a : S₁ ⟶ S₂) (b : S₂ ⟶ S₃) (c : S₁ ⟶ S₄)
    (d : S₄ ⟶ S₃) (h : a ≫ b = c ≫ d) :
    ShortComplex.homologyMap a ≫ ShortComplex.homologyMap b =
      ShortComplex.homologyMap c ≫ ShortComplex.homologyMap d := by
  rw [← ShortComplex.homologyMap_comp, h, ShortComplex.homologyMap_comp]

lemma mid_nat (x : D.Xi ⋙ T ≅ T ⋙ E.Xi) {F G : A} (f : F ⟶ G) :
    T.map (biprod.map (D.Xi.map f) f) ≫
        biprod.lift (T.map biprod.fst ≫ x.hom.app G) (T.map biprod.snd) =
      biprod.lift (T.map biprod.fst ≫ x.hom.app F) (T.map biprod.snd) ≫
        biprod.map (E.Xi.map (T.map f)) (T.map f) := by
  have this : T.map (D.Xi.map f) ≫ x.hom.app G = x.hom.app F ≫ E.Xi.map (T.map f) :=
    x.hom.naturality f
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst,
      biprod.lift_fst_assoc, ← T.map_comp_assoc, biprod.map_fst, T.map_comp,
      Category.assoc, Category.assoc, this]
  · calc _ = T.map (biprod.map (D.Xi.map f) f ≫ biprod.snd) := by
          rw [Category.assoc, biprod.lift_snd, T.map_comp]
      _ = T.map biprod.snd ≫ T.map f := by rw [biprod.map_snd, T.map_comp]
      _ = _ := by
          rw [Category.assoc]
          erw [biprod.map_snd, biprod.lift_snd_assoc]

/-- Adding a zero object changes nothing. -/
noncomputable def sndIso {X Y : B} (h : IsZero X) : X ⊞ Y ≅ Y where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext
    · exact h.eq_of_tgt _ _
    · simp

variable (s : D.Js ⋙ T ≅ T ⋙ E.Js) (x : D.Xi ⋙ T ≅ T ⋙ E.Xi) (t : D.Jt ⋙ T ≅ T ⋙ E.Jt)
  (ha : ∀ F, T.map (D.a.app F) ≫ x.hom.app F = s.hom.app F ≫ E.a.app (T.obj F))
  (hb : ∀ F, T.map (D.b.app F) = s.hom.app F ≫ E.b.app (T.obj F))
  (hc : ∀ F, T.map (D.c.app F) ≫ t.hom.app F = x.hom.app F ≫ E.c.app (T.obj F))
  (he : ∀ F, T.map (D.e.app F) ≫ t.hom.app F = E.e.app (T.obj F))

/-- The comparison of complexes. -/
noncomputable def cmp : D.cplx ⋙ T.mapShortComplex ≅ T ⋙ E.cplx :=
  NatIso.ofComponents (fun F => ShortComplex.isoMk (s.app F) (mid D E T x F) (t.app F)
    (by
      change s.hom.app F ≫ biprod.lift (E.a.app _) (E.b.app _) =
        T.map (biprod.lift (D.a.app F) (D.b.app F)) ≫
          biprod.lift (T.map biprod.fst ≫ x.hom.app F) (T.map biprod.snd)
      apply biprod.hom_ext
      · simp [← T.map_comp_assoc, ha]
      · simp [← T.map_comp, hb])
    (by
      change biprod.lift (T.map biprod.fst ≫ x.hom.app F) (T.map biprod.snd) ≫
          biprod.desc (E.c.app _) (-E.e.app _) =
        T.map (biprod.desc (D.c.app F) (-D.e.app F)) ≫ t.hom.app F
      rw [biprod.lift_desc, Category.assoc, ← hc, ← he, biprod.desc_eq, T.map_add,
        Preadditive.add_comp]
      simp))
    (by
      intro F G f
      ext
      · exact s.hom.naturality f
      · exact mid_nat D E T x f
      · exact t.hom.naturality f)

lemma mapCyclesIso_inv_i (S : ShortComplex A) [T.PreservesLeftHomologyOf S] :
    (S.mapCyclesIso T).inv ≫ (S.map T).iCycles = T.map S.iCycles :=
  (Iso.inv_comp_eq _).2 (S.mapCyclesIso_hom_iCycles T).symm

lemma pi_compat (S : ShortComplex A) [T.PreservesLeftHomologyOf S] :
    T.map S.homologyπ ≫ (S.mapHomologyIso T).inv =
      (S.mapCyclesIso T).inv ≫ (S.map T).homologyπ := by
  let h := S.leftHomologyData
  have e1 : (S.mapHomologyIso T).inv = T.map h.homologyIso.hom ≫ (h.map T).homologyIso.inv :=
    congrArg Iso.inv (h.mapHomologyIso_eq T)
  have e2 : (S.mapCyclesIso T).inv = T.map h.cyclesIso.hom ≫ (h.map T).cyclesIso.inv :=
    congrArg Iso.inv (h.mapCyclesIso_eq T)
  have e3 : T.map S.homologyπ ≫ T.map h.homologyIso.hom = T.map h.cyclesIso.hom ≫ T.map h.π := by
    rw [← T.map_comp, ← T.map_comp, h.homologyπ_comp_homologyIso_hom]
  have e4 : T.map h.π ≫ (h.map T).homologyIso.inv = (h.map T).cyclesIso.inv ≫ (S.map T).homologyπ :=
    (h.map T).π_comp_homologyIso_inv
  rw [e1, e2]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (h.map T).homologyIso.inv) e3).trans
    ((Category.assoc _ _ _).trans ((congrArg (T.map h.cyclesIso.hom ≫ ·) e4).trans
      (Category.assoc _ _ _).symm)))

variable {S : ShortComplex A} [T.PreservesLeftHomologyOf S] {S' : ShortComplex B}
  (φ : S.map T ⟶ S')

lemma cyc_i : ((S.mapCyclesIso T).inv ≫ ShortComplex.cyclesMap φ) ≫ S'.iCycles =
    T.map S.iCycles ≫ φ.τ₂ :=
  (Category.assoc _ _ _).trans ((congrArg ((S.mapCyclesIso T).inv ≫ ·)
    (ShortComplex.cyclesMap_i φ)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ φ.τ₂) (mapCyclesIso_inv_i T S))))

lemma hom_pi : T.map S.homologyπ ≫ (S.mapHomologyIso T).inv ≫ ShortComplex.homologyMap φ =
    ((S.mapCyclesIso T).inv ≫ ShortComplex.cyclesMap φ) ≫ S'.homologyπ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ShortComplex.homologyMap φ)
    (pi_compat T S)).trans ((Category.assoc _ _ _).trans ((congrArg ((S.mapCyclesIso T).inv ≫ ·)
      (ShortComplex.homologyπ_naturality φ)).trans (Category.assoc _ _ _).symm)))

end OMA.P_mo_459691

open CategoryTheory CategoryTheory.Limits OMA.S_mo_459691 OMA.P_mo_459691 in
theorem OMA.solution : type_of% @OMA.S_mo_459691.main := by
  intro A B _ _ _ _ D E T _ _ _
  constructor
  · intro s x t ha hb hc he
    let κ := cmp D E T s x t ha hb hc he
    let θ : D.Phi ⋙ T ≅ T ⋙ E.Phi := NatIso.ofComponents
      (fun F => ((D.cplx.obj F).mapHomologyIso T).symm ≪≫
        (ShortComplex.homologyFunctor B).mapIso (κ.app F))
      (by
        intro F G f
        have h1 := ShortComplex.mapHomologyIso_inv_naturality (D.cplx.map f) T
        have h2 : T.mapShortComplex.map (D.cplx.map f) ≫ κ.hom.app G =
          κ.hom.app F ≫ E.cplx.map (T.map f) := κ.hom.naturality f
        change T.map (ShortComplex.homologyMap (D.cplx.map f)) ≫
            ((D.cplx.obj G).mapHomologyIso T).inv ≫ ShortComplex.homologyMap (κ.hom.app G) =
          (((D.cplx.obj F).mapHomologyIso T).inv ≫ ShortComplex.homologyMap (κ.hom.app F)) ≫
            ShortComplex.homologyMap (E.cplx.map (T.map f))
        refine (Category.assoc _ _ _).symm.trans ((congrArg
          (fun z => z ≫ ShortComplex.homologyMap (κ.hom.app G)) h1).trans ?_)
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine congrArg (fun z => ((D.cplx.obj F).mapHomologyIso T).inv ≫ z) ?_
        exact hom_square _ _ _ _ h2)
    refine ⟨θ, ?_, ?_⟩
    · intro F
      exact ⟨((D.cplx.obj F).mapCyclesIso T).inv ≫ ShortComplex.cyclesMap (κ.hom.app F),
        cyc_i T (κ.hom.app F), hom_pi T (κ.hom.app F)⟩
    · intro θ' h'
      ext F
      obtain ⟨z, hz, hz'⟩ := h' F
      have hw : z = ((D.cplx.obj F).mapCyclesIso T).inv ≫ ShortComplex.cyclesMap (κ.hom.app F) := by
        rw [← cancel_mono (E.cplx.obj (T.obj F)).iCycles, hz]
        exact (cyc_i T (κ.hom.app F)).symm
      refine (cancel_epi (T.map (D.cplx.obj F).homologyπ)).1 ?_
      exact hz'.trans ((congrArg (· ≫ (E.cplx.obj (T.obj F)).homologyπ) hw).trans
        (hom_pi T (κ.hom.app F)).symm)
  · intro X hs hx ht
    have hf : (E.cplx.obj (T.obj X)).f = 0 := hs.eq_of_src _ _
    have hg : (E.cplx.obj (T.obj X)).g = 0 := ht.eq_of_tgt _ _
    have i1 := (E.cplx.obj (T.obj X)).isIso_homologyπ hf
    have i2 := (E.cplx.obj (T.obj X)).isIso_iCycles hg
    have r : E.Phi.obj (T.obj X) ≅ T.obj X :=
      (asIso (E.cplx.obj (T.obj X)).homologyπ).symm ≪≫
        asIso (E.cplx.obj (T.obj X)).iCycles ≪≫
        sndIso hx
    refine ⟨⟨r⟩, fun h0 hn ⟨i⟩ => hn (h0.of_iso (i ≪≫ r).symm)⟩
