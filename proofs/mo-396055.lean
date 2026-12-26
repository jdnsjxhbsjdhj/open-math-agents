import OMAStatements.S_mo_396055

open CategoryTheory TopCat TopologicalSpace Opposite OMA.S_mo_396055

section
variable {X Y : TopCat.{0}} (f : X ⟶ Y) (F : Y.Sheaf (Type))

lemma unit_hom :
    ((Sheaf.pullbackPushforwardAdjunction (Type) f).unit.app F).hom ≫
      (Presheaf.pushforward (Type) f).map ((Sheaf.pullbackIso (Type) f).hom.app F).hom =
    (Presheaf.pullbackPushforwardAdjunction (Type) f).unit.app F.obj ≫
      (Presheaf.pushforward (Type) f).map (toSheafify (Opens.grothendieckTopology X)
        ((Presheaf.pullback (Type) f).obj F.obj)) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (Sheaf.pullbackPushforwardAdjunction (Type) f)
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f) (Type)
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)) F
  have h' := congrArg (fun g => (sheafToPresheaf (Opens.grothendieckTopology Y) (Type)).map g) h
  refine h'.trans ?_
  have h2 := Adjunction.map_restrictFullyFaithful_unit_app
    (((Opens.map f).op.lanAdjunction (Type)).comp
      (sheafificationAdjunction (Opens.grothendieckTopology X) (Type)))
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology Y) (Type))
    (Functor.FullyFaithful.id _)
    (L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map f) (Type)
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))
    (R := (Opens.map f).sheafPushforwardContinuous (Type)
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))
    (Iso.refl _) (Iso.refl _) F
  refine Eq.trans h2 ?_
  rw [Adjunction.comp_unit_app]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.map_id, Category.comp_id]
  rfl

/-- The map on stalks induced by a morphism to a direct image. -/
noncomputable def th {F₁ : Y.Presheaf (Type)} {G : X.Presheaf (Type)}
    (α : F₁ ⟶ (Presheaf.pushforward (Type) f).obj G) (x : X) : F₁.stalk (f x) → G.stalk x :=
  fun s => Presheaf.stalkPushforward (Type) f G x ((Presheaf.stalkFunctor (Type) (f x)).map α s)

lemma th_germ {F₁ : Y.Presheaf (Type)} {G : X.Presheaf (Type)}
    (α : F₁ ⟶ (Presheaf.pushforward (Type) f).obj G) (x : X) (U : Opens Y) (hU : f x ∈ U)
    (s : F₁.obj (op U)) :
    th f α x (F₁.germ U (f x) hU s) = G.germ ((Opens.map f).obj U) x hU (α.app (op U) s) := by
  have h1 := Presheaf.stalkFunctor_map_germ_apply U (f x) hU α s
  have h2 := ConcreteCategory.congr_hom (Presheaf.stalkPushforward_germ (Type) f G U x hU) (α.app (op U) s)
  exact (congrArg (Presheaf.stalkPushforward (Type) f G x) h1).trans h2

lemma th_abs {F₁ : Y.Presheaf (Type)} {G₁ G₂ G₃ : X.Presheaf (Type)}
    (α : F₁ ⟶ (Presheaf.pushforward (Type) f).obj G₁)
    (β : F₁ ⟶ (Presheaf.pushforward (Type) f).obj G₂) (γ : G₂ ⟶ G₃) (ι : G₁ ⟶ G₃) (x : X)
    (hι : IsIso ι)
    (h : α ≫ (Presheaf.pushforward (Type) f).map ι = β ≫ (Presheaf.pushforward (Type) f).map γ)
    (hβ : Function.Bijective (th f β x)) (hγ : IsIso ((Presheaf.stalkFunctor (Type) x).map γ)) :
    Function.Bijective (th f α x) := by
  have bγ := (isIso_iff_bijective _).1 hγ
  have bι := (isIso_iff_bijective ((Presheaf.stalkFunctor (Type) x).map ι)).1
    ((Presheaf.stalkFunctor (Type) x).map_isIso ι)
  have key : (Presheaf.stalkFunctor (Type) x).map ι ∘ th f α x =
      (Presheaf.stalkFunctor (Type) x).map γ ∘ th f β x := by
    funext t
    obtain ⟨U, hU, s, rfl⟩ := Presheaf.exists_germ_eq F₁ t
    show (Presheaf.stalkFunctor (Type) x).map ι (th f α x _) =
      (Presheaf.stalkFunctor (Type) x).map γ (th f β x _)
    have e := ConcreteCategory.congr_hom (congrArg (fun g => g.app (op U)) h) s
    refine (congrArg _ (th_germ f α x U hU s)).trans
      (Eq.trans ?_ (congrArg _ (th_germ f β x U hU s)).symm)
    refine (Presheaf.stalkFunctor_map_germ_apply _ x hU ι _).trans
      (Eq.trans ?_ (Presheaf.stalkFunctor_map_germ_apply _ x hU γ _).symm)
    exact congrArg _ e
  exact (Function.Bijective.of_comp_iff' bι _).1 (key ▸ bγ.comp hβ)

/-- The comparison of stalks along a pullback. -/
noncomputable def theta (x : X) :
    F.presheaf.stalk (f x) → ((Sheaf.pullback (Type) f).obj F).presheaf.stalk x :=
  th f ((Sheaf.pullbackPushforwardAdjunction (Type) f).unit.app F).hom x

lemma theta_bij (x : X) : Function.Bijective (theta f F x) := by
  refine th_abs f _ ((Presheaf.pullbackPushforwardAdjunction (Type) f).unit.app F.obj)
    (toSheafify (Opens.grothendieckTopology X) ((Presheaf.pullback (Type) f).obj F.obj))
    ((Sheaf.pullbackIso (Type) f).hom.app F).hom x ?_ (unit_hom f F) ?_ ?_
  · exact ((sheafToPresheaf _ _).mapIso ((Sheaf.pullbackIso (Type) f).app F)).isIso_hom
  · exact (isIso_iff_bijective (Presheaf.stalkPullbackHom (Type) f F.obj x)).1
      (Presheaf.stalkPullbackIso (Type) f F.obj x).isIso_hom
  · exact Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (Type) _

lemma germ_pull (x : X) (s : Γ F) :
    ((Sheaf.pullback (Type) f).obj F).presheaf.germ ⊤ x trivial (pull f F s) =
      theta f F x (F.presheaf.germ ⊤ (f x) trivial s) :=
  (th_germ f _ x ⊤ trivial s).symm

lemma mem_differ_pull (s s' : Γ F) (x : X) :
    x ∈ differ _ (pull f F s) (pull f F s') ↔ f x ∈ differ F s s' := by
  show _ ≠ _ ↔ _ ≠ _
  rw [germ_pull, germ_pull, (theta_bij f F x).1.ne_iff]
end

lemma not_mem_cone {p : Pos ⟶ P} {D : Set P} {v : P} (hv : v ∉ cone p D) :
    ∃ W : Opens Def, i v ∈ W ∧ ∀ u : Pos, j u ∈ W → p u ∉ D := by
  have : ¬ i v ∈ closure (j '' (p ⁻¹' D)) := hv
  rw [mem_closure_iff] at this
  push Not at this
  obtain ⟨o, ho, hi, he⟩ := this
  refine ⟨⟨o, ho⟩, hi, fun u hu hD => ?_⟩
  have : j u ∈ o ∩ j '' (p ⁻¹' D) := ⟨hu, u, hD, rfl⟩
  rw [he] at this
  exact this

lemma differ_nu (p : Pos ⟶ P) (F : P.Sheaf (Type)) (s s' : Γ F) :
    differ ((ν p).obj F) (νΓ p F s) (νΓ p F s') = cone p (differ F s s') := by
  ext v
  refine (mem_differ_pull i _ _ _ v).trans ?_
  let F' := (Sheaf.pullback (Type) p).obj F
  let σ := pull p F s
  let σ' := pull p F s'
  constructor
  · intro h
    by_contra hv
    obtain ⟨W, hW, hWD⟩ := not_mem_cone hv
    apply h
    refine Presheaf.germ_ext _ W hW (homOfLE le_top) (homOfLE le_top) ?_
    refine Presheaf.section_ext F' ((Opens.map j).obj W) _ _ fun u hu => ?_
    have e1 := Presheaf.germ_res_apply F'.presheaf
      (homOfLE le_top : (Opens.map j).obj W ⟶ ⊤) u hu σ
    have e2 := Presheaf.germ_res_apply F'.presheaf
      (homOfLE le_top : (Opens.map j).obj W ⟶ ⊤) u hu σ'
    refine e1.trans (Eq.trans ?_ e2.symm)
    by_contra hne
    exact hWD u hu ((mem_differ_pull p F s s' u).1 hne)
  · intro hv h
    obtain ⟨W, hW, i1, i2, e⟩ := Presheaf.germ_eq _ _ _ _ _ _ h
    obtain ⟨q, hq, u, hu, rfl⟩ := mem_closure_iff.1 hv W W.isOpen hW
    refine (mem_differ_pull p F s s' u).2 hu ?_
    have e1 := Presheaf.germ_res_apply F'.presheaf
      (homOfLE le_top : (Opens.map j).obj W ⟶ ⊤) u hq σ
    have e2 := Presheaf.germ_res_apply F'.presheaf
      (homOfLE le_top : (Opens.map j).obj W ⟶ ⊤) u hq σ'
    refine e1.symm.trans (Eq.trans ?_ e2)
    exact congrArg (F'.presheaf.germ ((Opens.map j).obj W) u hq) e

lemma support_nu (p : Pos ⟶ P) (F : P.Sheaf (Type)) (D : Set P)
    (hD : ∀ x, x ∉ D → Subsingleton (F.presheaf.stalk x)) (v : P) (hv : v ∉ cone p D) :
    Subsingleton (((ν p).obj F).presheaf.stalk v) := by
  let F' := (Sheaf.pullback (Type) p).obj F
  let G := (Sheaf.pushforward (Type) j).obj F'
  have hG : Subsingleton (G.presheaf.stalk (i v)) := by
    obtain ⟨W, hW, hWD⟩ := not_mem_cone hv
    refine ⟨fun a b => ?_⟩
    obtain ⟨U, hU, a, rfl⟩ := Presheaf.exists_germ_eq G.presheaf a
    obtain ⟨V, hV, b, rfl⟩ := Presheaf.exists_germ_eq G.presheaf b
    refine Presheaf.germ_ext _ (U ⊓ V ⊓ W) ⟨⟨hU, hV⟩, hW⟩
      (homOfLE (inf_le_left.trans inf_le_left)) (homOfLE (inf_le_left.trans inf_le_right)) ?_
    refine Presheaf.section_ext F' ((Opens.map j).obj (U ⊓ V ⊓ W)) _ _ fun u hu => ?_
    have h1 := hD (p u) (hWD u hu.2)
    have h2 : Subsingleton (F'.presheaf.stalk u) :=
      (theta_bij p F u).2.subsingleton
    exact Subsingleton.elim _ _
  exact (theta_bij i G v).2.subsingleton

/-- The parabola tangent to the line x = 0. -/
def A : Set (ℝ × ℝ) := {q | q.1 = q.2 ^ 2}

lemma A_closed : IsClosed A := isClosed_eq (by fun_prop) (by fun_prop)

def a : TopCat.of A ⟶ P := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The constant sheaf with fibre Bool on the parabola. -/
noncomputable def F₀ : P.Sheaf (Type) :=
  (Sheaf.pushforward (Type) a).obj (sheafToTop (X := TopCat.of A) (TopCat.of Bool))

lemma F₀_supp (x : P) (hx : x ∉ A) : Subsingleton (F₀.presheaf.stalk x) := by
  refine ⟨fun s t => ?_⟩
  obtain ⟨U, hU, s, rfl⟩ := Presheaf.exists_germ_eq F₀.presheaf s
  obtain ⟨V, hV, t, rfl⟩ := Presheaf.exists_germ_eq F₀.presheaf t
  let W : Opens P := ⟨Aᶜ, A_closed.isOpen_compl⟩
  refine Presheaf.germ_ext _ (U ⊓ V ⊓ W) ⟨⟨hU, hV⟩, hx⟩
      (homOfLE (inf_le_left.trans inf_le_left)) (homOfLE (inf_le_left.trans inf_le_right)) ?_
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  rintro ⟨u, hu⟩
  exact absurd u.2 hu.2

noncomputable def cst (b : Bool) : Γ F₀ := TopCat.ofHom (ContinuousMap.const _ b)

lemma cst_differ : differ F₀ (cst true) (cst false) = A := by
  ext x
  constructor
  · intro h
    by_contra hx
    have := F₀_supp x hx
    exact h (Subsingleton.elim _ _)
  · intro hx h
    obtain ⟨W, hW, i1, i2, e⟩ := Presheaf.germ_eq _ _ _ _ _ _ h
    have := ConcreteCategory.congr_hom e ⟨⟨x, hx⟩, hW⟩
    exact Bool.noConfusion this

theorem OMA.solution : type_of% @OMA.S_mo_396055.main := by
  refine ⟨differ_nu, F₀, ⟨fun e => ?_⟩⟩
  let v : P := ((0 : ℝ), (1 : ℝ))
  have h1 : v ∈ cone pN A := by
    show i v ∈ closure (j '' (pN ⁻¹' A))
    let c : ℝ → Def := fun t => ((t, 1), t)
    have hc : Continuous c := by fun_prop
    have h0 : c 0 = i v := rfl
    rw [← h0]
    refine mem_closure_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨⟨((t, 1), t), ht⟩, ?_, rfl⟩
    show t * t = (t * 1) ^ 2
    ring
  have h2 : cone pM A ⊆ {q : ℝ × ℝ | q.2 = 0} := by
    intro q hq
    have hcl : IsClosed {r : (ℝ × ℝ) × ℝ | r.2 * r.1.1 = r.1.2 ^ 2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hs : j '' (pM ⁻¹' A) ⊆ {r : (ℝ × ℝ) × ℝ | r.2 * r.1.1 = r.1.2 ^ 2} := by
      rintro _ ⟨u, hu, rfl⟩
      exact hu
    have h : (0 : ℝ) * q.1 = q.2 ^ 2 := closure_minimal hs hcl hq
    rw [zero_mul] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 h.symm
  have h3 : v ∉ cone pN (cone pM A) := by
    intro hq
    have hcl : IsClosed {r : (ℝ × ℝ) × ℝ | r.1.2 = 0} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hs : j '' (pN ⁻¹' (cone pM A)) ⊆ {r : (ℝ × ℝ) × ℝ | r.1.2 = 0} := by
      rintro _ ⟨u, hu, rfl⟩
      have h : u.1.2 * u.1.1.2 = 0 := h2 hu
      exact (mul_eq_zero.1 h).resolve_left (ne_of_gt u.2)
    have h : (1 : ℝ) = 0 := closure_minimal hs hcl hq
    exact one_ne_zero h
  have s1 : ∀ x, x ∉ cone pM A → Subsingleton (((ν pM).obj F₀).presheaf.stalk x) :=
    support_nu pM F₀ A F₀_supp
  have s2 := support_nu pN _ _ s1 v h3
  have d : v ∈ differ ((ν pN).obj F₀) (νΓ pN F₀ (cst true)) (νΓ pN F₀ (cst false)) := by
    rw [differ_nu, cst_differ]
    exact h1
  let E := (Presheaf.stalkFunctor (Type) v).mapIso ((sheafToPresheaf _ _).mapIso e)
  have inj : Function.Injective E.hom := ((isIso_iff_bijective _).1 inferInstance).1
  exact d (inj (s2.elim _ _))
