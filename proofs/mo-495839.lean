import OMAStatements.S_mo_495839

open OMA.S_mo_495839

namespace OMA.Aux495839

open CategoryTheory TopologicalSpace Opposite Limits Abelian TopCat

abbrev Sh (X : TopCat.{0}) := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

variable {X : TopCat.{0}}

/-! ### Injective sheaves are flasque -/

noncomputable abbrev freeP (U : Opens X) : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).obj (yoneda.obj U)

noncomputable abbrev freePmap {V U : Opens X} (i : V ⟶ U) : freeP V ⟶ freeP U :=
  ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).map (yoneda.map i)

instance freePmap_mono {V U : Opens X} (i : V ⟶ U) : Mono (freePmap i) := by
  have : ∀ W, Mono ((freePmap i).app W) := by
    intro W
    change Mono (AddCommGrpCat.free.map ((yoneda.map i).app W))
    have : Mono ((yoneda.map i).app W) := by
      rw [CategoryTheory.mono_iff_injective]
      intro a b _
      exact (inferInstance : Subsingleton (W.unop ⟶ V)).elim a b
    infer_instance
  exact NatTrans.mono_of_mono_app _

noncomputable def secEquiv (F : Sh X) (U : Opens X) :
    ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (freeP U) ⟶ F) ≃
      F.obj.obj (op U) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv _ _).trans
    (((AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv (yoneda.obj U) F.obj).trans yonedaEquiv)

lemma secEquiv_nat (F : Sh X) {V U : Opens X} (i : V ⟶ U)
    (φ : (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (freeP U) ⟶ F) :
    secEquiv F V ((presheafToSheaf _ _).map (freePmap i) ≫ φ) =
      F.obj.map i.op (secEquiv F U φ) := by
  simp only [secEquiv, Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left]
  erw [Adjunction.homEquiv_naturality_left]
  erw [← yonedaEquiv_naturality]
  rfl

lemma flasque_of_injective (F : Sh X) [Injective F] : TopCat.Sheaf.IsFlasque F where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    let j : V.unop ⟶ U.unop := i.unop
    let m := (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map (freePmap j)
    have : Mono m := inferInstance
    refine ⟨secEquiv F U.unop (Injective.factorThru ((secEquiv F V.unop).symm s) m), ?_⟩
    have h := secEquiv_nat F j (Injective.factorThru ((secEquiv F V.unop).symm s) m)
    rw [Injective.comp_factorThru, Equiv.apply_symm_apply] at h
    exact h.symm

/-! ### Flasque sheaves are acyclic -/

lemma surj_of_H {S : ShortComplex (Sh X)} (hS : S.ShortExact) (h : Subsingleton (Sheaf.H S.X₁ 1)) :
    Function.Surjective (S.g.hom.app (op ⊤)) := by
  intro q
  let e := Sheaf.H.equiv₀ S.X₃ (isTerminalTop (α := Opens X))
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hS (e.symm q) (zero_add 1)
    (Subsingleton.elim _ _)
  refine ⟨Sheaf.H.equiv₀ S.X₂ (isTerminalTop (α := Opens X)) x₂, ?_⟩
  have h2 := Sheaf.H.equiv₀_naturality (isTerminalTop (α := Opens X)) S.g x₂
  rw [h2]
  have : Sheaf.H.map S.g 0 x₂ = e.symm q := hx₂
  rw [this]
  exact e.apply_symm_apply q

lemma H_lift {S : ShortComplex (Sh X)}
    (hs : Function.Surjective (S.g.hom.app (op ⊤))) (x₃ : Sheaf.H S.X₃ 0) :
    ∃ x₂ : Sheaf.H S.X₂ 0, x₂.comp (Ext.mk₀ S.g) (add_zero 0) = x₃ := by
  let e := Sheaf.H.equiv₀ S.X₃ (isTerminalTop (α := Opens X))
  let e₂ := Sheaf.H.equiv₀ S.X₂ (isTerminalTop (α := Opens X))
  obtain ⟨s, hs⟩ := hs (e x₃)
  refine ⟨e₂.symm s, ?_⟩
  have h2 := Sheaf.H.equiv₀_naturality (isTerminalTop (α := Opens X)) S.g (e₂.symm s)
  change Sheaf.H.map S.g 0 (e₂.symm s) = x₃
  apply e.injective
  rw [← hs]
  refine h2.symm.trans ?_
  congr 1
  exact e₂.apply_symm_apply s

lemma acyclic (n : ℕ) : ∀ (F : Sh X), TopCat.Sheaf.IsFlasque F → Subsingleton (Sheaf.H F (n + 1)) := by
  induction n with
  | zero =>
    intro F hF
    let S : ShortComplex (Sh X) := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
      (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
    have : TopCat.Sheaf.IsFlasque S.X₁ := hF
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) (zero_add 1)
    have hs : Function.Surjective (S.g.hom.app (op ⊤)) :=
      (AddCommGrpCat.epi_iff_surjective _).1 (TopCat.Sheaf.IsFlasque.epi_of_shortExact hS)
    obtain ⟨x₂, hx₂⟩ := H_lift hs x₃
    rw [← hx₃, ← hx₂, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    intro F hF
    let S : ShortComplex (Sh X) := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
      (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
    have : TopCat.Sheaf.IsFlasque S.X₁ := hF
    have : TopCat.Sheaf.IsFlasque S.X₂ := flasque_of_injective (Injective.under F)
    have h3 := ih S.X₃ (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS)
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
    rw [← hx₃, Subsingleton.elim x₃ 0, Ext.zero_comp]

/-! ### Sections of constant sheaves -/

noncomputable abbrev cst (X : TopCat.{0}) (A : Type) [AddCommGroup A] : Sh X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of A)

noncomputable def eta (A : Type) [AddCommGroup A] :
    (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of A) ⟶ (cst X A).obj :=
  toSheafify (Opens.grothendieckTopology X) _

variable {A : Type} [AddCommGroup A]

/-- the section with constant value a -/
noncomputable def sec (U : Opens X) (a : A) : (cst X A).obj.obj (op U) := (eta A).app (op U) a

lemma sec_map {V U : Opens X} (i : V ⟶ U) (a : A) :
    (cst X A).obj.map i.op (sec U a) = sec V a :=
  (ConcreteCategory.congr_hom ((eta (X := X) A).naturality i.op) a).symm

lemma sec_loc (U : Opens X) (s : (cst X A).obj.obj (op U)) (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (i : V ⟶ U) (a : A), x ∈ V ∧ (cst X A).obj.map i.op s = sec V a := by
  have h : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (eta (X := X) A) :=
    Presheaf.isLocallySurjective_toSheafify' _ _
  obtain ⟨V, i, ⟨a, ha⟩, hV⟩ := h.imageSieve_mem s x hx
  exact ⟨V, i, a, hV, ha.symm⟩

lemma sec_inj (U : Opens X) (x : X) (hx : x ∈ U) (a b : A)
    (h : (sec U a : (cst X A).obj.obj (op U)) = sec U b) : a = b := by
  have h1 : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (eta (X := X) A) :=
    Presheaf.isLocallyInjective_toSheafify' _ _
  obtain ⟨V, i, hi, hV⟩ := h1.equalizerSieve_mem (X := op U) a b h x hx
  exact hi

lemma ext_loc (F : Sh X) (U : Opens X) (s t : F.obj.obj (op U))
    (h : ∀ x ∈ U, ∃ (V : Opens X) (i : V ⟶ U), x ∈ V ∧ F.obj.map i.op s = F.obj.map i.op t) :
    s = t := by
  choose V i hV hi using fun x : U => h x.1 x.2
  exact TopCat.Sheaf.eq_of_locally_eq' F V U i
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hV ⟨x, hx⟩⟩) s t hi

lemma flasque_cst [PreirreducibleSpace X] : TopCat.Sheaf.IsFlasque (cst X A) where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    by_cases hV : ∃ x, x ∈ V.unop
    · obtain ⟨x₀, hx₀⟩ := hV
      obtain ⟨W₀, i₀, a₀, hW₀, h₀⟩ := sec_loc V.unop s x₀ hx₀
      have hs : s = sec V.unop a₀ := by
        refine ext_loc _ _ _ _ fun x hx => ?_
        obtain ⟨W, j, a, hW, h⟩ := sec_loc V.unop s x hx
        refine ⟨W, j, hW, ?_⟩
        rw [h, sec_map]
        obtain ⟨y, hy, hy₀⟩ := nonempty_preirreducible_inter W.2 W₀.2 ⟨x, hW⟩ ⟨x₀, hW₀⟩
        have e : a = a₀ := by
          refine sec_inj (X := X) (W ⊓ W₀) y ⟨hy, hy₀⟩ a a₀ ?_
          rw [← sec_map (homOfLE inf_le_left : W ⊓ W₀ ⟶ W), ← h,
            ← sec_map (homOfLE inf_le_right : W ⊓ W₀ ⟶ W₀), ← h₀, ← ConcreteCategory.comp_apply,
            ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
          rfl
        rw [e]
      exact ⟨sec U.unop a₀, by rw [hs]; exact sec_map i.unop a₀⟩
    · push Not at hV
      exact ⟨0, ext_loc _ V.unop _ _ fun x hx => absurd hx (hV x)⟩

/-! ### The sheaf of all integral functions -/

def funP (X : TopCat.{0}) : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (U.unop → ℤ)
  map {U V} i := AddCommGrpCat.ofHom
    { toFun := fun f x => f ⟨x.1, i.unop.le x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma funP_sheaf : Presheaf.IsSheaf (Opens.grothendieckTopology X) (funP X) := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{0}) (funP X)).2 ?_
  exact TopCat.Presheaf.toType_isSheaf X ℤ

def funS (X : TopCat.{0}) : Sh X := ⟨funP X, funP_sheaf⟩

def constMap : (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of ℤ) ⟶ funP X where
  app U := AddCommGrpCat.ofHom
    { toFun := fun a _ => a
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality _ _ _ := rfl

noncomputable def inc (X : TopCat.{0}) : cst X ℤ ⟶ funS X :=
  ⟨sheafifyLift (Opens.grothendieckTopology X) constMap funP_sheaf⟩

lemma inc_sec (U : Opens X) (a : ℤ) : (inc X).hom.app (op U) (sec U a) = fun _ : U => a := by
  have h : eta (X := X) ℤ ≫ (inc X).hom = constMap :=
    toSheafify_sheafifyLift _ _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op U)) a

lemma hom_nat {F G : Sh X} (f : F ⟶ G) {V U : Opens X} (i : V ⟶ U) (s : F.obj.obj (op U)) :
    f.hom.app (op V) (F.obj.map i.op s) = G.obj.map i.op (f.hom.app (op U) s) :=
  ConcreteCategory.congr_hom (f.hom.naturality i.op) s

instance inc_mono : Mono (inc X) := by
  have h : ∀ U, Mono ((inc X).hom.app U) := by
    intro U
    rw [AddCommGrpCat.mono_iff_injective]
    intro s t hst
    refine ext_loc _ U.unop _ _ fun x hx => ?_
    obtain ⟨V, i, a, hV, ha⟩ := sec_loc U.unop s x hx
    obtain ⟨W, j, b, hW, hb⟩ := sec_loc U.unop t x hx
    refine ⟨V ⊓ W, homOfLE (inf_le_left.trans i.le), ⟨hV, hW⟩, ?_⟩
    have e1 : (cst X ℤ).obj.map (homOfLE (inf_le_left.trans i.le) : V ⊓ W ⟶ U.unop).op s =
        sec (V ⊓ W) a := by
      rw [← sec_map (homOfLE inf_le_left : V ⊓ W ⟶ V), ← ha, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp]
      rfl
    have e2 : (cst X ℤ).obj.map (homOfLE (inf_le_left.trans i.le) : V ⊓ W ⟶ U.unop).op t =
        sec (V ⊓ W) b := by
      rw [← sec_map (homOfLE inf_le_right : V ⊓ W ⟶ W), ← hb, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp]
      rfl
    have e3 := congrArg ((funS X).obj.map
      (homOfLE (inf_le_left.trans i.le) : V ⊓ W ⟶ U.unop).op) hst
    erw [← hom_nat, ← hom_nat] at e3
    rw [e1, e2, inc_sec, inc_sec] at e3
    have : a = b := congrFun e3 ⟨x, hV, hW⟩
    rw [e1, e2, this]
  have : Mono (inc X).hom := NatTrans.mono_of_mono_app _
  exact Sheaf.Hom.mono_of_presheaf_mono _ _ (inc X)

noncomputable abbrev SS (X : TopCat.{0}) : ShortComplex (Sh X) :=
  ShortComplex.mk (inc X) (cokernel.π (inc X)) (cokernel.condition _)

lemma SS_exact : (SS X).ShortExact := { exact := ShortComplex.exact_cokernel (inc X) }

/-- the class of a function in the quotient sheaf -/
noncomputable def cls (U : Opens X) (f : U → ℤ) : (SS X).X₃.obj.obj (op U) :=
  (SS X).g.hom.app (op U) f

lemma cls_map {V U : Opens X} (i : V ⟶ U) (f : U → ℤ) :
    (SS X).X₃.obj.map i.op (cls U f) = cls V fun x => f ⟨x.1, i.le x.2⟩ :=
  (hom_nat (SS X).g i f).symm

lemma cls_sub (U : Opens X) (f g : U → ℤ) : cls U (f - g) = cls U f - cls U g :=
  map_sub ((SS X).g.hom.app (op U)).hom f g

lemma cls_const (U : Opens X) (a : ℤ) : cls U (fun _ : U => a) = 0 := by
  have h : (inc X ≫ (SS X).g) = 0 := (SS X).zero
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun f => f.hom) h) (op U))
    (sec U a)
  have h3 : (SS X).g.hom.app (op U) ((inc X).hom.app (op U) (sec U a)) = 0 := h2
  rw [inc_sec] at h3
  exact h3

lemma cls_zero_of_loc (U : Opens X) (f : U → ℤ) (hf : IsLocallyConstant f) : cls U f = 0 := by
  refine ext_loc _ U _ _ fun x hx => ?_
  obtain ⟨W, hW, hxW, hc⟩ := (IsLocallyConstant.iff_exists_open f).1 hf ⟨x, hx⟩
  let V : Opens X := ⟨Subtype.val '' W, U.2.isOpenMap_subtype_val W hW⟩
  have hVU : V ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
  refine ⟨V, homOfLE hVU, ⟨_, hxW, rfl⟩, ?_⟩
  rw [cls_map, map_zero, ← cls_const V (f ⟨x, hx⟩)]
  congr 1
  funext y
  obtain ⟨y, z, hz, rfl⟩ := y
  exact hc z hz

lemma loc_of_cls_zero (U : Opens X) (f : U → ℤ) (hf : cls U f = 0) : IsLocallyConstant f := by
  obtain ⟨t, ht⟩ := TopCat.Sheaf.sections_exact_of_left_exact (SS_exact (X := X)).exact
    (inferInstanceAs (Mono (inc X))) f hf
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨V, i, a, hV, ha⟩ := sec_loc U t x.1 x.2
  refine ⟨Subtype.val ⁻¹' (V : Set X), V.2.preimage continuous_subtype_val, hV, fun y hy => ?_⟩
  have h1 := hom_nat (inc X) i t
  rw [ha, inc_sec] at h1
  have h2 : ∀ z : V, a = f ⟨z.1, i.le z.2⟩ := by
    intro z
    have h3 := congrFun h1 z
    rw [show (inc X).hom.app (op U) t = f from ht] at h3
    exact h3
  rw [← h2 ⟨y.1, hy⟩, ← h2 ⟨x.1, hV⟩]

/-! ### The punctured plane -/

noncomputable abbrev Y : TopCat.{0} := puncturedPlane

noncomputable def U1 : Opens Y := ⟨{z : {z : ℂ // z ≠ 0} | z.1 ∈ Complex.slitPlane},
  Complex.isOpen_slitPlane.preimage continuous_subtype_val⟩
noncomputable def U2 : Opens Y := ⟨{z : {z : ℂ // z ≠ 0} | -z.1 ∈ Complex.slitPlane},
  Complex.isOpen_slitPlane.preimage continuous_subtype_val.neg⟩

lemma cover (z : Y) : z ∈ U1 ∨ z ∈ U2 := by
  obtain ⟨z, hz⟩ := z
  change z ∈ Complex.slitPlane ∨ -z ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff]
  by_cases h : z.im = 0
  · have : z.re ≠ 0 := fun h' => hz (Complex.ext h' h)
    rcases this.lt_or_gt with h | h
    · right; left; simpa using h
    · left; left; exact h
  · left; right; exact h

open Classical in
/-- the indicator of the upper half plane -/
noncomputable def up (z : Y) : ℤ := if 0 < (z.1 : ℂ).im then 1 else 0

lemma up_loc : IsLocallyConstant fun z : (U1 ⊓ U2 : Opens Y) => up z.1 := by
  rw [IsLocallyConstant.iff_exists_open]
  rintro ⟨z, h1, h2⟩
  have hc : Continuous fun w : (U1 ⊓ U2 : Opens Y) => (w.1.1 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hne : (z.1 : ℂ).im ≠ 0 := by
    intro h0
    have h1' : 0 < (z.1 : ℂ).re ∨ (z.1 : ℂ).im ≠ 0 := h1
    have h2' : 0 < (-z.1 : ℂ).re ∨ (-z.1 : ℂ).im ≠ 0 := h2
    simp only [Complex.neg_re, Complex.neg_im, h0] at h1' h2'
    norm_num at h1' h2'
    linarith
  rcases hne.lt_or_gt with h | h
  · refine ⟨_, isOpen_lt hc continuous_const, h, fun w hw => ?_⟩
    have hw' : (w.1.1 : ℂ).im < 0 := hw
    simp only [up]
    rw [if_neg (not_lt.2 hw'.le), if_neg (not_lt.2 h.le)]
  · refine ⟨_, isOpen_lt continuous_const hc, h, fun w hw => ?_⟩
    have hw' : 0 < (w.1.1 : ℂ).im := hw
    simp only [up]
    rw [if_pos hw', if_pos h]

/-- the first path -/
noncomputable def p1 (t : ℝ) : U1 := ⟨⟨⟨1, t⟩, fun h => by simpa using congrArg Complex.re h⟩, by
  change (⟨1, t⟩ : ℂ) ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]; left; exact one_pos⟩

/-- the second path -/
noncomputable def p2 (t : ℝ) : U2 := ⟨⟨⟨2 * t ^ 2 - 1, t⟩, fun h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    rw [h2] at h1
    norm_num at h1⟩, by
  change -(⟨2 * t ^ 2 - 1, t⟩ : ℂ) ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  by_cases h : t = 0
  · left; subst h; simp
  · right; simpa using h⟩

lemma cont_mk (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => (⟨f t, g t⟩ : ℂ) := by
  have : (fun t => (⟨f t, g t⟩ : ℂ)) = fun t => (f t : ℂ) + (g t : ℂ) * Complex.I := by
    funext t; exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  fun_prop

lemma p1_cont : Continuous p1 :=
  Continuous.subtype_mk (Continuous.subtype_mk
    (cont_mk (fun _ => 1) (fun t => t) continuous_const continuous_id) _) _

lemma p2_cont : Continuous p2 :=
  Continuous.subtype_mk (Continuous.subtype_mk
    (cont_mk (fun t => 2 * t ^ 2 - 1) (fun t => t) (by fun_prop) continuous_id) _) _

/-- the section of the quotient sheaf without a global lift -/
lemma no_lift : ¬ Function.Surjective ((SS Y).g.hom.app (op ⊤)) := by
  intro hs
  let U : Bool → Opens Y := fun b => if b then U1 else U2
  let fs : ∀ b : Bool, U b → ℤ := fun b => match b with
    | true => fun _ => 0
    | false => fun z => up z.1
  have hcov : (⊤ : Opens Y) ≤ iSup U := fun z _ => by
    rcases cover z with h | h
    · exact Opens.mem_iSup.2 ⟨true, h⟩
    · exact Opens.mem_iSup.2 ⟨false, h⟩
  have key : cls (U1 ⊓ U2) (fun z => up z.1) = 0 := cls_zero_of_loc _ _ up_loc
  have key' : cls (U2 ⊓ U1) (fun z => up z.1) = 0 := by
    have := congrArg ((SS Y).X₃.obj.map (homOfLE (le_of_eq (inf_comm _ _)) : U2 ⊓ U1 ⟶ U1 ⊓ U2).op) key
    rw [cls_map, map_zero] at this
    exact this
  have hcomp : TopCat.Presheaf.IsCompatible (SS Y).X₃.obj U fun b => cls (U b) (fs b) := by
    rintro (_ | _) (_ | _)
    · rfl
    · refine (cls_map _ _).trans (Eq.trans ?_ (cls_map _ _).symm)
      exact key'.trans (cls_const (U2 ⊓ U1) 0).symm
    · refine (cls_map _ _).trans (Eq.trans ?_ (cls_map _ _).symm)
      exact (cls_const (U1 ⊓ U2) 0).trans key.symm
    · rfl
  obtain ⟨q, hq, -⟩ := TopCat.Sheaf.existsUnique_gluing' (SS Y).X₃ U ⊤
    (fun b => homOfLE le_top) hcov (fun b => cls (U b) (fs b)) hcomp
  obtain ⟨f, hf⟩ := hs q
  let f' : (⊤ : Opens Y) → ℤ := f
  have hf' : cls ⊤ f' = q := hf
  have hloc : ∀ b, IsLocallyConstant ((fun z : U b => f' ⟨z.1, trivial⟩) - fs b) := by
    intro b
    apply loc_of_cls_zero
    rw [cls_sub, sub_eq_zero]
    refine Eq.trans ?_ (hq b)
    rw [← hf']
    exact (cls_map _ _).symm
  have h1 := (hloc true).comp_continuous (f := p1) p1_cont
  have h2 := (hloc false).comp_continuous (f := p2) p2_cont
  have e1 := h1.apply_eq_of_preconnectedSpace 1 (-1)
  have e2 := h2.apply_eq_of_preconnectedSpace 1 (-1)
  have a1 : (p1 1).1 = (p2 1).1 := by
    apply Subtype.ext; apply Complex.ext <;> simp [p1, p2]; norm_num
  have a2 : (p1 (-1)).1 = (p2 (-1)).1 := by
    apply Subtype.ext; apply Complex.ext <;> simp [p1, p2]; norm_num
  have e1' : f' ⟨(p1 1).1, trivial⟩ - 0 = f' ⟨(p1 (-1)).1, trivial⟩ - 0 := e1
  have e2' : f' ⟨(p2 1).1, trivial⟩ - up (p2 1).1 = f' ⟨(p2 (-1)).1, trivial⟩ - up (p2 (-1)).1 := e2
  have u1 : up (p2 1).1 = 1 := if_pos (by change (0 : ℝ) < 1; norm_num)
  have u2 : up (p2 (-1)).1 = 0 := if_neg (by change ¬ (0 : ℝ) < -1; norm_num)
  rw [u1, u2] at e2'
  rw [a1, a2] at e1'
  omega

end OMA.Aux495839

theorem OMA.solution : type_of% @OMA.S_mo_495839.main := by
  have h1 : ∀ X : AlgebraicGeometry.Scheme.{0}, IrreducibleSpace X →
      ∀ (A : Type) [AddCommGroup A] (n : ℕ), 1 ≤ n →
        Subsingleton (constantCohomology X.toTopCat A n) := by
    intro X hX A _ n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have : PreirreducibleSpace X.toTopCat := hX.toPreirreducibleSpace
    exact OMA.Aux495839.acyclic n _ OMA.Aux495839.flasque_cst
  have h2 : IrreducibleSpace puncturedLine :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (LaurentPolynomial ℂ)))
  have h3 : Nontrivial (constantCohomology puncturedPlane ℤ 1) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    exact OMA.Aux495839.no_lift
      (OMA.Aux495839.surj_of_H OMA.Aux495839.SS_exact h)
  refine ⟨h1, h2, h3, ⟨fun e => ?_⟩⟩
  have := h1 puncturedLine h2 ℤ 1 le_rfl
  exact not_subsingleton_iff_nontrivial.2 h3 e.symm.subsingleton
