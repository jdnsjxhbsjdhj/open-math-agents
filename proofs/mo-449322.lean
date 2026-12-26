import OMAStatements.S_mo_449322
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Pretriangulated Opposite OMA.S_mo_449322

namespace Aux449322

section efface
variable {A : Type 1} [Category.{0} A] [Abelian A] [HasExt.{0} A]

theorem resol {X : A} {K : CochainComplex A ℤ} (π : K ⟶ (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj X) [K.IsStrictlyLE 0]
    [QuasiIsoAt π 0] : Epi (π.f 0) := by
  let L := (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj X
  have h1 : IsIso (L.homologyπ 0) := L.isIso_homologyπ (-1) 0 (by simp) (HomologicalComplex.single_obj_d _ _ _ _ _)
  have h2 : IsIso (L.iCycles 0) := L.isIso_iCycles 0 1 (by simp) (HomologicalComplex.single_obj_d _ _ _ _ _)
  have h3 : HomologicalComplex.cyclesMap π 0 ≫ L.homologyπ 0 = K.homologyπ 0 ≫ HomologicalComplex.homologyMap π 0 :=
    (HomologicalComplex.homologyπ_naturality π 0).symm
  have h4 : Epi (HomologicalComplex.cyclesMap π 0) := by
    have : Epi (HomologicalComplex.cyclesMap π 0 ≫ L.homologyπ 0) := by
      rw [h3]
      infer_instance
    have h5 : HomologicalComplex.cyclesMap π 0 = (HomologicalComplex.cyclesMap π 0 ≫ L.homologyπ 0) ≫ inv (L.homologyπ 0) := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h5]
    exact epi_comp _ _
  have h6 : HomologicalComplex.cyclesMap π 0 ≫ L.iCycles 0 = K.iCycles 0 ≫ π.f 0 := HomologicalComplex.cyclesMap_i π 0
  have h7 : Epi (K.iCycles 0 ≫ π.f 0) := by
    rw [← h6]
    exact epi_comp _ _
  exact epi_of_epi (K.iCycles 0) (π.f 0)

/-- positive degree Ext classes are killed by an epimorphism -/
theorem efface {X Y : A} {n : ℕ} (e : Ext.{0} X Y (n + 1)) :
    ∃ (P : A) (p : P ⟶ X), Epi p ∧ (Ext.mk₀ p).comp e (zero_add _) = 0 := by
  let := HasDerivedCategory.standard A
  let L := (CochainComplex.singleFunctor A (-(n + 1 : ℤ))).obj Y
  let sh := ((DerivedCategory.singleFunctors A).shiftIso ((n : ℤ) + 1) (-(n + 1 : ℤ)) 0 (by lia)).hom.app Y
  let φ : DerivedCategory.Q.obj ((CochainComplex.singleFunctor A 0).obj X) ⟶ DerivedCategory.Q.obj L := e.hom ≫ sh
  obtain ⟨K, _, π, h, g, hφ⟩ := DerivedCategory.right_fac_of_isStrictlyLE φ 0
  have hq := h
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso] at hq
  let π' : K ⟶ (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj X := π
  have hq' : QuasiIso π' := hq
  have hp0 := resol π'
  let p : K.X 0 ⟶ X := π'.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom
  have hp : Epi p := epi_comp _ _
  let ι : (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj (K.X 0) ⟶ K := HomologicalComplex.mkHomFromSingle (𝟙 (K.X 0)) (by
      rintro _ rfl
      apply (K.isZero_of_isStrictlyLE 0 (0 + 1) (by simp)).eq_of_tgt)
  have hι : ι ≫ π' = (HomologicalComplex.single A (ComplexShape.up ℤ) 0).map p := by
    apply HomologicalComplex.from_single_hom_ext
    refine Eq.trans ?_ (HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 p).symm
    refine (HomologicalComplex.comp_f ι π' 0).trans ?_
    refine (congrArg (fun t => t ≫ π'.f 0) (HomologicalComplex.mkHomFromSingle_f _ _)).trans ?_
    simp [p]
  have hg : ι ≫ g = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    apply (L.isZero_of_isStrictlyLE (-(n + 1 : ℤ)) 0 (by lia)).eq_of_tgt
  have h2 : DerivedCategory.Q.map (ι ≫ π) ≫ φ = 0 := by
    rw [hφ, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
    exact ((DerivedCategory.Q.map_comp ι g).symm.trans (congrArg DerivedCategory.Q.map hg)).trans (Functor.map_zero _ _ _)
  refine ⟨K.X 0, p, hp, ?_⟩
  have h3 : ((Ext.mk₀ p).comp e (zero_add _)).hom ≫ sh = 0 := by
    refine Eq.trans ?_ h2
    refine (congrArg (fun x => x ≫ sh) (Ext.singleFunctor_map_comp_hom p e).symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (fun t => DerivedCategory.Q.map t ≫ φ) hι.symm
  apply Ext.homEquiv.injective
  refine Eq.trans ?_ (Ext.zero_hom _ _ _).symm
  exact (cancel_mono sh).1 (h3.trans Limits.zero_comp.symm)
end efface

section extmap
variable {A : Type 1} [Category.{0} A] [Abelian A] [HasExt.{0} A] {B : Type 1} [Category.{0} B] [Abelian B] [HasExt.{0} B]
  {C : Type 1} [Category.{0} C] [Abelian C] [HasExt.{0} C]

/-- maps on Ext groups compatible with all structure -/
structure ExtMap (F : A ⥤ B) where
  φ : ∀ {X Y : A} {n : ℕ}, Ext.{0} X Y n → Ext.{0} (F.obj X) (F.obj Y) n
  mk0 : ∀ {X Y : A} (f : X ⟶ Y), φ (Ext.mk₀ f) = Ext.mk₀ (F.map f)
  comp : ∀ {X Y Z : A} {a b c : ℕ} (x : Ext.{0} X Y a) (y : Ext.{0} Y Z b) (h : a + b = c), φ (x.comp y h) = (φ x).comp (φ y) h
  ext : ∀ {S : ShortComplex A} (hS : S.ShortExact), ∃ (w : F.map S.f ≫ F.map S.g = 0)
    (h : (ShortComplex.mk (F.map S.f) (F.map S.g) w).ShortExact), φ hS.extClass = h.extClass

noncomputable def ofExact (E : ExactFun A B) : ExtMap E.F :=
  haveI := E.add
  haveI := E.lim
  haveI := E.colim
  { φ := E.ext
    mk0 := fun f => Ext.mapExactFunctor_mk₀ E.F f
    comp := fun x y h => Ext.mapExactFunctor_comp E.F x y h
    ext := fun {S} hS => ⟨(S.map E.F).zero, hS.map_of_exact E.F, Ext.mapExactFunctor_extClass E.F hS⟩ }

noncomputable def idMap : ExtMap (𝟭 A) :=
  { φ := fun e => e
    mk0 := fun _ => rfl
    comp := fun _ _ _ => rfl
    ext := fun {S} hS => ⟨S.zero, hS, rfl⟩ }

noncomputable def compMap {F : A ⥤ B} {G : B ⥤ C} (P : ExtMap F) (Q : ExtMap G) : ExtMap (F ⋙ G) :=
  { φ := fun e => Q.φ (P.φ e)
    mk0 := fun f => (congrArg Q.φ (P.mk0 f)).trans (Q.mk0 _)
    comp := fun x y h => (congrArg Q.φ (P.comp x y h)).trans (Q.comp _ _ h)
    ext := fun hS => by
      obtain ⟨w, h, e⟩ := P.ext hS
      obtain ⟨w', h', e'⟩ := Q.ext h
      exact ⟨w', h', (congrArg Q.φ e).trans e'⟩ }

theorem extnat {F G : A ⥤ B} (P : ExtMap F) (Q : ExtMap G) (α : F ⟶ G) (n : ℕ) : ∀ {X Y : A} (e : Ext.{0} X Y n),
    (Ext.mk₀ (α.app X)).comp (Q.φ e) (zero_add n) = (P.φ e).comp (Ext.mk₀ (α.app Y)) (add_zero n) := by
  induction n with
  | zero =>
    intro X Y e
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    rw [P.mk0, Q.mk0, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, α.naturality]
  | succ n ih =>
    intro X Y e
    obtain ⟨K, p, hp, h0⟩ := efface e
    have hS : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p) }
    obtain ⟨e', he⟩ := Ext.contravariant_sequence_exact₃ hS Y e h0 (show 1 + n = n + 1 by omega)
    obtain ⟨w, h, hP⟩ := P.ext hS
    obtain ⟨w', h', hQ⟩ := Q.ext hS
    have hn := ShortComplex.ShortExact.extClass_naturality h h'
      { τ₁ := α.app _, τ₂ := α.app _, τ₃ := α.app _
        comm₁₂ := (α.naturality _).symm, comm₂₃ := (α.naturality _).symm }
    rw [← he, P.comp, Q.comp, hP, hQ]
    have hi := ih e'
    refine (Ext.comp_assoc (Ext.mk₀ (α.app X)) h'.extClass (Q.φ e') (zero_add 1) (show 1 + n = n + 1 by omega) (by omega)).symm.trans ?_
    refine (congrArg (fun x => Ext.comp x (Q.φ e') (show 1 + n = n + 1 by omega)) hn.symm).trans ?_
    refine (Ext.comp_assoc h.extClass (Ext.mk₀ _) (Q.φ e') (add_zero 1) (zero_add n) (by omega)).trans ?_
    refine (congrArg (fun x => Ext.comp h.extClass x (show 1 + n = n + 1 by omega)) hi).trans ?_
    exact (Ext.comp_assoc h.extClass (P.φ e') (Ext.mk₀ _) (show 1 + n = n + 1 by omega) (add_zero n) (by omega)).symm

/-- adjoint exact functors: the adjunction on Ext groups, right adjoint version -/
theorem adjR {F : A ⥤ B} {G : B ⥤ A} (P : ExtMap F) (Q : ExtMap G) (adj : F ⊣ G) (X : A) (Y : B) (n : ℕ) :
    Function.Bijective (fun e : Ext.{0} X (G.obj Y) n => (P.φ e).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun e => (Ext.mk₀ (adj.unit.app X)).comp (Q.φ e) (zero_add n), ?_, ?_⟩
  · intro e
    change (Ext.mk₀ (adj.unit.app X)).comp (Q.φ ((P.φ e).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n))) (zero_add n) = e
    rw [Q.comp, Q.mk0]
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm.trans ?_
    refine (congrArg (fun x => Ext.comp x (Ext.mk₀ (G.map (adj.counit.app Y))) (add_zero n))
      (extnat idMap (compMap P Q) adj.unit n e)).trans ?_
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
    refine (congrArg (fun x => Ext.comp e x (add_zero n)) (Ext.mk₀_comp_mk₀ _ _)).trans ?_
    refine (congrArg (fun x => Ext.comp e (Ext.mk₀ x) (add_zero n)) (adj.right_triangle_components Y)).trans ?_
    exact Ext.comp_mk₀_id e
  · intro e
    change (P.φ ((Ext.mk₀ (adj.unit.app X)).comp (Q.φ e) (zero_add n))).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n) = e
    rw [P.comp, P.mk0]
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
    refine (congrArg (fun x => Ext.comp (Ext.mk₀ (F.map (adj.unit.app X))) x (zero_add n))
      (extnat (compMap Q P) idMap adj.counit n e).symm).trans ?_
    refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
    refine (congrArg (fun x => Ext.comp (Ext.mk₀ x) e (zero_add n)) (adj.left_triangle_components X)).trans ?_
    exact Ext.mk₀_id_comp e

/-- adjoint exact functors: the adjunction on Ext groups, left adjoint version -/
theorem adjL {F : A ⥤ B} {G : B ⥤ A} (P : ExtMap F) (Q : ExtMap G) (adj : F ⊣ G) (X : A) (Y : B) (n : ℕ) :
    Function.Bijective (fun e : Ext.{0} (F.obj X) Y n => (Ext.mk₀ (adj.unit.app X)).comp (Q.φ e) (zero_add n)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun e => (P.φ e).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n), ?_, ?_⟩
  · intro e
    change (P.φ ((Ext.mk₀ (adj.unit.app X)).comp (Q.φ e) (zero_add n))).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n) = e
    rw [P.comp, P.mk0]
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
    refine (congrArg (fun x => Ext.comp (Ext.mk₀ (F.map (adj.unit.app X))) x (zero_add n))
      (extnat (compMap Q P) idMap adj.counit n e).symm).trans ?_
    refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
    refine (congrArg (fun x => Ext.comp (Ext.mk₀ x) e (zero_add n)) (adj.left_triangle_components X)).trans ?_
    exact Ext.mk₀_id_comp e
  · intro e
    change (Ext.mk₀ (adj.unit.app X)).comp (Q.φ ((P.φ e).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n))) (zero_add n) = e
    rw [Q.comp, Q.mk0]
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm.trans ?_
    refine (congrArg (fun x => Ext.comp x (Ext.mk₀ (G.map (adj.counit.app Y))) (add_zero n))
      (extnat idMap (compMap P Q) adj.unit n e)).trans ?_
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
    refine (congrArg (fun x => Ext.comp e x (add_zero n)) (Ext.mk₀_comp_mk₀ _ _)).trans ?_
    refine (congrArg (fun x => Ext.comp e (Ext.mk₀ x) (add_zero n)) (adj.right_triangle_components Y)).trans ?_
    exact Ext.comp_mk₀_id e
end extmap

section five
variable {M1 M2 M3 N1 N2 N3 : ℕ → Type} [∀ n, AddCommGroup (M1 n)] [∀ n, AddCommGroup (M2 n)] [∀ n, AddCommGroup (M3 n)]
  [∀ n, AddCommGroup (N1 n)] [∀ n, AddCommGroup (N2 n)] [∀ n, AddCommGroup (N3 n)]
  (f : ∀ n, M1 n →+ M2 n) (g : ∀ n, M2 n →+ M3 n) (d : ∀ n, M3 n →+ M1 (n + 1))
  (f' : ∀ n, N1 n →+ N2 n) (g' : ∀ n, N2 n →+ N3 n) (d' : ∀ n, N3 n →+ N1 (n + 1))
  (i1 : ∀ n, M1 n →+ N1 n) (i2 : ∀ n, M2 n →+ N2 n) (i3 : ∀ n, M3 n →+ N3 n)
  (cf : ∀ n x, f' n (i1 n x) = i2 n (f n x)) (cg : ∀ n x, g' n (i2 n x) = i3 n (g n x))
  (cd : ∀ n x, d' n (i3 n x) = i1 (n + 1) (d n x))
  (e1 : ∀ n, Function.Exact (f n) (g n)) (e2 : ∀ n, Function.Exact (g n) (d n)) (e3 : ∀ n, Function.Exact (d n) (f (n + 1)))
  (e1' : ∀ n, Function.Exact (f' n) (g' n)) (e2' : ∀ n, Function.Exact (g' n) (d' n))
  (e3' : ∀ n, Function.Exact (d' n) (f' (n + 1)))

include cf cg cd e1 e2 e3 e1' e2' e3' in
theorem mid (h0 : Function.Bijective (i2 0)) (h1 : ∀ n, Function.Bijective (i1 n)) (h3 : ∀ n, Function.Bijective (i3 n)) :
    ∀ n, Function.Bijective (i2 n)
  | 0 => h0
  | n + 1 => AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (d n) (f (n + 1)) (g (n + 1)) (d (n + 1)) (d' n) (f' (n + 1)) (g' (n + 1)) (d' (n + 1))
      (i3 n) (i1 (n + 1)) (i2 (n + 1)) (i3 (n + 1)) (i1 (n + 2))
      (AddMonoidHom.ext (cd n)) (AddMonoidHom.ext (cf _)) (AddMonoidHom.ext (cg _)) (AddMonoidHom.ext (cd _))
      (e3 n) (e1 _) (e2 _) (e3' n) (e1' _) (e2' _) (h3 n).2 (h1 _) (h3 _) (h1 _).1

include cf cg cd e1 e2 e3 e1' e2' e3' in
theorem fst (h0 : Function.Bijective (i1 0)) (h2 : ∀ n, Function.Bijective (i2 n)) (h3 : ∀ n, Function.Bijective (i3 n)) :
    ∀ n, Function.Bijective (i1 n)
  | 0 => h0
  | n + 1 => AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (g n) (d n) (f (n + 1)) (g (n + 1)) (g' n) (d' n) (f' (n + 1)) (g' (n + 1))
      (i2 n) (i3 n) (i1 (n + 1)) (i2 (n + 1)) (i3 (n + 1))
      (AddMonoidHom.ext (cg n)) (AddMonoidHom.ext (cd n)) (AddMonoidHom.ext (cf _)) (AddMonoidHom.ext (cg _))
      (e2 n) (e3 n) (e1 _) (e2' n) (e3' n) (e1' _) (h2 n).2 (h3 _) (h2 _) (h3 _).1
end five

section tri
variable {D : Type 1} [Category.{0} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {X1 X2 X3 : D} {f : X1 ⟶ X2} {g : X2 ⟶ X3} {h : X3 ⟶ X1⟦(1 : ℤ)⟧}
  (hT : Triangle.mk f g h ∈ distTriang D) (B : D)

include hT
theorem y1 (n : ℤ) (x : X2 ⟶ B⟦n⟧) : f ≫ x = 0 ↔ ∃ y : X3 ⟶ B⟦n⟧, g ≫ y = x := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT x hx
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    have := comp_distTriang_mor_zero₁₂ _ hT
    rw [← Category.assoc, show f ≫ g = 0 from this, Limits.zero_comp]

theorem y2 (n m : ℤ) (hm : n + 1 = m) (x : X1 ⟶ B⟦n⟧) :
    ShiftedHom.comp h x hm = 0 ↔ ∃ y : X2 ⟶ B⟦n⟧, f ≫ y = x := by
  constructor
  · intro hx
    have h1 : h ≫ x⟦(1 : ℤ)⟧' = 0 := by
      rw [← cancel_mono ((shiftFunctorAdd' D n 1 m hm).inv.app B), Limits.zero_comp, Category.assoc]
      exact hx
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) (x⟦(1 : ℤ)⟧') h1
    obtain ⟨z, hz⟩ := (shiftFunctor D (1 : ℤ)).map_surjective y
    refine ⟨-z, (shiftFunctor D (1 : ℤ)).map_injective ?_⟩
    refine Eq.trans ?_ hy.symm
    refine ((shiftFunctor D (1 : ℤ)).map_comp f (-z)).trans ?_
    refine (congrArg (fun t => f⟦(1 : ℤ)⟧' ≫ t) ((shiftFunctor D (1 : ℤ)).map_neg)).trans ?_
    refine (Preadditive.comp_neg _ _).trans ?_
    refine Eq.trans ?_ (Preadditive.neg_comp _ _).symm
    exact congrArg (fun t => -(f⟦(1 : ℤ)⟧' ≫ t)) hz
  · rintro ⟨y, rfl⟩
    have h1 : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    rw [ShiftedHom.comp, Functor.map_comp, Category.assoc, reassoc_of% h1, Limits.zero_comp]

theorem y3 (n m : ℤ) (hm : n + 1 = m) (x : X3 ⟶ B⟦m⟧) :
    g ≫ x = 0 ↔ ∃ y : X1 ⟶ B⟦n⟧, ShiftedHom.comp h y hm = x := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₃ _ hT x hx
    obtain ⟨z, hz⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (y ≫ (shiftFunctorAdd' D n 1 m hm).hom.app B)
    refine ⟨z, ?_⟩
    have h2 : (shiftFunctor D (1 : ℤ)).map z ≫ (shiftFunctorAdd' D n 1 m hm).inv.app B = y := by
      rw [hz, Category.assoc, Iso.hom_inv_id_app]
      exact Category.comp_id y
    exact (congrArg (fun t => h ≫ t) h2).trans hy.symm
  · rintro ⟨y, rfl⟩
    have h1 : g ≫ h = 0 := comp_distTriang_mor_zero₂₃ _ hT
    rw [ShiftedHom.comp, reassoc_of% h1, Limits.zero_comp]

theorem c1 (n : ℤ) (x : B ⟶ X2⟦n⟧) : x ≫ g⟦n⟧' = 0 ↔ ∃ y : B ⟶ X1⟦n⟧, y ≫ f⟦n⟧' = x := by
  have := (preadditiveCoyoneda.obj (op B)).homologySequence_exact₂ _ hT n
  rw [ShortComplex.ab_exact_iff_function_exact] at this
  exact this x

theorem c2 (n m : ℤ) (hm : 1 + n = m) (x : B ⟶ X3⟦n⟧) :
    ShiftedHom.comp x h hm = 0 ↔ ∃ y : B ⟶ X2⟦n⟧, y ≫ g⟦n⟧' = x := by
  have := (preadditiveCoyoneda.obj (op B)).homologySequence_exact₃ _ hT n m (by omega)
  rw [ShortComplex.ab_exact_iff_function_exact] at this
  refine Iff.trans ?_ (this x)
  exact Eq.congr_left (preadditiveCoyoneda_homologySequenceδ_apply (Triangle.mk f g h) n m (by omega) x).symm

theorem c3 (n m : ℤ) (hm : 1 + n = m) (x : B ⟶ X1⟦m⟧) :
    x ≫ f⟦m⟧' = 0 ↔ ∃ y : B ⟶ X3⟦n⟧, ShiftedHom.comp y h hm = x := by
  have := (preadditiveCoyoneda.obj (op B)).homologySequence_exact₁ _ hT n m (by omega)
  rw [ShortComplex.ab_exact_iff_function_exact] at this
  refine (this x).trans (exists_congr fun y => ?_)
  exact Eq.congr_left (preadditiveCoyoneda_homologySequenceδ_apply (Triangle.mk f g h) n m (by omega) y)
end tri

section dev
variable {A : Type 1} [Category.{0} A] [Abelian A] [HasExt.{0} A]
  {D : Type 1} [Category.{0} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] (R : Realization A D)

/-- bijectivity of the realization in one degree -/
def P (X Y : A) (n : ℕ) : Prop :=
  Function.Bijective (R.real : Ext.{0} X Y n →+ ShiftedHom (R.H.obj X) (R.H.obj Y) (n : ℤ))

theorem P0 (X Y : A) : P R X Y 0 := by
  have := R.full
  have := R.faithful
  have h : Function.Bijective (fun f : X ⟶ Y => (ShiftedHom.mk₀ ((0 : ℕ) : ℤ) (by simp) (R.H.map f) :
      ShiftedHom (R.H.obj X) (R.H.obj Y) ((0 : ℕ) : ℤ))) :=
    (ShiftedHom.homEquiv ((0 : ℕ) : ℤ) (by simp)).bijective.comp ⟨R.H.map_injective, R.H.map_surjective⟩
  have e : (fun f : X ⟶ Y => (ShiftedHom.mk₀ ((0 : ℕ) : ℤ) (by simp) (R.H.map f) :
      ShiftedHom (R.H.obj X) (R.H.obj Y) ((0 : ℕ) : ℤ))) = (fun e => R.real e) ∘ Ext.mk₀ := by
    funext f
    exact (R.real_mk₀ f).symm
  rw [e] at h
  exact (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective X Y)).1 h

theorem rl {X Y Z : A} (f : X ⟶ Y) {n : ℕ} (e : Ext.{0} Y Z n) :
    R.H.map f ≫ R.real e = R.real ((Ext.mk₀ f).comp e (zero_add n)) := by
  rw [R.real_comp, R.real_mk₀]
  exact (ShiftedHom.mk₀_comp ((0 : ℕ) : ℤ) (by simp) (R.H.map f) (R.real e)).symm

theorem rr {X Y Z : A} (f : Y ⟶ Z) {n : ℕ} (e : Ext.{0} X Y n) :
    R.real e ≫ (R.H.map f)⟦(n : ℤ)⟧' = R.real (e.comp (Ext.mk₀ f) (add_zero n)) := by
  rw [R.real_comp, R.real_mk₀]
  exact (ShiftedHom.comp_mk₀ (R.real e) ((0 : ℕ) : ℤ) (by simp) (R.H.map f)).symm

variable {S : ShortComplex A} (hS : S.ShortExact)

include hS in
theorem contra (Y : A) :
    ((∀ n, P R S.X₃ Y n) → (∀ n, P R S.X₁ Y n) → ∀ n, P R S.X₂ Y n) ∧
    ((∀ n, P R S.X₂ Y n) → (∀ n, P R S.X₁ Y n) → ∀ n, P R S.X₃ Y n) := by
  have hT := R.distinguished hS
  let f : ∀ n, Ext.{0} S.X₃ Y n →+ Ext.{0} S.X₂ Y n := fun n => (Ext.mk₀ S.g).precomp Y (zero_add n)
  let g : ∀ n, Ext.{0} S.X₂ Y n →+ Ext.{0} S.X₁ Y n := fun n => (Ext.mk₀ S.f).precomp Y (zero_add n)
  let d : ∀ n, Ext.{0} S.X₁ Y n →+ Ext.{0} S.X₃ Y (n + 1) := fun n => hS.extClass.precomp Y (show 1 + n = n + 1 by omega)
  let N : A → ℕ → Type := fun X n => (R.H.obj X ⟶ (R.H.obj Y)⟦(n : ℤ)⟧)
  let f' : ∀ n, N S.X₃ n →+ N S.X₂ n := fun n => Preadditive.leftComp _ (R.H.map S.g)
  let g' : ∀ n, N S.X₂ n →+ N S.X₁ n := fun n => Preadditive.leftComp _ (R.H.map S.f)
  let d' : ∀ n, N S.X₁ n →+ N S.X₃ (n + 1) := fun n =>
    AddMonoidHom.mk' (fun x => ShiftedHom.comp (R.real hS.extClass) x (by push_cast; rfl)) (fun x y => ShiftedHom.comp_add _ _ _ _)
  let i : ∀ X n, Ext.{0} X Y n →+ N X n := fun X n => R.real
  have cf : ∀ n x, f' n (i _ n x) = i _ n (f n x) := fun n x => rl R S.g x
  have cg : ∀ n x, g' n (i _ n x) = i _ n (g n x) := fun n x => rl R S.f x
  have cd : ∀ n x, d' n (i _ n x) = i _ (n + 1) (d n x) := fun n x => (R.real_comp hS.extClass x (show 1 + n = n + 1 by omega)).symm
  have e1 : ∀ n, Function.Exact (f n) (g n) := fun n =>
    (ShortComplex.ab_exact_iff_function_exact _).1 (Ext.contravariant_sequence_exact₂' hS Y n)
  have e2 : ∀ n, Function.Exact (g n) (d n) := fun n =>
    (ShortComplex.ab_exact_iff_function_exact _).1 (Ext.contravariant_sequence_exact₁' hS Y n (n + 1) (by omega))
  have e3 : ∀ n, Function.Exact (d n) (f (n + 1)) := fun n =>
    (ShortComplex.ab_exact_iff_function_exact _).1 (Ext.contravariant_sequence_exact₃' hS Y n (n + 1) (by omega))
  have e1' : ∀ n, Function.Exact (f' n) (g' n) := fun n x => y1 hT _ n x
  have e2' : ∀ n, Function.Exact (g' n) (d' n) := fun n x => y2 hT _ n ((n + 1 : ℕ) : ℤ) (by push_cast; rfl) x
  have e3' : ∀ n, Function.Exact (d' n) (f' (n + 1)) := fun n x => y3 hT _ n ((n + 1 : ℕ) : ℤ) (by push_cast; rfl) x
  exact ⟨fun h3 h1 => mid f g d f' g' d' (i _) (i _) (i _) cf cg cd e1 e2 e3 e1' e2' e3' (P0 R _ _) h3 h1,
    fun h2 h1 => fst f g d f' g' d' (i _) (i _) (i _) cf cg cd e1 e2 e3 e1' e2' e3' (P0 R _ _) h2 h1⟩

include hS in
theorem cov (W : A) :
    ((∀ n, P R W S.X₁ n) → (∀ n, P R W S.X₃ n) → ∀ n, P R W S.X₂ n) ∧
    ((∀ n, P R W S.X₂ n) → (∀ n, P R W S.X₃ n) → ∀ n, P R W S.X₁ n) := by
  have hT := R.distinguished hS
  let f : ∀ n, Ext.{0} W S.X₁ n →+ Ext.{0} W S.X₂ n := fun n => (Ext.mk₀ S.f).postcomp W (add_zero n)
  let g : ∀ n, Ext.{0} W S.X₂ n →+ Ext.{0} W S.X₃ n := fun n => (Ext.mk₀ S.g).postcomp W (add_zero n)
  let d : ∀ n, Ext.{0} W S.X₃ n →+ Ext.{0} W S.X₁ (n + 1) := fun n => hS.extClass.postcomp W rfl
  let N : A → ℕ → Type := fun X n => (R.H.obj W ⟶ (R.H.obj X)⟦(n : ℤ)⟧)
  let f' : ∀ n, N S.X₁ n →+ N S.X₂ n := fun n => Preadditive.rightComp _ ((R.H.map S.f)⟦(n : ℤ)⟧')
  let g' : ∀ n, N S.X₂ n →+ N S.X₃ n := fun n => Preadditive.rightComp _ ((R.H.map S.g)⟦(n : ℤ)⟧')
  let d' : ∀ n, N S.X₃ n →+ N S.X₁ (n + 1) := fun n =>
    AddMonoidHom.mk' (fun x => ShiftedHom.comp x (R.real hS.extClass) (by push_cast; omega)) (fun x y => ShiftedHom.add_comp _ _ _ _)
  let i : ∀ X n, Ext.{0} W X n →+ N X n := fun X n => R.real
  have cf : ∀ n x, f' n (i _ n x) = i _ n (f n x) := fun n x => rr R S.f x
  have cg : ∀ n x, g' n (i _ n x) = i _ n (g n x) := fun n x => rr R S.g x
  have cd : ∀ n x, d' n (i _ n x) = i _ (n + 1) (d n x) := fun n x => (R.real_comp x hS.extClass (show n + 1 = n + 1 from rfl)).symm
  have e1 : ∀ n, Function.Exact (f n) (g n) := fun n =>
    (ShortComplex.ab_exact_iff_function_exact _).1 (Ext.covariant_sequence_exact₂' W hS n)
  have e2 : ∀ n, Function.Exact (g n) (d n) := fun n =>
    (ShortComplex.ab_exact_iff_function_exact _).1 (Ext.covariant_sequence_exact₃' W hS n (n + 1) rfl)
  have e3 : ∀ n, Function.Exact (d n) (f (n + 1)) := fun n =>
    (ShortComplex.ab_exact_iff_function_exact _).1 (Ext.covariant_sequence_exact₁' W hS n (n + 1) rfl)
  have e1' : ∀ n, Function.Exact (f' n) (g' n) := fun n x => c1 hT _ n x
  have e2' : ∀ n, Function.Exact (g' n) (d' n) := fun n x => c2 hT _ n ((n + 1 : ℕ) : ℤ) (by push_cast; omega) x
  have e3' : ∀ n, Function.Exact (d' n) (f' (n + 1)) := fun n x => c3 hT _ n ((n + 1 : ℕ) : ℤ) (by push_cast; omega) x
  exact ⟨fun h1 h3 => mid f g d f' g' d' (i _) (i _) (i _) cf cg cd e1 e2 e3 e1' e2' e3' (P0 R _ _) h1 h3,
    fun h2 h3 => fst f g d f' g' d' (i _) (i _) (i _) cf cg cd e1 e2 e3 e1' e2' e3' (P0 R _ _) h2 h3⟩
end dev

section final
variable {A : Type 1} [Category.{0} A] [Abelian A]
  {B : Type 1} [Category.{0} B] [Abelian B] {Z : Type 1} [Category.{0} Z] [Abelian Z]

/-- a morphism which becomes invertible on U is a composite of an epimorphism and a monomorphism with kernel and cokernel from Z -/
theorem cut (j : ExactFun A B) (i : Z ⥤ A) (hs : ∀ F : A, IsZero (j.F.obj F) → ∃ G : Z, Nonempty (i.obj G ≅ F))
    {M N : A} (c : M ⟶ N) (hc : IsIso (j.F.map c)) :
    ∃ (G1 G2 : Z) (I : A) (a : i.obj G1 ⟶ M) (b : M ⟶ I) (a' : I ⟶ N) (b' : N ⟶ i.obj G2) (w : a ≫ b = 0) (w' : a' ≫ b' = 0),
      (ShortComplex.mk a b w).ShortExact ∧ (ShortComplex.mk a' b' w').ShortExact := by
  have := j.add
  have := j.lim
  have := j.colim
  have hK : IsZero (j.F.obj (kernel c)) := by
    refine IsZero.of_mono_eq_zero (j.F.map (kernel.ι c)) ?_
    rw [← cancel_mono (j.F.map c), ← Functor.map_comp, kernel.condition, Functor.map_zero, Limits.zero_comp]
  have hC : IsZero (j.F.obj (cokernel c)) := by
    refine IsZero.of_epi_eq_zero (j.F.map (cokernel.π c)) ?_
    rw [← cancel_epi (j.F.map c), ← Functor.map_comp, cokernel.condition, Functor.map_zero, Limits.comp_zero]
  obtain ⟨G1, ⟨u⟩⟩ := hs _ hK
  obtain ⟨G2, ⟨v⟩⟩ := hs _ hC
  have w0 : kernel.ι c ≫ factorThruImage c = 0 := by
    rw [← cancel_mono (Limits.image.ι c), Category.assoc, Limits.image.fac, kernel.condition, Limits.zero_comp]
  have w0' : Limits.image.ι c ≫ cokernel.π c = 0 := by
    rw [← cancel_epi (factorThruImage c), Limits.image.fac_assoc, cokernel.condition, Limits.comp_zero]
  have k : IsLimit (KernelFork.ofι (kernel.ι c) w0) :=
    KernelFork.IsLimit.ofι' _ _ fun {W} t ht => ⟨kernel.lift c t (by
      rw [← Limits.image.fac c, reassoc_of% ht, Limits.zero_comp]), kernel.lift_ι _ _ _⟩
  have k' : IsColimit (CokernelCofork.ofπ (cokernel.π c) w0') :=
    CokernelCofork.IsColimit.ofπ' _ _ fun {W} t ht => ⟨cokernel.desc c t (by
      rw [← Limits.image.fac c, Category.assoc, ht, Limits.comp_zero]), cokernel.π_desc _ _ _⟩
  refine ⟨G1, G2, image c, u.hom ≫ kernel.ι c, factorThruImage c, Limits.image.ι c, cokernel.π c ≫ v.inv,
    by rw [Category.assoc, w0, Limits.comp_zero], by rw [reassoc_of% w0', Limits.zero_comp], ?_, ?_⟩
  · have h : (ShortComplex.mk _ _ w0).ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ k }
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ w0) u.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)) h
  · have h : (ShortComplex.mk _ _ w0').ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ k' }
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ w0') (Iso.refl _) (Iso.refl _) v.symm (by simp) (by simp)) h
end final

theorem mainthm
      (A : Type 1) [Category.{0} A] [Abelian A] [HasExt.{0} A]
      (D : Type 1) [Category.{0} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
      [Pretriangulated D]
      (AU : Type 1) [Category.{0} AU] [Abelian AU] [HasExt.{0} AU]
      (DU : Type 1) [Category.{0} DU] [Preadditive DU] [HasZeroObject DU] [HasShift DU ℤ]
      [∀ n : ℤ, (shiftFunctor DU n).Additive] [Pretriangulated DU]
      (AZ : Type 1) [Category.{0} AZ] [Abelian AZ] [HasExt.{0} AZ]
      (DZ : Type 1) [Category.{0} DZ] [Preadditive DZ] [HasZeroObject DZ] [HasShift DZ ℤ]
      [∀ n : ℤ, (shiftFunctor DZ n).Additive] [Pretriangulated DZ]
      (R : Realization A D) (RU : Realization AU DU) (RZ : Realization AZ DZ) (hG : Nonempty (Gluing R RU RZ))
      (hU : Beilinson RU) (hZ : Beilinson RZ) : Beilinson R := by
  obtain ⟨G⟩ := hG
  -- pushforwards from U and extensions by zero
  have hst : ∀ (F : A) (E : AU) (n : ℕ), P R F (G.jst.F.obj E) n := by
    intro F E n
    refine (Function.Bijective.of_comp_iff' (G.adjst_bijective F E n) _).1 ?_
    have h := (hU _ _ n).comp (adjR (ofExact G.jre) (ofExact G.jst) G.adjst F E n)
    refine (congrArg Function.Bijective (funext fun e => ?_)).mp h
    refine (rr RU (G.adjst.counit.app E) (G.jre.ext e)).symm.trans ?_
    exact congrArg (fun t => t ≫ (shiftFunctor DU (n : ℤ)).map (RU.H.map (G.adjst.counit.app E))) (G.jreD_real e).symm
  have hsh : ∀ (F : AU) (E : A) (n : ℕ), P R (G.jsh.F.obj F) E n := by
    intro F E n
    refine (Function.Bijective.of_comp_iff' (G.adjsh_bijective F E n) _).1 ?_
    have h := (hU _ _ n).comp (adjL (ofExact G.jsh) (ofExact G.jre) G.adjsh F E n)
    refine (congrArg Function.Bijective (funext fun e => ?_)).mp h
    refine (rl RU (G.adjsh.unit.app F) (G.jre.ext e)).symm.trans ?_
    exact congrArg (fun t => RU.H.map (G.adjsh.unit.app F) ≫ t) (G.jreD_real e).symm
  -- objects from Z
  have hcomp : ∀ (F E : AZ) (n : ℕ), Function.Bijective (fun e : Ext.{0} F E n => R.real (G.inc.ext e)) := by
    intro F E n
    refine (congrArg Function.Bijective (funext fun e => ?_)).mp ((G.incD_bijective F E n).comp (hZ F E n))
    exact G.incD_real e
  have hfull : ∀ (F E : AZ) (u : G.inc.F.obj F ⟶ G.inc.F.obj E), ∃ v : F ⟶ E, G.inc.F.map v = u := by
    intro F E u
    obtain ⟨e, he⟩ := (hcomp F E 0).2 (R.real (Ext.mk₀ u))
    have h1 := (P0 R _ _).1 he
    obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective F E).2 e
    exact ⟨v, (Ext.mk₀_bijective _ _).1 (((ofExact G.inc).mk0 v).symm.trans h1)⟩
  have hinc : ∀ (F E : AZ) (n : ℕ), P R (G.inc.F.obj F) (G.inc.F.obj E) n := by
    intro F E n
    have hsurj : Function.Surjective (fun e : Ext.{0} F E n => G.inc.ext e) := by
      intro e
      have := G.toId_iso F
      have := G.toId_iso E
      have := G.toPhi_iso F
      have := G.toPhi_iso E
      obtain ⟨u, hu⟩ := hfull F _ (inv (G.toId.app (G.inc.F.obj F)) ≫ G.toPhi.app (G.inc.F.obj F))
      obtain ⟨v, hv⟩ := hfull _ E (inv (G.toPhi.app (G.inc.F.obj E)) ≫ G.toId.app (G.inc.F.obj E))
      have n1 := extnat (ofExact G.T) idMap G.toId n e
      have n2 := extnat (ofExact G.T) (compMap (ofExact G.Phi) (ofExact G.inc)) G.toPhi n e
      refine ⟨((Ext.mk₀ u).comp (G.Phi.ext e) (zero_add n)).comp (Ext.mk₀ v) (add_zero n), ?_⟩
      refine ((ofExact G.inc).comp _ _ _).trans ?_
      refine (congrArg₂ (fun a b => Ext.comp a b (add_zero n)) ((ofExact G.inc).comp _ _ _) ((ofExact G.inc).mk0 v)).trans ?_
      refine (congrArg (fun a => Ext.comp (Ext.comp a ((ofExact G.inc).φ (G.Phi.ext e)) (zero_add n))
        (Ext.mk₀ (G.inc.F.map v)) (add_zero n)) ((ofExact G.inc).mk0 u)).trans ?_
      rw [hu, hv, ← Ext.mk₀_comp_mk₀]
      refine (congrArg (fun a => Ext.comp a (Ext.mk₀ _) (add_zero n)) ((Ext.comp_assoc_of_second_deg_zero _ _ _ _).trans
        (congrArg (fun a => Ext.comp (Ext.mk₀ _) a (zero_add n)) n2))).trans ?_
      refine (congrArg (fun a => Ext.comp a _ (add_zero n)) (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm).trans ?_
      refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
      refine (congrArg (fun a => Ext.comp _ a (add_zero n)) (Ext.mk₀_comp_mk₀ _ _)).trans ?_
      rw [IsIso.hom_inv_id_assoc]
      refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
      refine (congrArg (fun a => Ext.comp _ a (zero_add n)) n1.symm).trans ?_
      refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
      rw [IsIso.inv_hom_id]
      exact Ext.mk₀_id_comp e
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨x, rfl⟩ := hsurj x
      obtain ⟨y, rfl⟩ := hsurj y
      exact congrArg _ ((hcomp F E n).1 hxy)
    · intro y
      obtain ⟨x, hx⟩ := (hcomp F E n).2 y
      exact ⟨_, hx⟩
  -- devissage in the first variable
  have h1 : ∀ (F : A) (E : AZ) (n : ℕ), P R F (G.inc.F.obj E) n := by
    intro F E
    have hc : IsIso (G.jre.F.map (G.adjsh.counit.app F)) := by
      have := G.unit_iso (G.jre.F.obj F)
      have h := G.adjsh.right_triangle_components F
      exact ⟨G.adjsh.unit.app (G.jre.F.obj F), by
        rw [← cancel_epi (G.adjsh.unit.app (G.jre.F.obj F)), reassoc_of% h]
        exact (Category.comp_id _).symm, h⟩
    obtain ⟨G1, G2, I, a, b, a', b', w, w', s1, s2⟩ := cut G.jre G.inc.F G.supported _ hc
    have hI := (contra R s1 (G.inc.F.obj E)).2 (hsh _ _) (hinc G1 E)
    exact (contra R s2 (G.inc.F.obj E)).1 (hinc G2 E) hI
  -- devissage in the second variable
  intro F E
  have hc : IsIso (G.jre.F.map (G.adjst.unit.app E)) := by
    have := G.counit_iso (G.jre.F.obj E)
    have h := G.adjst.left_triangle_components E
    exact ⟨G.adjst.counit.app (G.jre.F.obj E), h, by
      rw [← cancel_mono (G.adjst.counit.app (G.jre.F.obj E)), Category.assoc, h, Category.id_comp]
      exact Category.comp_id _⟩
  obtain ⟨G1, G2, I, a, b, a', b', w, w', s1, s2⟩ := cut G.jre G.inc.F G.supported _ hc
  have hI := (cov R s2 F).2 (hst F _) (h1 F G2)
  exact (cov R s1 F).1 (h1 F G1) hI

end Aux449322

theorem OMA.solution : type_of% @OMA.S_mo_449322.main := Aux449322.mainthm
