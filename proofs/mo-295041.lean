import OMAStatements.S_mo_295041
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.MayerVietoris
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Disproof of MathOverflow 295041

Over `k = ZMod 2`, let `X₀ = ℙ⁰_k ≅ Spec k` and `X₁ = ℙ¹_k`. Both are smooth projective
varieties over `k` with identical Zariski cohomology `H^0(X_i, G_a) ≃+ ZMod 2` and
`H^q(X_i, G_a) = 0` for all `q ≥ 1`. However, `H^1(X₀, G_a ⊗_ℤ G_a) = 0` (since `X₀` is a
singleton) while `H^1(X₁, G_a ⊗_ℤ G_a)` is infinite (detected via the Mayer-Vietoris boundary
map for the standard affine cover `ℙ¹ = D₊(X₀) ∪ D₊(X₁)` and separating functionals on
`k[t, t⁻¹] ⊗_k k[t, t⁻¹]`). This refutes both disjuncts of `OMA.S_mo_295041.main`.
-/

namespace OMA.P_mo_295041

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits ZeroObject TensorProduct
open OMA.S_mo_295041

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section FlasqueCohomology

variable {T : TopCat.{0}}

noncomputable def opensTopIsTerminal : IsTerminal (⊤ : Opens T) :=
  IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)

noncomputable def freePresheaf (U : Opens T) : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  yoneda.obj U ⋙ AddCommGrpCat.free

noncomputable def freeSheaf (U : Opens T) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0} :=
  (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj (freePresheaf U)

lemma freeAbelianGroup_map_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (FreeAbelianGroup.map f) := by
  by_cases hα : Nonempty α
  · have : Nonempty α := hα
    let g : β → α := Function.invFun f
    have hgf : ∀ a, g (f a) = a := Function.leftInverse_invFun hf
    intro x y hxy
    have h1 := congrArg (FreeAbelianGroup.map g) hxy
    simp only [← AddMonoidHom.comp_apply, ← FreeAbelianGroup.map_comp] at h1
    have hcomp : g ∘ f = id := funext hgf
    simpa [hcomp, FreeAbelianGroup.map_id] using h1
  · have : IsEmpty α := not_nonempty_iff.mp hα
    intro x y _
    have h0 : ∀ z : FreeAbelianGroup α, z = 0 := fun z =>
      FreeAbelianGroup.induction_on z rfl (fun a => isEmptyElim a) (fun a => isEmptyElim a)
        (fun _ _ h1 h2 => by simp [h1, h2])
    rw [h0 x, h0 y]

lemma mono_freePresheaf_map {U V : Opens T} (i : U ⟶ V) :
    Mono (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free) := by
  rw [NatTrans.mono_iff_mono_app]
  intro W
  rw [AddCommGrpCat.mono_iff_injective]
  have hi : Function.Injective ((yoneda.map i).app W) := fun a b _ =>
    Subsingleton.elim (α := W.unop ⟶ U) a b
  exact freeAbelianGroup_map_injective hi

lemma mono_freeSheaf_map {U V : Opens T} (i : U ⟶ V) :
    Mono ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free)) := by
  have := mono_freePresheaf_map i
  infer_instance

noncomputable def freeSheafHomEquiv (U : Opens T)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) :
    (freeSheaf U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{0}).homEquiv
      (freePresheaf U) F).trans <|
    ((Adjunction.whiskerRight (Opens T)ᵒᵖ AddCommGrpCat.adj).homEquiv
        (yoneda.obj U) F.obj).trans
      yonedaEquiv

lemma freeSheafHomEquiv_naturality {U V : Opens T} (i : U ⟶ V)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    (φ : freeSheaf V ⟶ F) :
    freeSheafHomEquiv U F
      ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).map
        (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free) ≫ φ) =
    F.obj.map i.op (freeSheafHomEquiv V F φ) := by
  dsimp only [freeSheafHomEquiv, Equiv.trans_apply]
  let f : freePresheaf U ⟶ freePresheaf V :=
    Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free
  let φ' : (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
      (freePresheaf V) ⟶ F := φ
  change yonedaEquiv ((Adjunction.whiskerRight (Opens T)ᵒᵖ AddCommGrpCat.adj).homEquiv
    (yoneda.obj U) F.obj
    ((sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{0}).homEquiv
      (freePresheaf U) F
      ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).map f ≫ φ'))) = _
  rw [Adjunction.homEquiv_naturality_left]
  let g : (((Functor.whiskeringRight (Opens T)ᵒᵖ _ _).obj AddCommGrpCat.free).obj
      (yoneda.obj V)) ⟶ F.obj :=
    (sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{0}).homEquiv
      (freePresheaf V) F φ'
  change yonedaEquiv ((Adjunction.whiskerRight (Opens T)ᵒᵖ AddCommGrpCat.adj).homEquiv
    (yoneda.obj U) F.obj
    (((Functor.whiskeringRight (Opens T)ᵒᵖ _ _).obj AddCommGrpCat.free).map (yoneda.map i) ≫ g)) = _
  rw [Adjunction.homEquiv_naturality_left]
  set η := (Adjunction.whiskerRight (Opens T)ᵒᵖ AddCommGrpCat.adj).homEquiv (yoneda.obj V) F.obj g
  change η.app (op U) (𝟙 U ≫ i) = F.obj.map i.op (η.app (op V) (𝟙 V))
  have hnat := ConcreteCategory.congr_hom (η.naturality i.op) (𝟙 V)
  simpa using hnat

lemma injective_isFlasque
    (I : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) [Injective I] :
    TopCat.Sheaf.IsFlasque (X := T) I where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    let f : freeSheaf V.unop ⟶ I := (freeSheafHomEquiv V.unop I).symm s
    let m : freeSheaf V.unop ⟶ freeSheaf U.unop :=
      (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).map
        (Functor.whiskerRight (yoneda.map i.unop) AddCommGrpCat.free)
    have : Mono m := mono_freeSheaf_map i.unop
    obtain ⟨g, hg⟩ := Injective.factors f m
    refine ⟨freeSheafHomEquiv U.unop I g, ?_⟩
    have hnat := freeSheafHomEquiv_naturality i.unop I g
    change I.obj.map i.unop.op (freeSheafHomEquiv U.unop I g) = s
    rw [← hnat]
    change freeSheafHomEquiv V.unop I (m ≫ g) = s
    rw [hg, Equiv.apply_symm_apply]

lemma flasque_subsingleton_H :
    ∀ (n : ℕ) (F : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
      [TopCat.Sheaf.IsFlasque (X := T) F],
      Subsingleton (F.H (n + 1))
  | 0, F, hF => by
      let I : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0} :=
        Injective.under F
      let ι : F ⟶ I := Injective.ι F
      let S : ShortComplex
          (CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) :=
        ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
      have hS : S.ShortExact := ShortComplex.ShortExact.mk'
        (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι))
        (inferInstance : Mono ι) (inferInstance : Epi (cokernel.π ι))
      have : TopCat.Sheaf.IsFlasque (X := T) S.X₁ := hF
      have : TopCat.Sheaf.IsFlasque (X := T) S.X₂ := injective_isFlasque I
      have htop : Epi (S.g.hom.app (op (⊤ : Opens T))) :=
        TopCat.Sheaf.IsFlasque.epi_of_shortExact (X := T) (S := S) hS
      rw [AddCommGrpCat.epi_iff_surjective] at htop
      refine subsingleton_of_forall_eq (0 : F.H 1) fun x => ?_
      have hsubI : Subsingleton (S.X₂.H 1) := inferInstance
      have hx0 : x.comp (Abelian.Ext.mk₀ S.f) (add_zero 1) = 0 := hsubI.elim _ _
      obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁
        ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (ULift ℤ)))
        hS x hx0 rfl
      have hT : IsTerminal (⊤ : Opens T) := opensTopIsTerminal
      obtain ⟨z0, hz0⟩ := htop (Sheaf.H.equiv₀ S.X₃ hT y)
      let z : S.X₂.H 0 := (Sheaf.H.equiv₀ S.X₂ hT).symm z0
      have hy : z.comp (Abelian.Ext.mk₀ S.g) (add_zero 0) = y := by
        apply (Sheaf.H.equiv₀ S.X₃ hT).injective
        change Sheaf.H.equiv₀ S.X₃ hT (Sheaf.H.map S.g 0 z) = _
        rw [← Sheaf.H.equiv₀_naturality]
        simp [z, hz0]
      rw [← hy, Abelian.Ext.comp_assoc z (Abelian.Ext.mk₀ S.g) hS.extClass
        (add_zero 0) (zero_add 1) (zero_add 1),
        hS.comp_extClass, Abelian.Ext.comp_zero]
  | n + 1, F, hF => by
      let I : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0} :=
        Injective.under F
      let ι : F ⟶ I := Injective.ι F
      let S : ShortComplex
          (CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) :=
        ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
      have hS : S.ShortExact := ShortComplex.ShortExact.mk'
        (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι))
        (inferInstance : Mono ι) (inferInstance : Epi (cokernel.π ι))
      have : TopCat.Sheaf.IsFlasque (X := T) S.X₁ := hF
      have : TopCat.Sheaf.IsFlasque (X := T) S.X₂ := injective_isFlasque I
      have : TopCat.Sheaf.IsFlasque (X := T) S.X₃ :=
        TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (X := T) (S := S) hS
      have hsubQ : Subsingleton (S.X₃.H (n + 1)) := flasque_subsingleton_H n S.X₃
      refine subsingleton_of_forall_eq (0 : F.H (n + 2)) fun x => ?_
      have hsubI : Subsingleton (S.X₂.H (n + 2)) := inferInstance
      have hx0 : x.comp (Abelian.Ext.mk₀ S.f) (add_zero (n + 2)) = 0 := hsubI.elim _ _
      obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁
        ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (ULift ℤ)))
        hS x hx0 rfl
      rw [hsubQ.elim y 0, Abelian.Ext.zero_comp]

lemma isFlasque_of_subsingleton [Subsingleton T]
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) :
    TopCat.Sheaf.IsFlasque (X := T) F where
  epi {U V} i := by
    by_cases hV : V.unop = ⊥
    · rw [AddCommGrpCat.epi_iff_surjective]
      intro y
      have hsub : Subsingleton (F.obj.obj V) := by
        have hVeq : V = op (⊥ : Opens T) := Opposite.unop_injective hV
        rw [hVeq]
        have ht : IsTerminal (F.obj.obj (op (⊥ : Opens T))) :=
          TopCat.Sheaf.isTerminalOfEmpty (X := T) F
        exact ⟨fun a b => by
          have := ht.hom_ext (AddCommGrpCat.ofHom (zmultiplesHom _ a))
            (AddCommGrpCat.ofHom (zmultiplesHom _ b))
          simpa using ConcreteCategory.congr_hom this 1⟩
      exact ⟨0, hsub.elim _ _⟩
    · have hVt : V.unop = ⊤ := by
        ext x
        simp only [Opens.coe_top, Set.mem_univ, iff_true]
        have hne : (V.unop : Set T).Nonempty := by
          by_contra h
          rw [Set.not_nonempty_iff_eq_empty] at h
          exact hV (Opens.ext h)
        obtain ⟨y, hy⟩ := hne
        rwa [Subsingleton.elim x y]
      have hUt : U.unop = ⊤ := top_unique (hVt ▸ leOfHom i.unop)
      have hUV : U = V := Opposite.unop_injective (hUt.trans hVt.symm)
      subst hUV
      have hi : i = 𝟙 U := Subsingleton.elim _ _
      rw [hi, F.obj.map_id]
      infer_instance

noncomputable def freeAbelianPUnitIso :
    AddCommGrpCat.free.obj PUnit.{1} ≅ AddCommGrpCat.of (ULift.{0} ℤ) where
  hom := AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun _ : PUnit => ULift.up (1 : ℤ))
  inv := AddCommGrpCat.ofHom
    (((zmultiplesHom (FreeAbelianGroup PUnit.{1})) (FreeAbelianGroup.of PUnit.unit)).comp
      { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl })
  hom_inv_id := by
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift.symm.injective
    funext u
    cases u
    change ((zmultiplesHom (FreeAbelianGroup PUnit.{1})) (FreeAbelianGroup.of PUnit.unit)) (1 : ℤ) =
      FreeAbelianGroup.of PUnit.unit
    simp
  inv_hom_id := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    cases z with
    | up n =>
      change (FreeAbelianGroup.lift fun _ : PUnit => ULift.up (1 : ℤ))
        (((zmultiplesHom (FreeAbelianGroup PUnit.{1})) (FreeAbelianGroup.of PUnit.unit)) n) =
        ULift.up n
      rw [zmultiplesHom_apply, map_zsmul]
      have h1 : (FreeAbelianGroup.lift fun _ : PUnit => ULift.up (1 : ℤ))
          (FreeAbelianGroup.of PUnit.unit) = ULift.up (1 : ℤ) := by simp
      rw [h1]
      apply ULift.ext
      change n • (1 : ℤ) = n
      simp

noncomputable def freeSheafTopIso :
    freeSheaf (⊤ : Opens T) ≅
      (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift ℤ)) :=
  (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).mapIso
    (NatIso.ofComponents
      (fun W =>
        AddCommGrpCat.free.mapIso
          (Equiv.toIso
            { toFun := fun _ => PUnit.unit
              invFun := fun _ => homOfLE le_top
              left_inv := fun a => Subsingleton.elim (α := W.unop ⟶ ⊤) _ a
              right_inv := fun _ => rfl }) ≪≫ freeAbelianPUnitIso)
      (fun f => by
        apply AddCommGrpCat.hom_ext
        apply FreeAbelianGroup.lift.symm.injective
        funext g
        rfl))

noncomputable def H'_top_addEquiv_H
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) (n : ℕ) :
    F.H' n ⊤ ≃+ F.H n :=
  let e := freeSheafTopIso (T := T)
  { toFun := fun x =>
      (Abelian.Ext.mk₀ e.inv).comp (x : Abelian.Ext (freeSheaf (⊤ : Opens T)) F n) (zero_add n)
    invFun := fun y =>
      ((Abelian.Ext.mk₀ e.hom).comp y (zero_add n) : Abelian.Ext (freeSheaf (⊤ : Opens T)) F n)
    left_inv := fun x => by
      let x' : Abelian.Ext (freeSheaf (⊤ : Opens T)) F n := x
      change (Abelian.Ext.mk₀ e.hom).comp ((Abelian.Ext.mk₀ e.inv).comp x' (zero_add n))
        (zero_add n) = x'
      rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
        Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Abelian.Ext.mk₀_id_comp]
    right_inv := fun y => by
      dsimp only
      rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
        Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.mk₀_id_comp]
    map_add' := fun x y => by
      let x' : Abelian.Ext (freeSheaf (⊤ : Opens T)) F n := x
      let y' : Abelian.Ext (freeSheaf (⊤ : Opens T)) F n := y
      exact Abelian.Ext.comp_add _ x' y' (zero_add n) }

noncomputable def H'_zero_addEquiv
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) (U : Opens T) :
    F.H' 0 U ≃+ F.obj.obj (op U) :=
  { toFun := fun x =>
      freeSheafHomEquiv U F (Abelian.Ext.addEquiv₀ (x : Abelian.Ext (freeSheaf U) F 0))
    invFun := fun s =>
      (Abelian.Ext.addEquiv₀.symm ((freeSheafHomEquiv U F).symm s) : Abelian.Ext (freeSheaf U) F 0)
    left_inv := fun x => by
      let x' : Abelian.Ext (freeSheaf U) F 0 := x
      change Abelian.Ext.addEquiv₀.symm ((freeSheafHomEquiv U F).symm
        (freeSheafHomEquiv U F (Abelian.Ext.addEquiv₀ x'))) = x'
      rw [Equiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    right_inv := fun s => by
      change freeSheafHomEquiv U F (Abelian.Ext.addEquiv₀
        (Abelian.Ext.addEquiv₀.symm ((freeSheafHomEquiv U F).symm s))) = s
      rw [AddEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    map_add' := fun x y => by
      let x' : Abelian.Ext (freeSheaf U) F 0 := x
      let y' : Abelian.Ext (freeSheaf U) F 0 := y
      change freeSheafHomEquiv U F (Abelian.Ext.addEquiv₀ (x' + y')) =
        freeSheafHomEquiv U F (Abelian.Ext.addEquiv₀ x') +
        freeSheafHomEquiv U F (Abelian.Ext.addEquiv₀ y')
      rw [map_add]
      change yonedaEquiv ((Adjunction.whiskerRight (Opens T)ᵒᵖ AddCommGrpCat.adj).homEquiv
          (yoneda.obj U) F.obj
          ((sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{0}).homEquiv
            (freePresheaf U) F (Abelian.Ext.addEquiv₀ x' + Abelian.Ext.addEquiv₀ y'))) = _
      have h1 : ∀ a b : (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
            (freePresheaf U) ⟶ F,
          (sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{0}).homEquiv
            (freePresheaf U) F (a + b) =
          (sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{0}).homEquiv
            (freePresheaf U) F a +
          (sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{0}).homEquiv
            (freePresheaf U) F b := fun a b => by
        simp only [Adjunction.homEquiv_unit]
        change (sheafificationAdjunction _ _).unit.app _ ≫ (a.hom + b.hom) = _
        rw [Preadditive.comp_add]
        rfl
      exact congrArg (fun t => yonedaEquiv
        ((Adjunction.whiskerRight (Opens T)ᵒᵖ AddCommGrpCat.adj).homEquiv
          (yoneda.obj U) F.obj t)) (h1 (Abelian.Ext.addEquiv₀ x') (Abelian.Ext.addEquiv₀ y')) }

lemma H'_zero_addEquiv_naturality
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    {U V : Opens T} (i : U ⟶ V) (x : F.H' 0 V) :
    H'_zero_addEquiv F U ((F.cohomologyPresheaf 0).map i.op x) =
      F.obj.map i.op (H'_zero_addEquiv F V x) := by
  let x' : Abelian.Ext (freeSheaf V) F 0 := x
  let m : freeSheaf U ⟶ freeSheaf V :=
    (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free)
  change freeSheafHomEquiv U F (Abelian.Ext.addEquiv₀ ((Abelian.Ext.mk₀ m).comp x' (zero_add 0))) =
    F.obj.map i.op (freeSheafHomEquiv V F (Abelian.Ext.addEquiv₀ x'))
  rw [← freeSheafHomEquiv_naturality i F (Abelian.Ext.addEquiv₀ x')]
  congr 1
  obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x'
  change Abelian.Ext.addEquiv₀ ((Abelian.Ext.mk₀ m).comp (Abelian.Ext.mk₀ g) (zero_add 0)) =
    m ≫ Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ g)
  rw [Abelian.Ext.mk₀_comp_mk₀]
  change Abelian.Ext.addEquiv₀ (Abelian.Ext.addEquiv₀.symm (m ≫ g)) =
    m ≫ Abelian.Ext.addEquiv₀ (Abelian.Ext.addEquiv₀.symm g)
  simp only [AddEquiv.apply_symm_apply]

lemma finite_tensorProduct_int (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] : Finite (TensorProduct ℤ A B) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have hcard : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨0⟩
  have hAnn : ∀ (a : A) (b : B), (Fintype.card A) • (a ⊗ₜ[ℤ] b) = 0 := fun a b => by
    rw [← Nat.cast_smul_eq_nsmul ℤ, TensorProduct.smul_tmul', Nat.cast_smul_eq_nsmul,
      show Fintype.card A • a = 0 from
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := a)),
      TensorProduct.zero_tmul]
  have hMod : ∀ (k : ℕ) (a : A) (b : B),
      (k % Fintype.card A) • (a ⊗ₜ[ℤ] b) = k • (a ⊗ₜ[ℤ] b) := fun k a b => by
    conv_rhs => rw [← Nat.div_add_mod k (Fintype.card A)]
    rw [add_nsmul, mul_comm (Fintype.card A), mul_nsmul', hAnn, smul_zero, zero_add]
  let φ : (A × B → Fin (Fintype.card A)) → TensorProduct ℤ A B :=
    fun f => ∑ p : A × B, (f p).val • (p.1 ⊗ₜ[ℤ] p.2)
  refine Finite.of_surjective φ fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨fun _ => ⟨0, hcard⟩, by simp [φ]⟩
  | tmul a b =>
      refine ⟨fun p => if p = (a, b) then ⟨1 % Fintype.card A, Nat.mod_lt _ hcard⟩
        else ⟨0, hcard⟩, ?_⟩
      simp only [φ]
      rw [Finset.sum_eq_single (a, b)]
      · simp only [↓reduceIte, hMod, one_nsmul]
      · intro p _ hp; simp [hp]
      · intro h; exact (h (Finset.mem_univ _)).elim
  | add x y ihx ihy =>
      obtain ⟨fx, rfl⟩ := ihx
      obtain ⟨fy, rfl⟩ := ihy
      refine ⟨fun p => ⟨((fx p).val + (fy p).val) % Fintype.card A, Nat.mod_lt _ hcard⟩, ?_⟩
      simp only [φ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hMod, add_nsmul]

lemma finite_iterTensor (A : ℕ → AddCommGrpCat.{0}) (hA : ∀ n, Finite (A n)) :
    ∀ (r : ℕ) (q : Fin (r + 1) → ℕ), Finite (iterTensor A r q)
  | 0, q => hA (q 0)
  | r + 1, q => by
      have := hA (q 0)
      have := finite_iterTensor A hA r (fun j => q j.succ)
      exact finite_tensorProduct_int (A (q 0)) (iterTensor A r (fun j => q j.succ))

end FlasqueCohomology

/-! ### Section 2: `X₀ = projectiveSpace (ZMod 2) 0 ≅ Spec (ZMod 2)` -/

section ProjZero

abbrev A0 := MvPolynomial (Fin 1) (ZMod 2)
abbrev 𝒜0 := MvPolynomial.homogeneousSubmodule (Fin 1) (ZMod 2)
noncomputable local instance : GradedRing 𝒜0 := MvPolynomial.gradedAlgebra

lemma projZero_basicOpen_X0 : Proj.basicOpen 𝒜0 (MvPolynomial.X 0) = ⊤ := by
  ext x
  change MvPolynomial.X (0 : Fin 1) ∉ x.asHomogeneousIdeal ↔ True
  rw [iff_true]
  intro hmem
  apply x.not_irrelevant_le
  intro p hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp
  have hp0 : MvPolynomial.coeff 0 p = 0 := by
    have h0 := MvPolynomial.homogeneousComponent_zero (σ := Fin 1) (R := ZMod 2) p
    have hcomp : GradedRing.proj 𝒜0 0 p = MvPolynomial.homogeneousComponent 0 p :=
      MvPolynomial.decomposition.decompose'_apply p 0
    rw [hcomp, h0] at hp
    exact MvPolynomial.C_injective (Fin 1) (ZMod 2) (by simpa using hp)
  rw [p.as_sum]
  refine x.asHomogeneousIdeal.toIdeal.sum_mem fun d hd => ?_
  have hdne : d ≠ 0 := by
    intro h0
    rw [h0] at hd
    exact (MvPolynomial.mem_support_iff.mp hd) hp0
  have hdpos : 0 < d 0 := by
    by_contra hle
    push Not at hle
    apply hdne
    apply Finsupp.ext
    intro i
    fin_cases i
    exact Nat.eq_zero_of_le_zero hle
  have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
      MvPolynomial.X (0 : Fin 1) *
        MvPolynomial.monomial (Finsupp.single 0 (d 0 - 1)) (MvPolynomial.coeff d p) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    congr 2
    apply Finsupp.ext
    intro i
    fin_cases i
    simp [Nat.add_sub_of_le hdpos]
  rw [hmon]
  exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ hmem

lemma mvPoly_fin1_homogeneous_eq (d : ℕ) (p : A0) (hp : p ∈ 𝒜0 d) :
    p = MvPolynomial.C (MvPolynomial.eval (fun _ => (1 : ZMod 2)) p) *
      (MvPolynomial.X (0 : Fin 1)) ^ d := by
  ext s
  have hdeg_eq : ∀ t : Fin 1 →₀ ℕ, t.degree = t 0 := fun t => by
    change t.sum (fun _ n => n) = t 0
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp
  have h1 : ∀ t : Fin 1 →₀ ℕ, t.degree = d → t = Finsupp.single 0 d := fun t ht => by
    apply Finsupp.ext
    intro i
    fin_cases i
    change t 0 = Finsupp.single 0 d 0
    rw [← hdeg_eq t, ht, Finsupp.single_eq_same]
  by_cases hs : s.degree = d
  · have hse : s = Finsupp.single 0 d := h1 s hs
    subst hse
    have hev : MvPolynomial.eval (fun _ => (1 : ZMod 2)) p =
        MvPolynomial.coeff (Finsupp.single 0 d) p := by
      rw [MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (Finsupp.single 0 d)]
      · simp
      · intro t ht hne
        exfalso
        have hdeg : t.degree = d := (hp.degree_eq_sum_deg_support ht).symm
        exact hne (h1 t hdeg)
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [hev, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, if_pos rfl]
  · rw [MvPolynomial.IsHomogeneous.coeff_eq_zero hp hs, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    rw [if_neg]
    intro h
    apply hs
    rw [← h, hdeg_eq, Finsupp.single_eq_same]

noncomputable def away0Equiv :
    HomogeneousLocalization.Away 𝒜0 (MvPolynomial.X (0 : Fin 1)) ≃+* ZMod 2 :=
  let φ : Localization.Away (MvPolynomial.X (0 : Fin 1) : A0) →+* ZMod 2 :=
    IsLocalization.Away.lift (MvPolynomial.X (0 : Fin 1))
      (show IsUnit ((MvPolynomial.eval (fun _ => (1 : ZMod 2))) (MvPolynomial.X (0 : Fin 1))) by
        simp)
  let toF : HomogeneousLocalization.Away 𝒜0 (MvPolynomial.X (0 : Fin 1)) →+* ZMod 2 :=
    { toFun := fun a => φ a.val
      map_one' := by rw [HomogeneousLocalization.val_one, map_one]
      map_mul' := fun x y => by rw [HomogeneousLocalization.val_mul, map_mul]
      map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
      map_add' := fun x y => by rw [HomogeneousLocalization.val_add, map_add] }
  let invF : ZMod 2 →+* HomogeneousLocalization.Away 𝒜0 (MvPolynomial.X (0 : Fin 1)) :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜0 _).comp (coeffToDegZero (ZMod 2) 0)
  { toFun := toF
    invFun := invF
    map_mul' := toF.map_mul
    map_add' := toF.map_add
    left_inv := fun a => by
      obtain ⟨⟨d, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective a
      have ⟨i, hi⟩ := hden
      have hden_eq : (MvPolynomial.X (0 : Fin 1) : A0) ^ i = den.1 := hi
      have hnum : num.1 = MvPolynomial.C (MvPolynomial.eval (fun _ => 1) num.1) *
          (MvPolynomial.X (0 : Fin 1)) ^ d := mvPoly_fin1_homogeneous_eq d num.1 num.2
      have hdi : i = d := by
        have hdeg : (MvPolynomial.X (0 : Fin 1) : A0) ^ i ∈ 𝒜0 i :=
          MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) i
        have hdeg2 : (MvPolynomial.X (0 : Fin 1) : A0) ^ i ∈ 𝒜0 d := hden_eq ▸ den.2
        have hne : (MvPolynomial.X (0 : Fin 1) : A0) ^ i ≠ 0 := by
          intro h0
          have := congrArg (MvPolynomial.eval (fun _ => (1 : ZMod 2))) h0
          simp at this
        exact MvPolynomial.IsHomogeneous.inj_right hdeg hdeg2 hne
      subst hdi
      apply HomogeneousLocalization.val_injective
      have hφ : φ (Localization.mk num.1 ⟨den.1, hden⟩) =
          MvPolynomial.eval (fun _ => (1 : ZMod 2)) num.1 := by
        have hden1 : MvPolynomial.eval (fun _ => (1 : ZMod 2)) den.1 = 1 := by
          rw [← hden_eq, map_pow]
          simp
        have hmul : φ (Localization.mk num.1 ⟨den.1, hden⟩) *
            MvPolynomial.eval (fun _ => (1 : ZMod 2)) den.1 =
            MvPolynomial.eval (fun _ => (1 : ZMod 2)) num.1 := by
          have hlift : ∀ p : A0,
              φ (algebraMap A0 (Localization.Away (MvPolynomial.X (0 : Fin 1) : A0)) p) =
              MvPolynomial.eval (fun _ => (1 : ZMod 2)) p := fun p =>
            IsLocalization.Away.lift_eq (S := Localization.Away (MvPolynomial.X (0 : Fin 1) : A0))
              (x := MvPolynomial.X (0 : Fin 1))
              (show IsUnit ((MvPolynomial.eval (fun _ => (1 : ZMod 2))) (MvPolynomial.X 0)) by simp)
              p
          rw [← hlift den.1, ← map_mul, Localization.mk_eq_mk',
            IsLocalization.mk'_spec (Localization.Away (MvPolynomial.X (0 : Fin 1) : A0)),
            hlift num.1]
        rw [hden1, mul_one] at hmul
        exact hmul
      change Localization.mk (MvPolynomial.C (φ (Localization.mk num.1 ⟨den.1, hden⟩))) 1 =
        Localization.mk num.1 ⟨den.1, hden⟩
      rw [hφ, Localization.mk_eq_mk_iff]
      refine Localization.r_of_eq ?_
      change den.1 * MvPolynomial.C (MvPolynomial.eval (fun _ => (1 : ZMod 2)) num.1) = 1 * num.1
      rw [one_mul, mul_comm, ← hden_eq, ← hnum]
    right_inv := fun c => by
      change φ (algebraMap A0 _ (MvPolynomial.C c)) = c
      rw [IsLocalization.Away.lift_eq]
      exact MvPolynomial.eval_C c }

lemma projZero_isIso_toSpec : IsIso (projectiveSpaceToSpec (ZMod 2) 0) := by
  have hdeg : (MvPolynomial.X (0 : Fin 1) : A0) ∈ 𝒜0 1 := MvPolynomial.isHomogeneous_X (ZMod 2) 0
  have hι : IsIso (Proj.awayι 𝒜0 (MvPolynomial.X (0 : Fin 1)) hdeg zero_lt_one) :=
    AlgebraicGeometry.isIso_of_isOpenImmersion_of_opensRange_eq_top _
      ((Proj.opensRange_awayι 𝒜0 _ hdeg zero_lt_one).trans projZero_basicOpen_X0)
  have hcomp : Proj.awayι 𝒜0 (MvPolynomial.X (0 : Fin 1)) hdeg zero_lt_one ≫
      projectiveSpaceToSpec (ZMod 2) 0 =
      Spec.map away0Equiv.symm.toCommRingCatIso.hom := by
    change Proj.awayι 𝒜0 (MvPolynomial.X (0 : Fin 1)) hdeg zero_lt_one ≫
        (Proj.toSpecZero 𝒜0 ≫ Spec.map (CommRingCat.ofHom (coeffToDegZero (ZMod 2) 0))) = _
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  have hspec : IsIso (Spec.map away0Equiv.symm.toCommRingCatIso.hom) := inferInstance
  rw [← hcomp] at hspec
  exact IsIso.of_isIso_comp_left (Proj.awayι 𝒜0 (MvPolynomial.X (0 : Fin 1)) hdeg zero_lt_one) _

lemma projZero_isSmoothProjective :
    IsSmoothProjectiveVariety (ZMod 2) (projectiveSpace (ZMod 2) 0)
      (projectiveSpaceToSpec (ZMod 2) 0) := by
  have := projZero_isIso_toSpec
  refine ⟨?_, inferInstance, 0, 𝟙 _, inferInstance, Category.id_comp _⟩
  exact IsIntegral.of_isIso (inv (projectiveSpaceToSpec (ZMod 2) 0))

lemma projZero_subsingleton : Subsingleton (projectiveSpace (ZMod 2) 0).carrier := by
  have := projZero_isIso_toSpec
  let e : (projectiveSpace (ZMod 2) 0).carrier ≃ Spec (CommRingCat.of (ZMod 2)) :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
      (asIso (projectiveSpaceToSpec (ZMod 2) 0)))).toEquiv
  exact e.subsingleton

noncomputable def projZero_H0_ga :
    zarCohom (projectiveSpace (ZMod 2) 0) (gaSheaf (projectiveSpace (ZMod 2) 0)) 0 ≃+ ZMod 2 := by
  have := projZero_isIso_toSpec
  let F : CategoryTheory.Sheaf (Opens.grothendieckTopology (projectiveSpace (ZMod 2) 0).carrier)
      AddCommGrpCat.{0} := gaSheaf (projectiveSpace (ZMod 2) 0)
  let e0 : F.H 0 ≃+ F.obj.obj (op ⊤) := Sheaf.H.equiv₀ F opensTopIsTerminal
  let e1 : Γ(projectiveSpace (ZMod 2) 0, ⊤) ≅ CommRingCat.of (ZMod 2) :=
    (Scheme.Γ.mapIso (asIso (projectiveSpaceToSpec (ZMod 2) 0)).op).symm ≪≫
      Scheme.ΓSpecIso (CommRingCat.of (ZMod 2))
  exact e0.trans e1.commRingCatIsoToRingEquiv.toAddEquiv

lemma projZero_Hsucc_ga (n : ℕ) :
    Subsingleton
      (zarCohom (projectiveSpace (ZMod 2) 0) (gaSheaf (projectiveSpace (ZMod 2) 0)) (n + 1)) := by
  have := projZero_subsingleton
  have := isFlasque_of_subsingleton (gaSheaf (projectiveSpace (ZMod 2) 0))
  exact flasque_subsingleton_H n (gaSheaf (projectiveSpace (ZMod 2) 0))

lemma projZero_H1_gaTensor :
    Subsingleton
      (zarCohom (projectiveSpace (ZMod 2) 0) (gaTensorSheaf (projectiveSpace (ZMod 2) 0)) 1) := by
  have := projZero_subsingleton
  have := isFlasque_of_subsingleton (gaTensorSheaf (projectiveSpace (ZMod 2) 0))
  exact flasque_subsingleton_H 0 (gaTensorSheaf (projectiveSpace (ZMod 2) 0))

end ProjZero

abbrev A1 : Type := MvPolynomial (Fin (1 + 1)) (ZMod 2)
abbrev 𝒜1 : ℕ → Submodule (ZMod 2) A1 := MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) (ZMod 2)

noncomputable local instance : GradedRing 𝒜1 :=
  MvPolynomial.gradedAlgebra (σ := Fin (1 + 1)) (R := ZMod 2)

noncomputable abbrev X1 : Scheme.{0} := projectiveSpace (ZMod 2) 1

lemma hdegX0 : (MvPolynomial.X (0 : Fin (1 + 1)) : A1) ∈ 𝒜1 1 :=
  MvPolynomial.isHomogeneous_X (ZMod 2) (0 : Fin (1 + 1))

lemma hdegX1 : (MvPolynomial.X (1 : Fin (1 + 1)) : A1) ∈ 𝒜1 1 :=
  MvPolynomial.isHomogeneous_X (ZMod 2) (1 : Fin (1 + 1))

lemma hdegX01 :
    (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X (1 : Fin (1 + 1)) : A1) ∈ 𝒜1 2 :=
  SetLike.mul_mem_graded hdegX0 hdegX1

noncomputable abbrev U0 : X1.Opens := Proj.basicOpen 𝒜1 (MvPolynomial.X (0 : Fin (1 + 1)))
noncomputable abbrev U1 : X1.Opens := Proj.basicOpen 𝒜1 (MvPolynomial.X (1 : Fin (1 + 1)))
noncomputable abbrev U01 : X1.Opens := U0 ⊓ U1

lemma U01_eq_basicOpen :
    U01 = Proj.basicOpen 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X (1 : Fin (1 + 1))) :=
  (Proj.basicOpen_mul 𝒜1 (MvPolynomial.X (0 : Fin (1 + 1)))
    (MvPolynomial.X (1 : Fin (1 + 1)))).symm

lemma U0_sup_U1 : U0 ⊔ U1 = ⊤ := by
  ext x
  change (MvPolynomial.X (0 : Fin (1 + 1)) ∉ x.asHomogeneousIdeal ∨
    MvPolynomial.X (1 : Fin (1 + 1)) ∉ x.asHomogeneousIdeal) ↔ True
  rw [iff_true]
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  apply x.not_irrelevant_le
  intro p hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp
  have hp0 : MvPolynomial.coeff 0 p = 0 := by
    have hcomp : GradedRing.proj 𝒜1 0 p = MvPolynomial.homogeneousComponent 0 p :=
      MvPolynomial.decomposition.decompose'_apply p 0
    rw [hcomp, MvPolynomial.homogeneousComponent_zero] at hp
    exact MvPolynomial.C_injective (Fin (1 + 1)) (ZMod 2) (by simpa using hp)
  rw [p.as_sum]
  refine x.asHomogeneousIdeal.toIdeal.sum_mem fun d hd => ?_
  have hdne : d ≠ 0 := fun hzero => (MvPolynomial.mem_support_iff.mp (hzero ▸ hd)) hp0
  have hex : ∃ i : Fin (1 + 1), 0 < d i := by
    by_contra hall
    push Not at hall
    apply hdne
    apply Finsupp.ext
    intro i
    exact Nat.eq_zero_of_le_zero (hall i)
  obtain ⟨i, hi⟩ := hex
  have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
      MvPolynomial.X i *
        MvPolynomial.monomial (d - Finsupp.single i 1) (MvPolynomial.coeff d p) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    congr 2
    apply Finsupp.ext
    intro j
    by_cases hji : j = i
    · subst hji; simp [Nat.add_sub_of_le hi]
    · change d j = (Finsupp.single i 1) j + (d j - (Finsupp.single i 1) j)
      rw [Finsupp.single_eq_of_ne hji, zero_add, Nat.sub_zero]
  rw [hmon]
  fin_cases i
  · exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ h0
  · exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ h1

lemma fin2_finsupp_degree (s : Fin (1 + 1) →₀ ℕ) : s.degree = s 0 + s 1 := by
  change s.sum (fun _ n => n) = s 0 + s 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Fin.sum_univ_two]

lemma mvPoly_fin2_monomial_eq (s : Fin (1 + 1) →₀ ℕ) (c : ZMod 2) :
    (MvPolynomial.monomial s c : A1) =
      MvPolynomial.C c * MvPolynomial.X (0 : Fin (1 + 1)) ^ s 0 *
        MvPolynomial.X (1 : Fin (1 + 1)) ^ s 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, mul_one]
  congr 2
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp

lemma mvPoly_fin2_homog_deg_eq {d₁ d₂ : ℕ} {p : A1} (h1 : p ∈ 𝒜1 d₁) (h2 : p ∈ 𝒜1 d₂)
    (hp : p ≠ 0) : d₁ = d₂ :=
  MvPolynomial.IsHomogeneous.inj_right h1 h2 hp

lemma X0_pow_ne_zero (n : ℕ) : (MvPolynomial.X (0 : Fin (1 + 1)) : A1) ^ n ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (1 : ZMod 2))) h
  simp at this

lemma X1_pow_ne_zero (n : ℕ) : (MvPolynomial.X (1 : Fin (1 + 1)) : A1) ^ n ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (1 : ZMod 2))) h
  simp at this

lemma X01_pow_ne_zero (n : ℕ) :
    (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X (1 : Fin (1 + 1)) : A1) ^ n ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (1 : ZMod 2))) h
  simp at this

lemma homog_val_sum {x : A1} {ι : Type*} (S : Finset ι)
    (f : ι → HomogeneousLocalization.Away 𝒜1 x) :
    (∑ i ∈ S, f i).val = ∑ i ∈ S, (f i).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HomogeneousLocalization.val_zero]
  | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]

lemma loc_mk_sum {x : A1} {ι : Type*} (S : Finset ι) (f : ι → A1)
    (d : Submonoid.powers x) :
    Localization.mk (∑ i ∈ S, f i) d = ∑ i ∈ S, Localization.mk (f i) d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Localization.mk_zero]
  | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Localization.add_mk_self]

/-- The element `X 1 / X 0` in `Away 𝒜1 (X 0)`. -/
noncomputable def x1OverX0 : HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (0 : Fin (1 + 1))) :=
  HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 1, hdegX1⟩, ⟨MvPolynomial.X 0, hdegX0⟩,
    (Submonoid.mem_powers_iff _ _).mpr ⟨1, pow_one _⟩⟩

/-- The element `X 0 / X 1` in `Away 𝒜1 (X 1)`. -/
noncomputable def x0OverX1 : HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (1 : Fin (1 + 1))) :=
  HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 0, hdegX0⟩, ⟨MvPolynomial.X 1, hdegX1⟩,
    (Submonoid.mem_powers_iff _ _).mpr ⟨1, pow_one _⟩⟩

/-- Evaluation `X 0 ↦ 1, X 1 ↦ T` from `𝔽₂[X₀, X₁]` to `𝔽₂[T]`. -/
noncomputable def eval0ToPoly : A1 →+* Polynomial (ZMod 2) :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then 1 else Polynomial.X)

/-- Evaluation `X 0 ↦ T, X 1 ↦ 1` from `𝔽₂[X₀, X₁]` to `𝔽₂[T]`. -/
noncomputable def eval1ToPoly : A1 →+* Polynomial (ZMod 2) :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 1)

/-- Evaluation `X 0 ↦ 1, X 1 ↦ T` from `𝔽₂[X₀, X₁]` to `𝔽₂[T, T⁻¹]`. -/
noncomputable def eval01ToLaurent : A1 →+* LaurentPolynomial (ZMod 2) :=
  MvPolynomial.eval₂Hom LaurentPolynomial.C (fun i => if i = 0 then 1 else LaurentPolynomial.T 1)

lemma eval0ToPoly_X0 : eval0ToPoly (MvPolynomial.X (0 : Fin (1 + 1))) = 1 := by
  simp [eval0ToPoly]

lemma eval0ToPoly_X1 : eval0ToPoly (MvPolynomial.X (1 : Fin (1 + 1))) = Polynomial.X := by
  simp [eval0ToPoly]

lemma eval1ToPoly_X0 : eval1ToPoly (MvPolynomial.X (0 : Fin (1 + 1))) = Polynomial.X := by
  simp [eval1ToPoly]

lemma eval1ToPoly_X1 : eval1ToPoly (MvPolynomial.X (1 : Fin (1 + 1))) = 1 := by
  simp [eval1ToPoly]

lemma eval01ToLaurent_X0 : eval01ToLaurent (MvPolynomial.X (0 : Fin (1 + 1))) = 1 := by
  simp [eval01ToLaurent]

lemma eval01ToLaurent_X1 :
    eval01ToLaurent (MvPolynomial.X (1 : Fin (1 + 1))) = LaurentPolynomial.T 1 := by
  simp [eval01ToLaurent]

noncomputable def awayX0ToPoly :
    HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (0 : Fin (1 + 1))) →+* Polynomial (ZMod 2) :=
  let φ : Localization.Away (MvPolynomial.X (0 : Fin (1 + 1)) : A1) →+* Polynomial (ZMod 2) :=
    IsLocalization.Away.lift (MvPolynomial.X (0 : Fin (1 + 1)))
      (show IsUnit (eval0ToPoly (MvPolynomial.X (0 : Fin (1 + 1)))) by
        rw [eval0ToPoly_X0]; exact isUnit_one)
  { toFun := fun a => φ a.val
    map_one' := by rw [HomogeneousLocalization.val_one, map_one]
    map_mul' := fun x y => by rw [HomogeneousLocalization.val_mul, map_mul]
    map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
    map_add' := fun x y => by rw [HomogeneousLocalization.val_add, map_add] }

noncomputable def polyToAwayX0 :
    Polynomial (ZMod 2) →+* HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (0 : Fin (1 + 1))) :=
  Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom 𝒜1 _).comp (coeffToDegZero (ZMod 2) 1)) x1OverX0

lemma awayX0ToPoly_mk (d : ℕ) (num : 𝒜1 d) (den : 𝒜1 d)
    (hden : den.1 ∈ Submonoid.powers (MvPolynomial.X (0 : Fin (1 + 1)) : A1)) :
    awayX0ToPoly (HomogeneousLocalization.mk ⟨d, num, den, hden⟩) = eval0ToPoly num.1 := by
  let φ : Localization.Away (MvPolynomial.X (0 : Fin (1 + 1)) : A1) →+* Polynomial (ZMod 2) :=
    IsLocalization.Away.lift (MvPolynomial.X (0 : Fin (1 + 1)))
      (show IsUnit (eval0ToPoly (MvPolynomial.X (0 : Fin (1 + 1)))) by
        rw [eval0ToPoly_X0]; exact isUnit_one)
  have hlift : ∀ p : A1,
      φ (algebraMap A1 (Localization.Away (MvPolynomial.X (0 : Fin (1 + 1)) : A1)) p) =
        eval0ToPoly p := fun p =>
    IsLocalization.Away.lift_eq (S := Localization.Away (MvPolynomial.X (0 : Fin (1 + 1)) : A1))
      (x := MvPolynomial.X (0 : Fin (1 + 1)))
      (show IsUnit (eval0ToPoly (MvPolynomial.X (0 : Fin (1 + 1)))) by
        rw [eval0ToPoly_X0]; exact isUnit_one) p
  obtain ⟨i, hi⟩ := hden
  have hden_ev : eval0ToPoly den.1 = 1 := by
    rw [← hi, map_pow, eval0ToPoly_X0, one_pow]
  have hmul : φ (Localization.mk num.1 ⟨den.1, ⟨i, hi⟩⟩) * eval0ToPoly den.1 =
      eval0ToPoly num.1 := by
    rw [← hlift den.1, ← map_mul, Localization.mk_eq_mk',
      IsLocalization.mk'_spec (Localization.Away (MvPolynomial.X (0 : Fin (1 + 1)) : A1)),
      hlift num.1]
  rw [hden_ev, mul_one] at hmul
  exact hmul

noncomputable def awayX0Equiv :
    HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (0 : Fin (1 + 1))) ≃+* Polynomial (ZMod 2) where
  toFun := awayX0ToPoly
  invFun := polyToAwayX0
  map_mul' := awayX0ToPoly.map_mul
  map_add' := awayX0ToPoly.map_add
  right_inv := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have hc : awayX0ToPoly (polyToAwayX0 (Polynomial.C c)) = Polynomial.C c := by
          have h1 : polyToAwayX0 (Polynomial.C c) =
              HomogeneousLocalization.mk ⟨0, coeffToDegZero (ZMod 2) 1 c,
                ⟨1, MvPolynomial.isHomogeneous_one _ _⟩,
                (Submonoid.mem_powers_iff _ _).mpr ⟨0, pow_zero _⟩⟩ := by
            apply HomogeneousLocalization.val_injective
            rw [polyToAwayX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
            rfl
          rw [h1, awayX0ToPoly_mk]
          exact MvPolynomial.eval₂Hom_C _ _ c
        have hX : awayX0ToPoly (polyToAwayX0 Polynomial.X) = Polynomial.X := by
          rw [polyToAwayX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, x1OverX0,
            awayX0ToPoly_mk, eval0ToPoly_X1]
        rw [hc, hX]
  left_inv := fun a => by
    obtain ⟨⟨d, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective a
    rw [awayX0ToPoly_mk]
    obtain ⟨i, hi⟩ := hden
    have hden_eq : (MvPolynomial.X (0 : Fin (1 + 1)) : A1) ^ i = den.1 := hi
    have hdi : i = d :=
      mvPoly_fin2_homog_deg_eq (MvPolynomial.isHomogeneous_X_pow (0 : Fin (1 + 1)) i)
        (hden_eq ▸ den.2) (X0_pow_ne_zero i)
    subst hdi
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mk]
    have hsub : (⟨den.1, (Submonoid.mem_powers_iff _ _).mpr ⟨i, hi⟩⟩ :
          Submonoid.powers (MvPolynomial.X (0 : Fin (1 + 1)) : A1)) =
        ⟨MvPolynomial.X 0 ^ i, (Submonoid.mem_powers_iff _ _).mpr ⟨i, rfl⟩⟩ :=
      Subtype.ext hden_eq.symm
    rw [hsub]
    conv_lhs => rw [num.1.as_sum]
    conv_rhs => rw [num.1.as_sum]
    rw [map_sum, map_sum, homog_val_sum, loc_mk_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hdeg : s 0 + s 1 = i := by
      rw [← fin2_finsupp_degree]
      exact (num.2.degree_eq_sum_deg_support hs).symm
    rw [mvPoly_fin2_monomial_eq]
    have hev : eval0ToPoly (MvPolynomial.C (MvPolynomial.coeff s num.1) *
        MvPolynomial.X (0 : Fin (1 + 1)) ^ s 0 * MvPolynomial.X 1 ^ s 1) =
        Polynomial.C (MvPolynomial.coeff s num.1) * Polynomial.X ^ s 1 := by
      simp [eval0ToPoly]
    rw [hev, map_mul, map_pow, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
    have hx1_pow : (polyToAwayX0 Polynomial.X).val ^ s 1 =
        Localization.mk (MvPolynomial.X (1 : Fin (1 + 1)) ^ s 1)
          ⟨MvPolynomial.X (0 : Fin (1 + 1)) ^ s 1,
            (Submonoid.mem_powers_iff _ _).mpr ⟨s 1, rfl⟩⟩ := by
      rw [polyToAwayX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, x1OverX0,
        HomogeneousLocalization.val_mk, Localization.mk_pow]
      rfl
    have hc_val : (polyToAwayX0 (Polynomial.C (MvPolynomial.coeff s num.1))).val =
        Localization.mk (MvPolynomial.C (MvPolynomial.coeff s num.1)) 1 := by
      rw [polyToAwayX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
    rw [hc_val, hx1_pow, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
    refine Localization.r_of_eq ?_
    change MvPolynomial.X 0 ^ i *
        (MvPolynomial.C (MvPolynomial.coeff s num.1) * MvPolynomial.X 1 ^ s 1) =
      MvPolynomial.X 0 ^ s 1 *
        (MvPolynomial.C (MvPolynomial.coeff s num.1) *
          MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1)
    have hpow : (MvPolynomial.X (0 : Fin (1 + 1)) : A1) ^ i =
        MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 0 ^ s 1 := by rw [← pow_add, hdeg]
    rw [hpow]
    ring

noncomputable def awayX1ToPoly :
    HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (1 : Fin (1 + 1))) →+* Polynomial (ZMod 2) :=
  let φ : Localization.Away (MvPolynomial.X (1 : Fin (1 + 1)) : A1) →+* Polynomial (ZMod 2) :=
    IsLocalization.Away.lift (MvPolynomial.X (1 : Fin (1 + 1)))
      (show IsUnit (eval1ToPoly (MvPolynomial.X (1 : Fin (1 + 1)))) by
        rw [eval1ToPoly_X1]; exact isUnit_one)
  { toFun := fun a => φ a.val
    map_one' := by rw [HomogeneousLocalization.val_one, map_one]
    map_mul' := fun x y => by rw [HomogeneousLocalization.val_mul, map_mul]
    map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
    map_add' := fun x y => by rw [HomogeneousLocalization.val_add, map_add] }

noncomputable def polyToAwayX1 :
    Polynomial (ZMod 2) →+* HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (1 : Fin (1 + 1))) :=
  Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom 𝒜1 _).comp (coeffToDegZero (ZMod 2) 1)) x0OverX1

lemma awayX1ToPoly_mk (d : ℕ) (num : 𝒜1 d) (den : 𝒜1 d)
    (hden : den.1 ∈ Submonoid.powers (MvPolynomial.X (1 : Fin (1 + 1)) : A1)) :
    awayX1ToPoly (HomogeneousLocalization.mk ⟨d, num, den, hden⟩) = eval1ToPoly num.1 := by
  let φ : Localization.Away (MvPolynomial.X (1 : Fin (1 + 1)) : A1) →+* Polynomial (ZMod 2) :=
    IsLocalization.Away.lift (MvPolynomial.X (1 : Fin (1 + 1)))
      (show IsUnit (eval1ToPoly (MvPolynomial.X (1 : Fin (1 + 1)))) by
        rw [eval1ToPoly_X1]; exact isUnit_one)
  have hlift : ∀ p : A1,
      φ (algebraMap A1 (Localization.Away (MvPolynomial.X (1 : Fin (1 + 1)) : A1)) p) =
        eval1ToPoly p := fun p =>
    IsLocalization.Away.lift_eq (S := Localization.Away (MvPolynomial.X (1 : Fin (1 + 1)) : A1))
      (x := MvPolynomial.X (1 : Fin (1 + 1)))
      (show IsUnit (eval1ToPoly (MvPolynomial.X (1 : Fin (1 + 1)))) by
        rw [eval1ToPoly_X1]; exact isUnit_one) p
  obtain ⟨i, hi⟩ := hden
  have hden_ev : eval1ToPoly den.1 = 1 := by
    rw [← hi, map_pow, eval1ToPoly_X1, one_pow]
  have hmul : φ (Localization.mk num.1 ⟨den.1, ⟨i, hi⟩⟩) * eval1ToPoly den.1 =
      eval1ToPoly num.1 := by
    rw [← hlift den.1, ← map_mul, Localization.mk_eq_mk',
      IsLocalization.mk'_spec (Localization.Away (MvPolynomial.X (1 : Fin (1 + 1)) : A1)),
      hlift num.1]
  rw [hden_ev, mul_one] at hmul
  exact hmul

noncomputable def awayX1Equiv :
    HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (1 : Fin (1 + 1))) ≃+* Polynomial (ZMod 2) where
  toFun := awayX1ToPoly
  invFun := polyToAwayX1
  map_mul' := awayX1ToPoly.map_mul
  map_add' := awayX1ToPoly.map_add
  right_inv := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have hc : awayX1ToPoly (polyToAwayX1 (Polynomial.C c)) = Polynomial.C c := by
          have h1 : polyToAwayX1 (Polynomial.C c) =
              HomogeneousLocalization.mk ⟨0, coeffToDegZero (ZMod 2) 1 c,
                ⟨1, MvPolynomial.isHomogeneous_one _ _⟩,
                (Submonoid.mem_powers_iff _ _).mpr ⟨0, pow_zero _⟩⟩ := by
            apply HomogeneousLocalization.val_injective
            rw [polyToAwayX1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
            rfl
          rw [h1, awayX1ToPoly_mk]
          exact MvPolynomial.eval₂Hom_C _ _ c
        have hX : awayX1ToPoly (polyToAwayX1 Polynomial.X) = Polynomial.X := by
          rw [polyToAwayX1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, x0OverX1,
            awayX1ToPoly_mk, eval1ToPoly_X0]
        rw [hc, hX]
  left_inv := fun a => by
    obtain ⟨⟨d, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective a
    rw [awayX1ToPoly_mk]
    obtain ⟨i, hi⟩ := hden
    have hden_eq : (MvPolynomial.X (1 : Fin (1 + 1)) : A1) ^ i = den.1 := hi
    have hdi : i = d :=
      mvPoly_fin2_homog_deg_eq (MvPolynomial.isHomogeneous_X_pow (1 : Fin (1 + 1)) i)
        (hden_eq ▸ den.2) (X1_pow_ne_zero i)
    subst hdi
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mk]
    have hsub : (⟨den.1, (Submonoid.mem_powers_iff _ _).mpr ⟨i, hi⟩⟩ :
          Submonoid.powers (MvPolynomial.X (1 : Fin (1 + 1)) : A1)) =
        ⟨MvPolynomial.X 1 ^ i, (Submonoid.mem_powers_iff _ _).mpr ⟨i, rfl⟩⟩ :=
      Subtype.ext hden_eq.symm
    rw [hsub]
    conv_lhs => rw [num.1.as_sum]
    conv_rhs => rw [num.1.as_sum]
    rw [map_sum, map_sum, homog_val_sum, loc_mk_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hdeg : s 0 + s 1 = i := by
      rw [← fin2_finsupp_degree]
      exact (num.2.degree_eq_sum_deg_support hs).symm
    rw [mvPoly_fin2_monomial_eq]
    have hev : eval1ToPoly (MvPolynomial.C (MvPolynomial.coeff s num.1) *
        MvPolynomial.X (0 : Fin (1 + 1)) ^ s 0 * MvPolynomial.X 1 ^ s 1) =
        Polynomial.C (MvPolynomial.coeff s num.1) * Polynomial.X ^ s 0 := by
      simp [eval1ToPoly]
    rw [hev, map_mul, map_pow, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
    have hx0_pow : (polyToAwayX1 Polynomial.X).val ^ s 0 =
        Localization.mk (MvPolynomial.X (0 : Fin (1 + 1)) ^ s 0)
          ⟨MvPolynomial.X (1 : Fin (1 + 1)) ^ s 0,
            (Submonoid.mem_powers_iff _ _).mpr ⟨s 0, rfl⟩⟩ := by
      rw [polyToAwayX1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, x0OverX1,
        HomogeneousLocalization.val_mk, Localization.mk_pow]
      rfl
    have hc_val : (polyToAwayX1 (Polynomial.C (MvPolynomial.coeff s num.1))).val =
        Localization.mk (MvPolynomial.C (MvPolynomial.coeff s num.1)) 1 := by
      rw [polyToAwayX1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
    rw [hc_val, hx0_pow, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
    refine Localization.r_of_eq ?_
    change MvPolynomial.X 1 ^ i *
        (MvPolynomial.C (MvPolynomial.coeff s num.1) * MvPolynomial.X 0 ^ s 0) =
      MvPolynomial.X 1 ^ s 0 *
        (MvPolynomial.C (MvPolynomial.coeff s num.1) *
          MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1)
    have hpow : (MvPolynomial.X (1 : Fin (1 + 1)) : A1) ^ i =
        MvPolynomial.X 1 ^ s 0 * MvPolynomial.X 1 ^ s 1 := by rw [← pow_add, hdeg]
    rw [hpow]
    ring

/-- The unit `X 1 / X 0 = X 1² / (X 0 * X 1)` in `Away 𝒜1 (X 0 * X 1)`. -/
noncomputable def x1OverX0Unit :
    (HomogeneousLocalization.Away 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X (1 : Fin (1 + 1))))ˣ where
  val := HomogeneousLocalization.mk
    ⟨2, ⟨MvPolynomial.X 1 ^ 2, MvPolynomial.isHomogeneous_X_pow 1 2⟩,
    ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hdegX01⟩, ⟨1, pow_one _⟩⟩
  inv := HomogeneousLocalization.mk
    ⟨2, ⟨MvPolynomial.X 0 ^ 2, MvPolynomial.isHomogeneous_X_pow 0 2⟩,
    ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hdegX01⟩, ⟨1, pow_one _⟩⟩
  val_inv := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.mk_mul]
    rw [show (1 : Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : A1)) =
      Localization.mk 1 1 from ((Localization.mk_one_eq_algebraMap 1).trans (map_one _)).symm,
      Localization.mk_eq_mk_iff]
    refine Localization.r_of_eq ?_
    change 1 * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 2) =
      (MvPolynomial.X 0 * MvPolynomial.X 1) * (MvPolynomial.X 0 * MvPolynomial.X 1) * 1
    ring
  inv_val := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.mk_mul]
    rw [show (1 : Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : A1)) =
      Localization.mk 1 1 from ((Localization.mk_one_eq_algebraMap 1).trans (map_one _)).symm,
      Localization.mk_eq_mk_iff]
    refine Localization.r_of_eq ?_
    change 1 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) =
      (MvPolynomial.X 0 * MvPolynomial.X 1) * (MvPolynomial.X 0 * MvPolynomial.X 1) * 1
    ring

noncomputable def awayX01ToLaurent :
    HomogeneousLocalization.Away 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X (1 : Fin (1 + 1))) →+*
      LaurentPolynomial (ZMod 2) :=
  let φ : Localization.Away (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1 : A1) →+*
      LaurentPolynomial (ZMod 2) :=
    IsLocalization.Away.lift (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1)
      (show IsUnit (eval01ToLaurent (MvPolynomial.X 0 * MvPolynomial.X 1)) by
        rw [map_mul, eval01ToLaurent_X0, eval01ToLaurent_X1, one_mul]
        exact LaurentPolynomial.isUnit_T 1)
  { toFun := fun a => φ a.val
    map_one' := by rw [HomogeneousLocalization.val_one, map_one]
    map_mul' := fun x y => by rw [HomogeneousLocalization.val_mul, map_mul]
    map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
    map_add' := fun x y => by rw [HomogeneousLocalization.val_add, map_add] }

noncomputable def laurentToAwayX01 :
    LaurentPolynomial (ZMod 2) →+*
      HomogeneousLocalization.Away 𝒜1
        (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X (1 : Fin (1 + 1))) :=
  let cMap : ZMod 2 →+* HomogeneousLocalization.Away 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1) :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜1 _).comp (coeffToDegZero (ZMod 2) 1)
  letI : Algebra (ZMod 2) (HomogeneousLocalization.Away 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1)) := cMap.toAlgebra
  let gHom : Multiplicative ℤ →* HomogeneousLocalization.Away 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1) :=
    { toFun := fun n => (x1OverX0Unit ^ Multiplicative.toAdd n).val
      map_one' := by simp
      map_mul' := fun m n => by simp [zpow_add] }
  (AddMonoidAlgebra.lift (ZMod 2) _ ℤ gHom).toRingHom

lemma laurent_T_pow_nat (n : ℕ) :
    (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial (ZMod 2)) ^ n =
      LaurentPolynomial.T (n : ℤ) := by
  induction n with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih =>
      rw [pow_succ, ih, ← LaurentPolynomial.T_add, Nat.cast_add, Nat.cast_one]

lemma laurentToAwayX01_C (c : ZMod 2) :
    laurentToAwayX01 (LaurentPolynomial.C c) =
      HomogeneousLocalization.fromZeroRingHom 𝒜1 _ (coeffToDegZero (ZMod 2) 1 c) := by
  let cMap : ZMod 2 →+* HomogeneousLocalization.Away 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1) :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜1 _).comp (coeffToDegZero (ZMod 2) 1)
  let _ : Algebra (ZMod 2) (HomogeneousLocalization.Away 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1)) := cMap.toAlgebra
  change AddMonoidAlgebra.lift (ZMod 2) _ ℤ _ (AddMonoidAlgebra.single 0 c) = cMap c
  rw [AddMonoidAlgebra.lift_single, Algebra.smul_def]
  change cMap c * (x1OverX0Unit ^ (0 : ℤ)).val = cMap c
  simp

lemma laurentToAwayX01_T (n : ℤ) :
    laurentToAwayX01 (LaurentPolynomial.T n) = (x1OverX0Unit ^ n).val := by
  let cMap : ZMod 2 →+* HomogeneousLocalization.Away 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1) :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜1 _).comp (coeffToDegZero (ZMod 2) 1)
  let _ : Algebra (ZMod 2) (HomogeneousLocalization.Away 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1)) := cMap.toAlgebra
  change AddMonoidAlgebra.lift (ZMod 2) _ ℤ _ (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

lemma awayX01ToLaurent_mk (d : ℕ) (num : 𝒜1 d) (i : ℕ)
    (den : 𝒜1 d) (hi : (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1 : A1) ^ i = den.1) :
    awayX01ToLaurent (HomogeneousLocalization.mk ⟨d, num, den, ⟨i, hi⟩⟩) =
      eval01ToLaurent num.1 * LaurentPolynomial.T (-(i : ℤ)) := by
  let φ : Localization.Away (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1 : A1) →+*
      LaurentPolynomial (ZMod 2) :=
    IsLocalization.Away.lift (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1)
      (show IsUnit (eval01ToLaurent (MvPolynomial.X 0 * MvPolynomial.X 1)) by
        rw [map_mul, eval01ToLaurent_X0, eval01ToLaurent_X1, one_mul]
        exact LaurentPolynomial.isUnit_T 1)
  have hlift : ∀ p : A1,
      φ (algebraMap A1
        (Localization.Away (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1 : A1)) p) =
        eval01ToLaurent p := fun p =>
    IsLocalization.Away.lift_eq
      (S := Localization.Away (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1 : A1))
      (x := MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1)
      (show IsUnit (eval01ToLaurent (MvPolynomial.X 0 * MvPolynomial.X 1)) by
        rw [map_mul, eval01ToLaurent_X0, eval01ToLaurent_X1, one_mul]
        exact LaurentPolynomial.isUnit_T 1) p
  have hden_ev : eval01ToLaurent den.1 = LaurentPolynomial.T (i : ℤ) := by
    rw [← hi, map_pow, map_mul, eval01ToLaurent_X0, eval01ToLaurent_X1, one_mul, laurent_T_pow_nat]
  have hmul : φ (Localization.mk num.1 ⟨den.1, ⟨i, hi⟩⟩) * eval01ToLaurent den.1 =
      eval01ToLaurent num.1 := by
    rw [← hlift den.1, ← map_mul, Localization.mk_eq_mk',
      IsLocalization.mk'_spec
        (Localization.Away (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1 : A1)),
      hlift num.1]
  rw [hden_ev] at hmul
  change φ (Localization.mk num.1 ⟨den.1, ⟨i, hi⟩⟩) = _
  calc φ (Localization.mk num.1 ⟨den.1, ⟨i, hi⟩⟩)
      = φ (Localization.mk num.1 ⟨den.1, ⟨i, hi⟩⟩) *
          (LaurentPolynomial.T (i : ℤ) * LaurentPolynomial.T (-(i : ℤ))) := by
        rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    _ = (φ (Localization.mk num.1 ⟨den.1, ⟨i, hi⟩⟩) *
          LaurentPolynomial.T (i : ℤ)) * LaurentPolynomial.T (-(i : ℤ)) := by ring
    _ = eval01ToLaurent num.1 * LaurentPolynomial.T (-(i : ℤ)) := by rw [hmul]

lemma awayX01ToLaurent_unit_val : awayX01ToLaurent x1OverX0Unit.val = LaurentPolynomial.T 1 := by
  change awayX01ToLaurent (HomogeneousLocalization.mk ⟨2,
    ⟨MvPolynomial.X 1 ^ 2, MvPolynomial.isHomogeneous_X_pow 1 2⟩,
    ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hdegX01⟩, ⟨1, pow_one _⟩⟩) = _
  rw [awayX01ToLaurent_mk _ _ 1 _ (pow_one _), map_pow, eval01ToLaurent_X1, sq, mul_assoc,
    ← LaurentPolynomial.T_add]
  simp [LaurentPolynomial.T_zero]

lemma awayX01ToLaurent_zpow (n : ℤ) :
    awayX01ToLaurent (x1OverX0Unit ^ n).val = LaurentPolynomial.T n := by
  have hT_unit : (Units.map awayX01ToLaurent.toMonoidHom x1OverX0Unit :
      (LaurentPolynomial (ZMod 2))ˣ) = (LaurentPolynomial.isUnit_T 1).unit :=
    Units.ext awayX01ToLaurent_unit_val
  have h1 : awayX01ToLaurent (x1OverX0Unit ^ n).val =
      ((Units.map awayX01ToLaurent.toMonoidHom x1OverX0Unit) ^ n :
        (LaurentPolynomial (ZMod 2))ˣ).val := by
    rw [← map_zpow]
    rfl
  rw [h1, hT_unit]
  clear h1
  induction n using Int.induction_on with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih =>
      rw [zpow_add, zpow_one, Units.val_mul, ih, IsUnit.unit_spec, ← LaurentPolynomial.T_add]
  | pred k ih =>
      rw [zpow_sub, zpow_one, Units.val_mul, ih]
      have hinv : ((LaurentPolynomial.isUnit_T (R := ZMod 2) 1).unit⁻¹ :
          (LaurentPolynomial (ZMod 2))ˣ).val = LaurentPolynomial.T (-1) := by
        calc ((LaurentPolynomial.isUnit_T (R := ZMod 2) 1).unit⁻¹).val
            = ((LaurentPolynomial.isUnit_T (R := ZMod 2) 1).unit⁻¹).val *
                (LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1)) := by
              rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
          _ = (((LaurentPolynomial.isUnit_T (R := ZMod 2) 1).unit⁻¹ *
                (LaurentPolynomial.isUnit_T (R := ZMod 2) 1).unit).val) *
                LaurentPolynomial.T (-1) := by
              rw [Units.val_mul, IsUnit.unit_spec, mul_assoc]
          _ = LaurentPolynomial.T (-1) := by simp
      rw [hinv, ← LaurentPolynomial.T_add, sub_eq_add_neg]

noncomputable def awayX01Equiv :
    HomogeneousLocalization.Away 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X (1 : Fin (1 + 1))) ≃+*
      LaurentPolynomial (ZMod 2) where
  toFun := awayX01ToLaurent
  invFun := laurentToAwayX01
  map_mul' := awayX01ToLaurent.map_mul
  map_add' := awayX01ToLaurent.map_add
  right_inv := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T n c =>
        rw [map_mul, map_mul, laurentToAwayX01_C, laurentToAwayX01_T, awayX01ToLaurent_zpow]
        have hc : awayX01ToLaurent
            (HomogeneousLocalization.fromZeroRingHom 𝒜1
              (Submonoid.powers (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1))
              (coeffToDegZero (ZMod 2) 1 c)) =
            LaurentPolynomial.C c := by
          have h1 : HomogeneousLocalization.fromZeroRingHom 𝒜1
              (Submonoid.powers (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1))
              (coeffToDegZero (ZMod 2) 1 c) =
              HomogeneousLocalization.mk ⟨0, coeffToDegZero (ZMod 2) 1 c,
                ⟨1, MvPolynomial.isHomogeneous_one _ _⟩,
                (Submonoid.mem_powers_iff (1 : A1)
                  (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1)).mpr
                  ⟨0, pow_zero _⟩⟩ := by
            apply HomogeneousLocalization.val_injective; rfl
          rw [h1, awayX01ToLaurent_mk _ _ 0 _ (pow_zero _)]
          simp only [Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero, mul_one]
          exact MvPolynomial.eval₂Hom_C _ _ c
        rw [hc]
  left_inv := fun a => by
    obtain ⟨⟨d, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective a
    obtain ⟨i, hi⟩ := hden
    have hden_eq : (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1 : A1) ^ i = den.1 := hi
    have hdi : 2 * i = d := by
      have h1 : (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1 : A1) ^ i ∈ 𝒜1 (2 * i) := by
        rw [mul_comm]
        exact SetLike.pow_mem_graded i hdegX01
      exact mvPoly_fin2_homog_deg_eq h1 (hden_eq ▸ den.2) (X01_pow_ne_zero i)
    subst hdi
    rw [awayX01ToLaurent_mk _ _ i _ hi]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mk]
    have hsub : (⟨den.1, (Submonoid.mem_powers_iff _ _).mpr ⟨i, hi⟩⟩ :
        Submonoid.powers (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1 : A1)) =
        ⟨(MvPolynomial.X 0 * MvPolynomial.X 1) ^ i,
          (Submonoid.mem_powers_iff _ _).mpr ⟨i, rfl⟩⟩ := Subtype.ext hden_eq.symm
    rw [hsub]
    conv_lhs => rw [num.1.as_sum]
    conv_rhs => rw [num.1.as_sum]
    rw [map_sum, Finset.sum_mul, map_sum, homog_val_sum, loc_mk_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hdeg : s 0 + s 1 = 2 * i := by
      rw [← fin2_finsupp_degree]
      exact (num.2.degree_eq_sum_deg_support hs).symm
    rw [mvPoly_fin2_monomial_eq]
    have hev : eval01ToLaurent (MvPolynomial.C (MvPolynomial.coeff s num.1) *
        MvPolynomial.X (0 : Fin (1 + 1)) ^ s 0 * MvPolynomial.X 1 ^ s 1) =
        LaurentPolynomial.C (MvPolynomial.coeff s num.1) * LaurentPolynomial.T (s 1 : ℤ) := by
      rw [map_mul, map_mul, map_pow, map_pow, eval01ToLaurent_X0, eval01ToLaurent_X1, one_pow,
        mul_one, laurent_T_pow_nat]
      exact congrArg (· * _) (MvPolynomial.eval₂Hom_C _ _ _)
    rw [hev, mul_assoc, ← LaurentPolynomial.T_add, map_mul, laurentToAwayX01_C, laurentToAwayX01_T,
      HomogeneousLocalization.val_mul]
    have hc_val : (HomogeneousLocalization.fromZeroRingHom 𝒜1
        (Submonoid.powers (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1))
        (coeffToDegZero (ZMod 2) 1 (MvPolynomial.coeff s num.1))).val =
        Localization.mk (MvPolynomial.C (MvPolynomial.coeff s num.1)) 1 := rfl
    rw [hc_val]
    have hu_val : ((x1OverX0Unit ^ ((s 1 : ℤ) + -(i : ℤ))).val).val =
        Localization.mk (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1)
          ⟨(MvPolynomial.X 0 * MvPolynomial.X 1) ^ i,
            (Submonoid.mem_powers_iff _ _).mpr ⟨i, rfl⟩⟩ := by
      by_cases hle : i ≤ s 1
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
        have hsub_z : (s 1 : ℤ) + -(i : ℤ) = (k : ℤ) := by omega
        have hs0 : s 0 + k = i := by omega
        rw [hsub_z, zpow_natCast, Units.val_pow_eq_pow_val, HomogeneousLocalization.val_pow]
        change (HomogeneousLocalization.mk ⟨2,
          ⟨MvPolynomial.X 1 ^ 2, MvPolynomial.isHomogeneous_X_pow 1 2⟩,
          ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hdegX01⟩,
          (Submonoid.mem_powers_iff _ _).mpr ⟨1, pow_one _⟩⟩).val ^ k = _
        rw [HomogeneousLocalization.val_mk, Localization.mk_pow, Localization.mk_eq_mk_iff]
        refine Localization.r_of_eq ?_
        change (MvPolynomial.X 0 * MvPolynomial.X 1) ^ i * (MvPolynomial.X 1 ^ 2) ^ k =
          (MvPolynomial.X 0 * MvPolynomial.X 1) ^ k *
            (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1)
        rw [hk, ← hs0]
        ring
      · have hlt : s 1 ≤ i := le_of_not_ge hle
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlt
        have hsub_z : (s 1 : ℤ) + -(i : ℤ) = -(k : ℤ) := by omega
        have hs0 : s 0 = i + k := by omega
        rw [hsub_z, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
          HomogeneousLocalization.val_pow]
        change (HomogeneousLocalization.mk ⟨2,
          ⟨MvPolynomial.X 0 ^ 2, MvPolynomial.isHomogeneous_X_pow 0 2⟩,
          ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hdegX01⟩,
          (Submonoid.mem_powers_iff _ _).mpr ⟨1, pow_one _⟩⟩).val ^ k = _
        rw [HomogeneousLocalization.val_mk, Localization.mk_pow, Localization.mk_eq_mk_iff]
        refine Localization.r_of_eq ?_
        change (MvPolynomial.X 0 * MvPolynomial.X 1) ^ i * (MvPolynomial.X 0 ^ 2) ^ k =
          (MvPolynomial.X 0 * MvPolynomial.X 1) ^ k *
            (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1)
        rw [hs0, hk]
        ring
    rw [hu_val, Localization.mk_mul, one_mul]
    congr 1
    ring

/-- Embedding `𝔽₂[T] →+* 𝔽₂[T, T⁻¹]` sending `T ↦ T⁻¹`. -/
noncomputable def toLaurentInv : Polynomial (ZMod 2) →+* LaurentPolynomial (ZMod 2) :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

lemma toLaurentInv_coeff_pos (p : Polynomial (ZMod 2)) (m : ℤ) (hm : 0 < m) :
    (toLaurentInv p).coeff m = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add]
      change (toLaurentInv p).coeff m + (toLaurentInv q).coeff m = 0
      rw [hp, hq, add_zero]
  | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : toLaurentInv (Polynomial.C c) = LaurentPolynomial.C c := by
        rw [toLaurentInv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      have hX : toLaurentInv Polynomial.X = LaurentPolynomial.T (-1) := by
        rw [toLaurentInv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [hC, hX]
      have hpow : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial (ZMod 2)) ^ k =
          LaurentPolynomial.T (-(k : ℤ)) := by
        induction k with
        | zero => simp [LaurentPolynomial.T_zero]
        | succ r ih =>
            rw [pow_succ, ih, ← LaurentPolynomial.T_add]
            congr 1; omega
      rw [hpow, ← LaurentPolynomial.single_eq_C_mul_T]
      change (Finsupp.single (-(k : ℤ)) c : ℤ →₀ ZMod 2) m = 0
      rw [Finsupp.single_eq_of_ne (by omega)]

lemma toLaurent_coeff_neg (p : Polynomial (ZMod 2)) (m : ℤ) (hm : m < 0) :
    (Polynomial.toLaurent p).coeff m = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add]
      change (Polynomial.toLaurent p).coeff m + (Polynomial.toLaurent q).coeff m = 0
      rw [hp, hq, add_zero]
  | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X, laurent_T_pow_nat, ← LaurentPolynomial.single_eq_C_mul_T]
      change (Finsupp.single (k : ℤ) c : ℤ →₀ ZMod 2) m = 0
      rw [Finsupp.single_eq_of_ne (by omega)]

lemma awayX01Equiv_awayMap_X0
    (a : HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (0 : Fin (1 + 1)))) :
    awayX01Equiv (HomogeneousLocalization.awayMap 𝒜1 hdegX1 rfl a) =
      Polynomial.toLaurent (awayX0Equiv a) := by
  obtain ⟨p, rfl⟩ := awayX0Equiv.symm.surjective a
  rw [RingEquiv.apply_symm_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow, map_mul, map_pow]
      have hC : awayX01Equiv (HomogeneousLocalization.awayMap 𝒜1 hdegX1 rfl
          (awayX0Equiv.symm (Polynomial.C c))) = Polynomial.toLaurent (Polynomial.C c) := by
        have h1 : awayX0Equiv.symm (Polynomial.C c) =
            HomogeneousLocalization.fromZeroRingHom 𝒜1 _ (coeffToDegZero (ZMod 2) 1 c) := by
          change polyToAwayX0 (Polynomial.C c) = _
          rw [polyToAwayX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rfl
        rw [h1, HomogeneousLocalization.awayMap_fromZeroRingHom, Polynomial.toLaurent_C,
          ← laurentToAwayX01_C c]
        exact awayX01Equiv.apply_symm_apply (LaurentPolynomial.C c)
      have hX : awayX01Equiv (HomogeneousLocalization.awayMap 𝒜1 hdegX1 rfl
          (awayX0Equiv.symm Polynomial.X)) = Polynomial.toLaurent Polynomial.X := by
        have h1 : awayX0Equiv.symm Polynomial.X = x1OverX0 := by
          change polyToAwayX0 Polynomial.X = x1OverX0
          rw [polyToAwayX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        have h2 : HomogeneousLocalization.awayMap 𝒜1 hdegX1 rfl x1OverX0 = x1OverX0Unit.val := by
          apply HomogeneousLocalization.val_injective
          have hmk : x1OverX0 = HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 1, hdegX1⟩,
              ⟨MvPolynomial.X 0 ^ 1, by simpa using hdegX0⟩,
              (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ := by
            apply HomogeneousLocalization.val_injective
            simp [x1OverX0, HomogeneousLocalization.val_mk]
          rw [hmk, HomogeneousLocalization.val_awayMap_mk]
          change Localization.mk _ _ = (HomogeneousLocalization.mk ⟨2,
            ⟨MvPolynomial.X 1 ^ 2, MvPolynomial.isHomogeneous_X_pow 1 2⟩,
            ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hdegX01⟩,
            (Submonoid.mem_powers_iff _ _).mpr ⟨1, pow_one _⟩⟩).val
          rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff]
          refine Localization.r_of_eq ?_
          change (MvPolynomial.X 0 * MvPolynomial.X 1) * (MvPolynomial.X 1 * MvPolynomial.X 1 ^ 1) =
            (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 1 * MvPolynomial.X 1 ^ 2
          ring
        rw [h1, h2, Polynomial.toLaurent_X]
        exact awayX01ToLaurent_unit_val
      rw [hC, hX]

lemma awayX01Equiv_awayMap_X1
    (a : HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (1 : Fin (1 + 1)))) :
    awayX01Equiv (HomogeneousLocalization.awayMap 𝒜1 hdegX0 (mul_comm _ _) a) =
      toLaurentInv (awayX1Equiv a) := by
  obtain ⟨p, rfl⟩ := awayX1Equiv.symm.surjective a
  rw [RingEquiv.apply_symm_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow, map_mul, map_pow]
      have hC : awayX01Equiv (HomogeneousLocalization.awayMap 𝒜1 hdegX0 (mul_comm _ _)
          (awayX1Equiv.symm (Polynomial.C c))) = toLaurentInv (Polynomial.C c) := by
        have h1 : awayX1Equiv.symm (Polynomial.C c) =
            HomogeneousLocalization.fromZeroRingHom 𝒜1 _ (coeffToDegZero (ZMod 2) 1 c) := by
          change polyToAwayX1 (Polynomial.C c) = _
          rw [polyToAwayX1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rfl
        rw [h1, HomogeneousLocalization.awayMap_fromZeroRingHom, toLaurentInv,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, ← laurentToAwayX01_C c]
        exact awayX01Equiv.apply_symm_apply (LaurentPolynomial.C c)
      have hX : awayX01Equiv (HomogeneousLocalization.awayMap 𝒜1 hdegX0 (mul_comm _ _)
          (awayX1Equiv.symm Polynomial.X)) = toLaurentInv Polynomial.X := by
        have h1 : awayX1Equiv.symm Polynomial.X = x0OverX1 := by
          change polyToAwayX1 Polynomial.X = x0OverX1
          rw [polyToAwayX1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        have h2 : HomogeneousLocalization.awayMap 𝒜1 hdegX0 (mul_comm _ _) x0OverX1 =
            x1OverX0Unit.inv := by
          apply HomogeneousLocalization.val_injective
          have hmk : x0OverX1 = HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 0, hdegX0⟩,
              ⟨MvPolynomial.X 1 ^ 1, by simpa using hdegX1⟩,
              (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ := by
            apply HomogeneousLocalization.val_injective
            simp [x0OverX1, HomogeneousLocalization.val_mk]
          rw [hmk, HomogeneousLocalization.val_awayMap_mk]
          change Localization.mk _ _ = (HomogeneousLocalization.mk ⟨2,
            ⟨MvPolynomial.X 0 ^ 2, MvPolynomial.isHomogeneous_X_pow 0 2⟩,
            ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hdegX01⟩,
            (Submonoid.mem_powers_iff _ _).mpr ⟨1, pow_one _⟩⟩).val
          rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff]
          refine Localization.r_of_eq ?_
          change (MvPolynomial.X 0 * MvPolynomial.X 1) * (MvPolynomial.X 0 * MvPolynomial.X 0 ^ 1) =
            (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 1 * MvPolynomial.X 0 ^ 2
          ring
        rw [h1, h2, toLaurentInv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        have hinv : x1OverX0Unit.inv = (x1OverX0Unit ^ (-1 : ℤ)).val := by simp
        rw [hinv]
        exact awayX01ToLaurent_zpow (-1)
      rw [hC, hX]

noncomputable def secU0Equiv : (X1.presheaf.obj (op U0) : Type) ≃+* Polynomial (ZMod 2) :=
  (Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0) hdegX0
    zero_lt_one).symm.commRingCatIsoToRingEquiv.trans
    awayX0Equiv

noncomputable def secU1Equiv : (X1.presheaf.obj (op U1) : Type) ≃+* Polynomial (ZMod 2) :=
  (Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1
    zero_lt_one).symm.commRingCatIsoToRingEquiv.trans
    awayX1Equiv

lemma secU1Equiv_symm_X :
    secU1Equiv.symm Polynomial.X =
      (Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).hom x0OverX1 := by
  change (Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).hom
    (polyToAwayX1 Polynomial.X) = _
  rw [polyToAwayX1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

noncomputable def secU01Equiv :
    (X1.presheaf.obj (op U01) : Type) ≃+* LaurentPolynomial (ZMod 2) :=
  ((X1.presheaf.mapIso (eqToIso U01_eq_basicOpen).op).symm ≪≫
    (Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0 * MvPolynomial.X 1) hdegX01
      (by omega)).symm).commRingCatIsoToRingEquiv.trans awayX01Equiv

lemma secU01Equiv_res_U0 (s : X1.presheaf.obj (op U0)) :
    secU01Equiv (X1.presheaf.map (homOfLE inf_le_left : U01 ⟶ U0).op s) =
      Polynomial.toLaurent (secU0Equiv s) := by
  obtain ⟨a, rfl⟩ :=
    (Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0) hdegX0
      zero_lt_one).commRingCatIsoToRingEquiv.surjective s
  have h1 : secU0Equiv ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).hom a) =
      awayX0Equiv a := by
    change awayX0Equiv
      ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).inv
        ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).hom a)) = awayX0Equiv a
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]
    rfl
  change secU01Equiv (X1.presheaf.map (homOfLE inf_le_left : U01 ⟶ U0).op
    ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).hom a)) =
    Polynomial.toLaurent (secU0Equiv
      ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).hom a))
  rw [h1, ← awayX01Equiv_awayMap_X0 a]
  have hcompat := Proj.awayMap_awayToSection 𝒜1 hdegX1
    (x := MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1) rfl
  have hcompat_a := ConcreteCategory.congr_hom hcompat a
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hcompat_a
  have hres : (X1.presheaf.map (eqToIso U01_eq_basicOpen).op.inv)
      (X1.presheaf.map (homOfLE inf_le_left : U01 ⟶ U0).op
        ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).hom a)) =
      (Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0 * MvPolynomial.X 1) hdegX01 (by omega)).hom
        (HomogeneousLocalization.awayMap 𝒜1 hdegX1 rfl a) := by
    have hcomp_eq : (homOfLE inf_le_left : U01 ⟶ U0).op ≫ (eqToIso U01_eq_basicOpen).op.inv =
        (homOfLE (Proj.basicOpen_mono 𝒜1 (MvPolynomial.X 0)
          (MvPolynomial.X 0 * MvPolynomial.X 1) ⟨_, rfl⟩ :
          (Proj.basicOpen 𝒜1 (MvPolynomial.X 0 * MvPolynomial.X 1) : X1.Opens) ≤ U0)).op :=
      Subsingleton.elim _ _
    have hmap : (X1.presheaf.map (homOfLE inf_le_left : U01 ⟶ U0).op ≫
        X1.presheaf.map (eqToIso U01_eq_basicOpen).op.inv)
        ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).hom a) =
        (X1.presheaf.map (homOfLE (Proj.basicOpen_mono 𝒜1 (MvPolynomial.X 0)
          (MvPolynomial.X 0 * MvPolynomial.X 1) ⟨_, rfl⟩ :
          (Proj.basicOpen 𝒜1 (MvPolynomial.X 0 * MvPolynomial.X 1) : X1.Opens) ≤ U0)).op)
        ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).hom a) := by
      rw [← Functor.map_comp, hcomp_eq]
      rfl
    exact hmap.trans hcompat_a.symm
  dsimp only [secU01Equiv, RingEquiv.trans_apply, Iso.trans_symm, Iso.commRingCatIsoToRingEquiv]
  change awayX01Equiv
    ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0 * MvPolynomial.X 1) hdegX01 (by omega)).inv
      ((X1.presheaf.map (eqToIso U01_eq_basicOpen).op.inv)
        (X1.presheaf.map (homOfLE inf_le_left : U01 ⟶ U0).op
          ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).hom a)))) = _
  rw [hres]
  simp

lemma secU01Equiv_res_U1 (s : X1.presheaf.obj (op U1)) :
    secU01Equiv (X1.presheaf.map (homOfLE inf_le_right : U01 ⟶ U1).op s) =
      toLaurentInv (secU1Equiv s) := by
  obtain ⟨a, rfl⟩ :=
    (Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1
      zero_lt_one).commRingCatIsoToRingEquiv.surjective s
  have h1 : secU1Equiv ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).hom a) =
      awayX1Equiv a := by
    change awayX1Equiv
      ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).inv
        ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).hom a)) = awayX1Equiv a
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]
    rfl
  change secU01Equiv (X1.presheaf.map (homOfLE inf_le_right : U01 ⟶ U1).op
    ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).hom a)) =
    toLaurentInv (secU1Equiv
      ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).hom a))
  rw [h1, ← awayX01Equiv_awayMap_X1 a]
  have hcompat := Proj.awayMap_awayToSection 𝒜1 hdegX0
    (x := MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1) (mul_comm _ _)
  have hcompat_a := ConcreteCategory.congr_hom hcompat a
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hcompat_a
  have hres : (X1.presheaf.map (eqToIso U01_eq_basicOpen).op.inv)
      (X1.presheaf.map (homOfLE inf_le_right : U01 ⟶ U1).op
        ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).hom a)) =
      (Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0 * MvPolynomial.X 1) hdegX01 (by omega)).hom
        (HomogeneousLocalization.awayMap 𝒜1 hdegX0 (mul_comm _ _) a) := by
    have hcomp_eq : (homOfLE inf_le_right : U01 ⟶ U1).op ≫ (eqToIso U01_eq_basicOpen).op.inv =
        (homOfLE (Proj.basicOpen_mono 𝒜1 (MvPolynomial.X 1)
          (MvPolynomial.X 0 * MvPolynomial.X 1) ⟨_, mul_comm _ _⟩ :
          (Proj.basicOpen 𝒜1 (MvPolynomial.X 0 * MvPolynomial.X 1) : X1.Opens) ≤ U1)).op :=
      Subsingleton.elim _ _
    have hmap : (X1.presheaf.map (homOfLE inf_le_right : U01 ⟶ U1).op ≫
        X1.presheaf.map (eqToIso U01_eq_basicOpen).op.inv)
        ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).hom a) =
        (X1.presheaf.map (homOfLE (Proj.basicOpen_mono 𝒜1 (MvPolynomial.X 1)
          (MvPolynomial.X 0 * MvPolynomial.X 1) ⟨_, mul_comm _ _⟩ :
          (Proj.basicOpen 𝒜1 (MvPolynomial.X 0 * MvPolynomial.X 1) : X1.Opens) ≤ U1)).op)
        ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).hom a) := by
      rw [← Functor.map_comp, hcomp_eq]
      rfl
    exact hmap.trans hcompat_a.symm
  dsimp only [secU01Equiv, RingEquiv.trans_apply, Iso.trans_symm, Iso.commRingCatIsoToRingEquiv]
  change awayX01Equiv
    ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 0 * MvPolynomial.X 1) hdegX01 (by omega)).inv
      ((X1.presheaf.map (eqToIso U01_eq_basicOpen).op.inv)
        (X1.presheaf.map (homOfLE inf_le_right : U01 ⟶ U1).op
          ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).hom a)))) = _
  rw [hres]
  simp

lemma projOne_iSup_eq_top : (⨆ i : Fin 2, if i = 0 then U0 else U1) = ⊤ := by
  apply top_unique
  rw [← U0_sup_U1]
  exact sup_le (le_iSup (fun i : Fin 2 => if i = 0 then U0 else U1) 0)
    (le_iSup (fun i : Fin 2 => if i = 0 then U0 else U1) 1)

lemma projOne_isSmooth : Smooth (projectiveSpaceToSpec (ZMod 2) 1) := by
  have hAff : ∀ i : (X1.openCoverOfIsOpenCover (fun j : Fin 2 => if j = 0 then U0 else U1)
        projOne_iSup_eq_top).I₀,
      IsAffine ((X1.openCoverOfIsOpenCover (fun j : Fin 2 => if j = 0 then U0 else U1)
        projOne_iSup_eq_top).X i) := fun (i : Fin 2) => by
    fin_cases i
    · exact Proj.isAffineOpen_basicOpen 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one
    · exact Proj.isAffineOpen_basicOpen 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one
  refine HasRingHomProperty.of_source_openCover (P := @Smooth.{0})
    (X1.openCoverOfIsOpenCover (fun j : Fin 2 => if j = 0 then U0 else U1) projOne_iSup_eq_top)
    fun (i : Fin 2) => ?_
  have hpoly : RingHom.Smooth (Polynomial.C : ZMod 2 →+* Polynomial (ZMod 2)) := by
    rw [show (Polynomial.C : ZMod 2 →+* Polynomial (ZMod 2)) =
      algebraMap (ZMod 2) (Polynomial (ZMod 2)) from rfl, RingHom.smooth_def]
    exact ⟨RingHom.formallySmooth_algebraMap.mpr inferInstance,
      RingHom.finitePresentation_algebraMap.mpr inferInstance⟩
  have hAff_i : IsAffine ((X1.openCoverOfIsOpenCover
      (fun j : Fin 2 => if j = 0 then U0 else U1) projOne_iSup_eq_top).X i) := hAff i
  fin_cases i
  · change RingHom.Smooth ((U0.ι ≫ projectiveSpaceToSpec (ZMod 2) 1).appTop).hom
    have hcomp : (Proj.basicOpenIsoSpec 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).inv ≫
        (U0.ι ≫ projectiveSpaceToSpec (ZMod 2) 1) =
        Spec.map (CommRingCat.ofHom
          ((HomogeneousLocalization.fromZeroRingHom 𝒜1 _).comp (coeffToDegZero (ZMod 2) 1))) := by
      change (Proj.awayι 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one) ≫
        (Proj.toSpecZero 𝒜1 ≫ Spec.map (CommRingCat.ofHom (coeffToDegZero (ZMod 2) 1))) = _
      rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
      rfl
    have hs : Smooth ((Proj.basicOpenIsoSpec 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).inv ≫
        (U0.ι ≫ projectiveSpaceToSpec (ZMod 2) 1)) := by
      rw [hcomp, HasRingHomProperty.Spec_iff (P := @Smooth.{0})]
      have heq : (HomogeneousLocalization.fromZeroRingHom 𝒜1 _).comp (coeffToDegZero (ZMod 2) 1) =
          awayX0Equiv.symm.toRingHom.comp Polynomial.C := RingHom.ext fun c => by
        change HomogeneousLocalization.fromZeroRingHom 𝒜1 _ (coeffToDegZero (ZMod 2) 1 c) =
          polyToAwayX0 (Polynomial.C c)
        rw [polyToAwayX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      rw [CommRingCat.hom_ofHom, heq]
      exact RingHom.Smooth.respectsIso.1 _ _ hpoly
    have hApp : RingHom.Smooth
        (((Proj.basicOpenIsoSpec 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).inv ≫
        (U0.ι ≫ projectiveSpaceToSpec (ZMod 2) 1)).appTop).hom :=
      (HasRingHomProperty.iff_of_isAffine (P := @Smooth.{0})).mp hs
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at hApp
    exact (RingHom.Smooth.respectsIso.cancel_right_isIso _
      ((Scheme.Γ.mapIso
        (Proj.basicOpenIsoSpec 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one).symm.op).hom)).mp
      hApp
  · change RingHom.Smooth ((U1.ι ≫ projectiveSpaceToSpec (ZMod 2) 1).appTop).hom
    have hcomp : (Proj.basicOpenIsoSpec 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).inv ≫
        (U1.ι ≫ projectiveSpaceToSpec (ZMod 2) 1) =
        Spec.map (CommRingCat.ofHom
          ((HomogeneousLocalization.fromZeroRingHom 𝒜1 _).comp (coeffToDegZero (ZMod 2) 1))) := by
      change (Proj.awayι 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one) ≫
        (Proj.toSpecZero 𝒜1 ≫ Spec.map (CommRingCat.ofHom (coeffToDegZero (ZMod 2) 1))) = _
      rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
      rfl
    have hs : Smooth ((Proj.basicOpenIsoSpec 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).inv ≫
        (U1.ι ≫ projectiveSpaceToSpec (ZMod 2) 1)) := by
      rw [hcomp, HasRingHomProperty.Spec_iff (P := @Smooth.{0})]
      have heq : (HomogeneousLocalization.fromZeroRingHom 𝒜1 _).comp (coeffToDegZero (ZMod 2) 1) =
          awayX1Equiv.symm.toRingHom.comp Polynomial.C := RingHom.ext fun c => by
        change HomogeneousLocalization.fromZeroRingHom 𝒜1 _ (coeffToDegZero (ZMod 2) 1 c) =
          polyToAwayX1 (Polynomial.C c)
        rw [polyToAwayX1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      rw [CommRingCat.hom_ofHom, heq]
      exact RingHom.Smooth.respectsIso.1 _ _ hpoly
    have hApp : RingHom.Smooth
        (((Proj.basicOpenIsoSpec 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).inv ≫
        (U1.ι ≫ projectiveSpaceToSpec (ZMod 2) 1)).appTop).hom :=
      (HasRingHomProperty.iff_of_isAffine (P := @Smooth.{0})).mp hs
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at hApp
    exact (RingHom.Smooth.respectsIso.cancel_right_isIso _
      ((Scheme.Γ.mapIso
        (Proj.basicOpenIsoSpec 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).symm.op).hom)).mp
      hApp

lemma projOne_isIntegral : IsIntegral X1 := by
  have hDom0 : IsDomain (HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (0 : Fin (1 + 1)))) :=
    Function.Injective.isDomain awayX0Equiv.toRingHom awayX0Equiv.injective
  have hDom1 : IsDomain (HomogeneousLocalization.Away 𝒜1 (MvPolynomial.X (1 : Fin (1 + 1)))) :=
    Function.Injective.isDomain awayX1Equiv.toRingHom awayX1Equiv.injective
  have hDom01 : IsDomain (HomogeneousLocalization.Away 𝒜1
      (MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X 1)) :=
    Function.Injective.isDomain awayX01Equiv.toRingHom awayX01Equiv.injective
  let e0 : U0.toScheme ≅ Spec (CommRingCat.of _) :=
    Proj.basicOpenIsoSpec 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one
  let e1 : U1.toScheme ≅ Spec (CommRingCat.of _) :=
    Proj.basicOpenIsoSpec 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one
  let e01 : U01.toScheme ≅ Spec (CommRingCat.of _) :=
    X1.isoOfEq U01_eq_basicOpen ≪≫
      Proj.basicOpenIsoSpec 𝒜1 (MvPolynomial.X 0 * MvPolynomial.X 1) hdegX01 (by omega)
  have hRedU0 : IsReduced U0.toScheme := isReduced_of_isOpenImmersion e0.hom
  have hRedU1 : IsReduced U1.toScheme := isReduced_of_isOpenImmersion e1.hom
  have hRedStalk : ∀ x : X1, _root_.IsReduced (X1.presheaf.stalk x) := fun x => by
    have hx : x ∈ (U0 : Set X1) ∨ x ∈ (U1 : Set X1) := by
      have : x ∈ (U0 ⊔ U1 : X1.Opens) := by rw [U0_sup_U1]; trivial
      exact this
    rcases hx with hx0 | hx1
    · have := ((IsOpenImmersion.iff_isIso_stalkMap (f := U0.ι)).mp inferInstance).2 ⟨x, hx0⟩
      have := isReduced_stalk_of_isReduced (X := U0.toScheme) ⟨x, hx0⟩
      exact isReduced_of_injective _
        (asIso (U0.ι.stalkMap ⟨x, hx0⟩)).commRingCatIsoToRingEquiv.injective
    · have := ((IsOpenImmersion.iff_isIso_stalkMap (f := U1.ι)).mp inferInstance).2 ⟨x, hx1⟩
      have := isReduced_stalk_of_isReduced (X := U1.toScheme) ⟨x, hx1⟩
      exact isReduced_of_injective _
        (asIso (U1.ι.stalkMap ⟨x, hx1⟩)).commRingCatIsoToRingEquiv.injective
  have : IsReduced X1 := isReduced_of_isReduced_stalk X1
  have hIrrU0 : IrreducibleSpace U0.toScheme :=
    e0.hom.homeomorph.irreducibleSpace_iff.mpr PrimeSpectrum.irreducibleSpace
  have hIrrU1 : IrreducibleSpace U1.toScheme :=
    e1.hom.homeomorph.irreducibleSpace_iff.mpr PrimeSpectrum.irreducibleSpace
  have hIrrU01 : IrreducibleSpace U01.toScheme :=
    e01.hom.homeomorph.irreducibleSpace_iff.mpr PrimeSpectrum.irreducibleSpace
  have hU0_pre : IsPreirreducible (U0 : Set X1) := by
    have := hIrrU0.isPreirreducible_univ.image U0.ι.base U0.ι.continuous.continuousOn
    have hr : Set.range U0.ι.base = (U0 : Set X1) := by
      have := congrArg (fun W : X1.Opens => (W : Set X1)) U0.opensRange_ι
      exact this
    rwa [Set.image_univ, hr] at this
  have hU1_pre : IsPreirreducible (U1 : Set X1) := by
    have := hIrrU1.isPreirreducible_univ.image U1.ι.base U1.ι.continuous.continuousOn
    have hr : Set.range U1.ι.base = (U1 : Set X1) := by
      have := congrArg (fun W : X1.Opens => (W : Set X1)) U1.opensRange_ι
      exact this
    rwa [Set.image_univ, hr] at this
  have hU01_ne : (U01 : Set X1).Nonempty := by
    obtain ⟨x⟩ := hIrrU01.toNonempty
    have hr : Set.range U01.ι.base = (U01 : Set X1) :=
      congrArg (fun W : X1.Opens => (W : Set X1)) U01.opensRange_ι
    exact ⟨U01.ι.base x, hr ▸ ⟨x, rfl⟩⟩
  have hX1_ne : Nonempty X1 := ⟨hU01_ne.choose⟩
  have hX1_irr : IrreducibleSpace X1 :=
    { toPreirreducibleSpace := ⟨fun V W hV hW hVne hWne => by
        have hmeet : ∀ (Z : Set X1), IsOpen Z → Z.Nonempty → (Z ∩ (U01 : Set X1)).Nonempty :=
          fun Z hZ ⟨z, hz⟩ => by
            have hz01 : z ∈ (U0 : Set X1) ∨ z ∈ (U1 : Set X1) := by
              have : z ∈ (U0 ⊔ U1 : X1.Opens) := by rw [U0_sup_U1]; trivial
              exact this
            rcases hz01 with hz0 | hz1
            · obtain ⟨y, _, hyZ, hy01⟩ := hU0_pre Z (U01 : Set X1) hZ U01.isOpen
                ⟨z, hz0, hz⟩ ⟨hU01_ne.choose, hU01_ne.choose_spec.1, hU01_ne.choose_spec⟩
              exact ⟨y, hyZ, hy01⟩
            · obtain ⟨y, _, hyZ, hy01⟩ := hU1_pre Z (U01 : Set X1) hZ U01.isOpen
                ⟨z, hz1, hz⟩ ⟨hU01_ne.choose, hU01_ne.choose_spec.2, hU01_ne.choose_spec⟩
              exact ⟨y, hyZ, hy01⟩
        obtain ⟨v, hvV, hv01⟩ := hmeet V hV (by simpa using hVne)
        obtain ⟨w, hwW, hw01⟩ := hmeet W hW (by simpa using hWne)
        obtain ⟨y, _, hyV, hyW⟩ := hU0_pre V W hV hW ⟨v, hv01.1, hvV⟩ ⟨w, hw01.1, hwW⟩
        exact ⟨y, trivial, hyV, hyW⟩⟩
      toNonempty := hX1_ne }
  exact isIntegral_of_irreducibleSpace_of_isReduced X1

lemma projOne_isSmoothProjective :
    IsSmoothProjectiveVariety (ZMod 2) X1 (projectiveSpaceToSpec (ZMod 2) 1) :=
  ⟨projOne_isIntegral, projOne_isSmooth, 1, 𝟙 X1, inferInstance, Category.id_comp _⟩

local instance : IsIntegral X1 := projOne_isIntegral

abbrev P2 : Type := Polynomial (ZMod 2)
abbrev K2 : Type := RatFunc (ZMod 2)

/-- Reversed polynomial `∑_{k=0}^d p_{d-k} X^k` of degree at most `d`. -/
noncomputable def revPoly (d : ℕ) (p : P2) : P2 :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff (d - k)) * Polynomial.X ^ k

/-- Evaluation `𝔽₂[T] →+* 𝔽₂(T)` sending `T ↦ T⁻¹`. -/
noncomputable def evalInv : P2 →+* K2 :=
  Polynomial.eval₂RingHom RatFunc.C (RatFunc.X : K2)⁻¹

lemma ratFunc_X_ne_zero : (RatFunc.X : K2) ≠ 0 := by
  intro h
  have : (Polynomial.X : P2) = 0 :=
    IsFractionRing.injective P2 K2 (by simpa [RatFunc.algebraMap_X] using h)
  exact Polynomial.X_ne_zero this

lemma revPoly_coeff (d : ℕ) (p : P2) (m : ℕ) :
    (revPoly d p).coeff m = if m ≤ d then p.coeff (d - m) else 0 := by
  rw [revPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m ≤ d
  · rw [if_pos hm, Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; rw [if_neg (Ne.symm hkm)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  · rw [if_neg hm, Finset.sum_eq_zero]
    intro k hk
    have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [if_neg (fun h : m = k => hm (h.symm ▸ hkd))]

lemma revPoly_coeff_zero (d : ℕ) (p : P2) : (revPoly d p).coeff 0 = p.coeff d := by
  simp [revPoly_coeff]

lemma revPoly_coeff_self (d : ℕ) (p : P2) : (revPoly d p).coeff d = p.coeff 0 := by
  simp [revPoly_coeff]

lemma revPoly_natDegree_le (d : ℕ) (p : P2) : (revPoly d p).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [revPoly_coeff, if_neg (not_le_of_gt hm)]

lemma evalInv_revPoly (d : ℕ) (p : P2) (hp : p.natDegree ≤ d) :
    evalInv (revPoly d p) = (RatFunc.X : K2)⁻¹ ^ d * algebraMap P2 K2 p := by
  have hX : (RatFunc.X : K2) ≠ 0 := ratFunc_X_ne_zero
  have hp_sum : p = ∑ j ∈ Finset.range (d + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  conv_rhs => rw [hp_sum]
  rw [revPoly, map_sum, map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k =>
    (RatFunc.X : K2)⁻¹ ^ d * (algebraMap P2 K2) (Polynomial.C (p.coeff k) * Polynomial.X ^ k))
    (d + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hsub : d + 1 - 1 - k = d - k := by omega
  rw [hsub, map_mul, map_pow, map_mul, map_pow, evalInv, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [mul_left_comm]
  congr 1
  have hpow : (RatFunc.X : K2)⁻¹ ^ d * (RatFunc.X : K2) ^ (d - k) = (RatFunc.X : K2)⁻¹ ^ k := by
    calc (RatFunc.X : K2)⁻¹ ^ d * (RatFunc.X : K2) ^ (d - k)
        = ((RatFunc.X : K2)⁻¹ ^ k * (RatFunc.X : K2)⁻¹ ^ (d - k)) * (RatFunc.X : K2) ^ (d - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkd]
      _ = (RatFunc.X : K2)⁻¹ ^ k * (((RatFunc.X : K2)⁻¹ * (RatFunc.X : K2)) ^ (d - k)) := by
          rw [mul_assoc, ← mul_pow]
      _ = (RatFunc.X : K2)⁻¹ ^ k := by rw [inv_mul_cancel₀ hX, one_pow, mul_one]
  exact hpow.symm

lemma X_pow_mul_evalInv (d : ℕ) (p : P2) (hp : p.natDegree ≤ d) :
    (RatFunc.X : K2) ^ d * evalInv p = algebraMap P2 K2 (revPoly d p) := by
  have hX : (RatFunc.X : K2) ≠ 0 := ratFunc_X_ne_zero
  have hp_sum : p = ∑ j ∈ Finset.range (d + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  conv_lhs => rw [hp_sum]
  rw [revPoly, map_sum, map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k =>
    (RatFunc.X : K2) ^ d * evalInv (Polynomial.C (p.coeff k) * Polynomial.X ^ k)) (d + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hsub : d + 1 - 1 - k = d - k := by omega
  rw [hsub, map_mul, map_pow, map_mul, map_pow, evalInv, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [mul_left_comm]
  congr 1
  calc (RatFunc.X : K2) ^ d * (RatFunc.X : K2)⁻¹ ^ (d - k)
      = ((RatFunc.X : K2) ^ k * (RatFunc.X : K2) ^ (d - k)) * (RatFunc.X : K2)⁻¹ ^ (d - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkd]
    _ = (RatFunc.X : K2) ^ k * (((RatFunc.X : K2) * (RatFunc.X : K2)⁻¹) ^ (d - k)) := by
        rw [mul_assoc, ← mul_pow]
    _ = (RatFunc.X : K2) ^ k := by rw [mul_inv_cancel₀ hX, one_pow, mul_one]

/-- Elements of `𝔽₂(T)` regular at `∞` (i.e. in `𝔽₂[T⁻¹]_{(T⁻¹)}`). -/
def isRegularAtInf (f : K2) : Prop :=
  ∃ u v : P2, v.coeff 0 ≠ 0 ∧ f = evalInv u / evalInv v

/-- Elements of `𝔽₂(T)` regular at the finite place `q` (i.e. in `𝔽₂[T]_{(q)}`). -/
def isRegularAtFinite (q : P2) (f : K2) : Prop :=
  ∃ a b : P2, ¬ (q ∣ b) ∧ f = algebraMap P2 K2 a / algebraMap P2 K2 b

lemma evalInv_ne_zero_of_coeff_zero_ne_zero {v : P2} (hv : v.coeff 0 ≠ 0) :
    evalInv v ≠ 0 := by
  intro h0
  have hrev := X_pow_mul_evalInv v.natDegree v le_rfl
  rw [h0, mul_zero] at hrev
  have hrev0 : revPoly v.natDegree v = 0 :=
    IsFractionRing.injective P2 K2 (by simpa using hrev.symm)
  have hc := congrArg (fun p : P2 => p.coeff v.natDegree) hrev0
  rw [revPoly_coeff_self, Polynomial.coeff_zero] at hc
  exact hv hc

lemma div_regularAtInf_of_natDegree_le {a b : P2} (hb : b ≠ 0)
    (h : a = 0 ∨ a.natDegree ≤ b.natDegree) :
    isRegularAtInf (algebraMap P2 K2 a / algebraMap P2 K2 b) := by
  rcases h with rfl | hdeg
  · refine ⟨0, 1, by simp, ?_⟩
    simp
  · let d := b.natDegree
    have hv0 : (revPoly d b).coeff 0 ≠ 0 := by
      rw [revPoly_coeff_zero]
      exact Polynomial.leadingCoeff_ne_zero.mpr hb
    refine ⟨revPoly d a, revPoly d b, hv0, ?_⟩
    rw [evalInv_revPoly d a hdeg, evalInv_revPoly d b le_rfl]
    have hXd : (RatFunc.X : K2)⁻¹ ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero ratFunc_X_ne_zero)
    rw [mul_div_mul_left _ _ hXd]

lemma poly_regularAtInf_iff (p : P2) :
    isRegularAtInf (algebraMap P2 K2 p) ↔ ∃ c : ZMod 2, p = Polynomial.C c := by
  constructor
  · rintro ⟨u, v, hv0, hf⟩
    let m := max u.natDegree v.natDegree
    have hv_ne : evalInv v ≠ 0 := evalInv_ne_zero_of_coeff_zero_ne_zero hv0
    have hmul : algebraMap P2 K2 p * evalInv v = evalInv u := by
      rw [hf, div_mul_cancel₀ _ hv_ne]
    have hmulX : algebraMap P2 K2 p * ((RatFunc.X : K2) ^ m * evalInv v) =
        (RatFunc.X : K2) ^ m * evalInv u := by
      rw [mul_left_comm, hmul]
    rw [X_pow_mul_evalInv m v (le_max_right _ _), X_pow_mul_evalInv m u (le_max_left _ _),
      ← map_mul] at hmulX
    have hpoly : p * revPoly m v = revPoly m u := IsFractionRing.injective P2 K2 hmulX
    have hrev_v_coeff : (revPoly m v).coeff m ≠ 0 := by
      rw [revPoly_coeff_self]; exact hv0
    have hrev_v_ne : revPoly m v ≠ 0 := fun h => hrev_v_coeff (by rw [h, Polynomial.coeff_zero])
    have hrev_v_deg : (revPoly m v).natDegree = m :=
      le_antisymm (revPoly_natDegree_le m v) (Polynomial.le_natDegree_of_ne_zero hrev_v_coeff)
    by_cases hp0 : p = 0
    · exact ⟨0, by rw [hp0, map_zero]⟩
    · have hdeg0 : p.natDegree = 0 := by
        have h1 : p.natDegree + (revPoly m v).natDegree = (revPoly m u).natDegree := by
          rw [← Polynomial.natDegree_mul hp0 hrev_v_ne, hpoly]
        have h2 : (revPoly m u).natDegree ≤ m := revPoly_natDegree_le m u
        omega
      exact ⟨p.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg0⟩
  · rintro ⟨c, rfl⟩
    refine ⟨Polynomial.C c, 1, by simp, ?_⟩
    simp [evalInv, RatFunc.algebraMap_C]

lemma regular_all_places_iff (f : K2) :
    (isRegularAtInf f ∧ ∀ q : P2, Irreducible q → isRegularAtFinite q f) ↔
      ∃ c : ZMod 2, f = RatFunc.C c := by
  constructor
  · rintro ⟨hinf, hfin⟩
    have hunit : IsUnit f.denom := by
      by_contra hnu
      obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu f.denom_ne_zero
      obtain ⟨a, b, hqb, hfab⟩ := hfin q hq_irr
      have hb0 : b ≠ 0 := fun hb => hqb (hb ▸ dvd_zero q)
      have hfd : f = algebraMap P2 K2 f.num / algebraMap P2 K2 f.denom :=
        (RatFunc.num_div_denom f).symm
      rw [hfd] at hfab
      have hbK : algebraMap P2 K2 b ≠ 0 :=
        (map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr hb0
      have hdK : algebraMap P2 K2 f.denom ≠ 0 :=
        (map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr f.denom_ne_zero
      have hcrossK : algebraMap P2 K2 (f.num * b) = algebraMap P2 K2 (f.denom * a) := by
        rw [map_mul, map_mul]
        exact ((div_eq_div_iff hdK hbK).mp hfab).trans (mul_comm _ _)
      have hcross : f.num * b = f.denom * a := IsFractionRing.injective P2 K2 hcrossK
      have hq_dvd_nb : q ∣ f.num * b := hcross ▸ dvd_mul_of_dvd_left hq_dvd a
      have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      have hq_dvd_num : q ∣ f.num := (hq_prime.dvd_or_dvd hq_dvd_nb).resolve_right hqb
      have hcop := RatFunc.isCoprime_num_denom f
      exact hq_irr.not_isUnit (hcop.isUnit_of_dvd' hq_dvd_num hq_dvd)
    obtain ⟨u, hu⟩ := hunit
    let p : P2 := f.num * (u⁻¹ : P2ˣ).val
    have hfp : f = algebraMap P2 K2 p := by
      rw [← RatFunc.num_div_denom f, ← hu]
      have huK : algebraMap P2 K2 (u : P2) ≠ 0 :=
        (map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr u.ne_zero
      rw [div_eq_iff huK, ← map_mul]
      congr 1
      change f.num = f.num * (u⁻¹ : P2ˣ).val * (u : P2)
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    rw [hfp] at hinf
    obtain ⟨c, hc⟩ := (poly_regularAtInf_iff p).mp hinf
    exact ⟨c, by rw [hfp, hc, RatFunc.algebraMap_C]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨(poly_regularAtInf_iff (Polynomial.C c)).mpr ⟨c, rfl⟩, fun q hq => ?_⟩
    exact ⟨Polynomial.C c, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), by
      simp [RatFunc.algebraMap_C]⟩

lemma mittagLeffler_inf (f : K2) :
    ∃ g : P2, isRegularAtInf (f - algebraMap P2 K2 g) := by
  let a := f.num
  let b := f.denom
  have hb : b ≠ 0 := f.denom_ne_zero
  let g := a / b
  let r := a % b
  refine ⟨g, ?_⟩
  have hdiv : b * g + r = a := EuclideanDomain.div_add_mod a b
  have hbK : algebraMap P2 K2 b ≠ 0 :=
    (map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr hb
  have hsub : f - algebraMap P2 K2 g = algebraMap P2 K2 r / algebraMap P2 K2 b := by
    rw [← RatFunc.num_div_denom f]
    change algebraMap P2 K2 a / algebraMap P2 K2 b - algebraMap P2 K2 g = _
    rw [sub_eq_iff_eq_add, div_eq_iff hbK, add_mul, div_mul_cancel₀ _ hbK, ← map_mul, ← map_add]
    congr 1
    rw [mul_comm, add_comm, hdiv]
  rw [hsub]
  refine div_regularAtInf_of_natDegree_le hb ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    have hlt := Polynomial.degree_mod_lt a hb
    exact le_of_lt (Polynomial.natDegree_lt_natDegree hr hlt)

lemma factor_pow_coprime (p : P2) (hp : Irreducible p) (b : P2) (hb : b ≠ 0) :
    ∃ (k : ℕ) (c : P2), b = p ^ k * c ∧ ¬ (p ∣ c) := by
  induction hn : b.natDegree using Nat.strong_induction_on generalizing b with
  | h n ih =>
      by_cases hpb : p ∣ b
      · obtain ⟨b', hb'⟩ := hpb
        have hb'0 : b' ≠ 0 := fun h => hb (by rw [hb', h, mul_zero])
        have hp_pos : 0 < p.natDegree := by
          by_contra h0
          push Not at h0
          have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
          have hp0 : p.coeff 0 ≠ 0 := fun h => hp.ne_zero (by rw [hc, h, map_zero])
          exact hp.not_isUnit
            (by rw [hc]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hp0))
        have hlt : b'.natDegree < n := by
          rw [← hn, hb', Polynomial.natDegree_mul hp.ne_zero hb'0]
          omega
        obtain ⟨k, c, hbc, hpc⟩ := ih b'.natDegree hlt b' hb'0 rfl
        exact ⟨k + 1, c, by rw [hb', hbc, pow_succ', mul_assoc], hpc⟩
      · exact ⟨0, b, by simp, hpb⟩

lemma mittagLeffler_finite (p : P2) (hp : Irreducible p) (f : K2) :
    ∃ g : K2,
      isRegularAtFinite p (f - g) ∧
      (∀ q : P2, Irreducible q → ¬ Associated p q → isRegularAtFinite q g) ∧
      isRegularAtInf g := by
  let a := f.num
  let b := f.denom
  have hb : b ≠ 0 := f.denom_ne_zero
  obtain ⟨k, c, hbc, hpc⟩ := factor_pow_coprime p hp b hb
  have hc0 : c ≠ 0 := fun h => hb (by rw [hbc, h, mul_zero])
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hcop : IsCoprime (p ^ k) c := (hp.coprime_iff_not_dvd.mpr hpc).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  let q₀ := (a * v) / p ^ k
  let r := (a * v) % p ^ k
  let g : K2 := algebraMap P2 K2 r / algebraMap P2 K2 (p ^ k)
  refine ⟨g, ?_, ?_, ?_⟩
  · refine ⟨a * u + c * q₀, c, hpc, ?_⟩
    have hdiv : p ^ k * q₀ + r = a * v := EuclideanDomain.div_add_mod (a * v) (p ^ k)
    have hpkK : algebraMap P2 K2 (p ^ k) ≠ 0 :=
      (map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr hpk0
    have hcK : algebraMap P2 K2 c ≠ 0 :=
      (map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr hc0
    have hbK : algebraMap P2 K2 b ≠ 0 :=
      (map_ne_zero_iff (algebraMap P2 K2) (IsFractionRing.injective P2 K2)).mpr hb
    rw [← RatFunc.num_div_denom f]
    change algebraMap P2 K2 a / algebraMap P2 K2 b -
        algebraMap P2 K2 r / algebraMap P2 K2 (p ^ k) =
      algebraMap P2 K2 (a * u + c * q₀) / algebraMap P2 K2 c
    rw [sub_eq_iff_eq_add, div_add_div _ _ hcK hpkK, div_eq_iff hbK, hbc, map_mul,
      mul_comm (algebraMap P2 K2 (p ^ k)), div_mul_cancel₀ _ (mul_ne_zero hcK hpkK)]
    have hpoly : a = (a * u + c * q₀) * p ^ k + c * r := by
      calc a = a * (u * p ^ k + v * c) := by rw [huv, mul_one]
        _ = a * u * p ^ k + c * (a * v) := by ring
        _ = a * u * p ^ k + c * (p ^ k * q₀ + r) := by rw [hdiv]
        _ = (a * u + c * q₀) * p ^ k + c * r := by ring
    conv_lhs => rw [hpoly]
    simp only [map_add, map_mul]
  · intro q hq hna
    refine ⟨r, p ^ k, ?_, rfl⟩
    intro hqdvd
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
    have hqp : q ∣ p := hq_prime.dvd_of_dvd_pow hqdvd
    obtain ⟨w, hw⟩ := hqp
    have hw_unit : IsUnit w := (hp.isUnit_or_isUnit hw).resolve_left hq.not_isUnit
    exact hna (Associated.symm ⟨hw_unit.unit, by simpa using hw.symm⟩)
  · refine div_regularAtInf_of_natDegree_le hpk0 ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      exact le_of_lt (Polynomial.natDegree_lt_natDegree hr (Polynomial.degree_mod_lt (a * v) hpk0))

lemma primeSpectrum_poly_compl_basicOpen_finite (f : P2) (hf : f ≠ 0) :
    {P : PrimeSpectrum P2 | f ∈ P.asIdeal}.Finite := by
  classical
  let S : Finset P2 := (UniqueFactorizationMonoid.factors f).toFinset
  have hsub : {P : PrimeSpectrum P2 | f ∈ P.asIdeal} ⊆
      (fun P : PrimeSpectrum P2 => P.asIdeal) ⁻¹'
        ((fun q : P2 => Ideal.span ({q} : Set P2)) '' (S : Set P2)) := by
    intro P hP
    have hP' : f ∈ P.asIdeal := hP
    simp only [Set.mem_preimage, Set.mem_image, Finset.mem_coe]
    obtain ⟨q, hq⟩ := Submodule.IsPrincipal.principal P.asIdeal
    have hq_eq : P.asIdeal = Ideal.span ({q} : Set P2) := hq
    have hq0 : q ≠ 0 := by
      intro h0
      rw [hq_eq, h0, Set.singleton_zero, Ideal.span_zero] at hP'
      exact hf hP'
    have hq_prime : Prime q :=
      (Ideal.span_singleton_prime hq0).mp (hq_eq ▸ P.isPrime)
    have hqf : q ∣ f := Ideal.mem_span_singleton.mp (hq_eq ▸ hP')
    obtain ⟨r, hr_mem, hr_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hf hq_prime.irreducible hqf
    refine ⟨r, Multiset.mem_toFinset.mpr hr_mem, ?_⟩
    rw [hq_eq, Ideal.span_singleton_eq_span_singleton]
    exact hr_assoc.symm
  have hfin_img : ((fun q : P2 => Ideal.span ({q} : Set P2)) '' (S : Set P2)).Finite :=
    (S.finite_toSet).image _
  have hinj : Function.Injective (fun P : PrimeSpectrum P2 => P.asIdeal) :=
    fun _ _ h => PrimeSpectrum.ext h
  exact (hfin_img.preimage (hinj.injOn)).subset hsub

lemma hU0_aff : IsAffineOpen U0 :=
  Proj.isAffineOpen_basicOpen 𝒜1 (MvPolynomial.X 0) hdegX0 zero_lt_one

lemma hU1_aff : IsAffineOpen U1 :=
  Proj.isAffineOpen_basicOpen 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one

local instance U0_nonempty : Nonempty U0 := by
  have : IsDomain (X1.presheaf.obj (op U0)) :=
    Function.Injective.isDomain secU0Equiv.toRingHom secU0Equiv.injective
  exact ⟨hU0_aff.isoSpec.inv ⟨⊥, Ideal.isPrime_bot⟩⟩

local instance U1_nonempty : Nonempty U1 := by
  have : IsDomain (X1.presheaf.obj (op U1)) :=
    Function.Injective.isDomain secU1Equiv.toRingHom secU1Equiv.injective
  exact ⟨hU1_aff.isoSpec.inv ⟨⊥, Ideal.isPrime_bot⟩⟩

local instance U01_nonempty : Nonempty U01 := by
  have h0 : (U0 : Set X1).Nonempty := ⟨U0_nonempty.some.1, U0_nonempty.some.2⟩
  have h1 : (U1 : Set X1).Nonempty := ⟨U1_nonempty.some.1, U1_nonempty.some.2⟩
  obtain ⟨z, hz⟩ := nonempty_preirreducible_inter U0.isOpen U1.isOpen h0 h1
  exact ⟨⟨z, hz⟩⟩

local instance U0_isFractionRing :
    IsFractionRing (X1.presheaf.obj (op U0)) X1.functionField :=
  functionField_isFractionRing_of_isAffineOpen X1 U0 hU0_aff

noncomputable def kEquiv : (X1.functionField : Type) ≃+* K2 :=
  IsFractionRing.ringEquivOfRingEquiv secU0Equiv

lemma kEquiv_germ_U0 (s : X1.presheaf.obj (op U0)) :
    kEquiv (X1.germToFunctionField U0 s) = algebraMap P2 K2 (secU0Equiv s) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap secU0Equiv s

lemma kEquiv_germ_U1 (s : X1.presheaf.obj (op U1)) :
    kEquiv (X1.germToFunctionField U1 s) = evalInv (secU1Equiv s) := by
  obtain ⟨p, rfl⟩ := secU1Equiv.symm.surjective s
  rw [RingEquiv.apply_symm_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow, map_mul, map_pow]
      have hC : kEquiv (X1.germToFunctionField U1 (secU1Equiv.symm (Polynomial.C c))) =
          evalInv (Polynomial.C c) := by
        have hres_eq : X1.presheaf.map (homOfLE inf_le_right : U01 ⟶ U1).op
              (secU1Equiv.symm (Polynomial.C c)) =
            X1.presheaf.map (homOfLE inf_le_left : U01 ⟶ U0).op
              (secU0Equiv.symm (Polynomial.C c)) := by
          apply secU01Equiv.injective
          rw [secU01Equiv_res_U1, secU01Equiv_res_U0, RingEquiv.apply_symm_apply,
            RingEquiv.apply_symm_apply, Polynomial.toLaurent_C, toLaurentInv,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        have hg_eq : X1.germToFunctionField U1 (secU1Equiv.symm (Polynomial.C c)) =
            X1.germToFunctionField U0 (secU0Equiv.symm (Polynomial.C c)) := by
          have h1 := X1.presheaf.germ_res_apply (homOfLE inf_le_right : U01 ⟶ U1) (genericPoint X1)
            (((genericPoint_spec X1).mem_open_set_iff U01.isOpen).mpr (by simpa using U01_nonempty))
            (secU1Equiv.symm (Polynomial.C c))
          have h2 := X1.presheaf.germ_res_apply (homOfLE inf_le_left : U01 ⟶ U0) (genericPoint X1)
            (((genericPoint_spec X1).mem_open_set_iff U01.isOpen).mpr (by simpa using U01_nonempty))
            (secU0Equiv.symm (Polynomial.C c))
          exact h1.symm.trans ((congrArg (X1.germToFunctionField U01) hres_eq).trans h2)
        rw [hg_eq, kEquiv_germ_U0, RingEquiv.apply_symm_apply, RatFunc.algebraMap_C,
          evalInv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      have hX : kEquiv (X1.germToFunctionField U1 (secU1Equiv.symm Polynomial.X)) =
          evalInv Polynomial.X := by
        have hprod_U01 : X1.presheaf.map (homOfLE inf_le_right : U01 ⟶ U1).op
              (secU1Equiv.symm Polynomial.X) *
            X1.presheaf.map (homOfLE inf_le_left : U01 ⟶ U0).op
              (secU0Equiv.symm Polynomial.X) = 1 := by
          apply secU01Equiv.injective
          rw [map_mul, map_one, secU01Equiv_res_U1, secU01Equiv_res_U0, RingEquiv.apply_symm_apply,
            RingEquiv.apply_symm_apply, Polynomial.toLaurent_X, toLaurentInv,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, ← LaurentPolynomial.T_add,
            neg_add_cancel, LaurentPolynomial.T_zero]
        have h1 := X1.presheaf.germ_res_apply (homOfLE inf_le_right : U01 ⟶ U1) (genericPoint X1)
          (((genericPoint_spec X1).mem_open_set_iff U01.isOpen).mpr (by simpa using U01_nonempty))
          (secU1Equiv.symm Polynomial.X)
        have h2 := X1.presheaf.germ_res_apply (homOfLE inf_le_left : U01 ⟶ U0) (genericPoint X1)
          (((genericPoint_spec X1).mem_open_set_iff U01.isOpen).mpr (by simpa using U01_nonempty))
          (secU0Equiv.symm Polynomial.X)
        have hprodK : kEquiv (X1.germToFunctionField U1 (secU1Equiv.symm Polynomial.X)) *
            (RatFunc.X : K2) = 1 := by
          have := congrArg (fun z => kEquiv (X1.germToFunctionField U01 z)) hprod_U01
          rw [map_mul, map_mul, map_one, map_one, h1, h2, kEquiv_germ_U0,
            RingEquiv.apply_symm_apply, RatFunc.algebraMap_X] at this
          exact this
        rw [evalInv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        exact eq_inv_of_mul_eq_one_left hprodK
      rw [hC, hX]

/-- The stalk subring `𝒪_{X₁, x} ⊆ K(X₁)`. -/
noncomputable def stalkSubring (x : X1) : Subring X1.functionField :=
  (algebraMap (X1.presheaf.stalk x) X1.functionField).range

lemma stalkSubring_genericPoint : stalkSubring (genericPoint X1) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨f, ?_⟩
  change X1.presheaf.stalkSpecializes ((genericPoint_spec X1).specializes trivial) f = f
  have hsp : X1.presheaf.stalkSpecializes ((genericPoint_spec X1).specializes trivial) = 𝟙 _ :=
    X1.presheaf.stalkSpecializes_refl _
  rw [hsp]
  rfl

lemma mem_stalkSubring_iff_of_isAffineOpen {U : X1.Opens} (hU : IsAffineOpen U)
    (x : X1) (hx : x ∈ U) (f : X1.functionField) :
    f ∈ stalkSubring x ↔
      ∃ (a b : X1.presheaf.obj (op U)),
        b ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
        f = (have : Nonempty U := ⟨⟨x, hx⟩⟩;
          X1.germToFunctionField U a / X1.germToFunctionField U b) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let _ : Algebra (X1.presheaf.obj (op U)) (X1.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X1.presheaf ⟨x, hx⟩
  have hloc : IsLocalization.AtPrime (X1.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hsurj⟩ :=
      IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl g
    refine ⟨a, b, hb, ?_⟩
    have hb0 : b ≠ 0 := fun h => hb (h ▸ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.zero_mem)
    have hbK : X1.germToFunctionField U b ≠ 0 := fun h =>
      hb0 (X1.germToFunctionField_injective U (h.trans (map_zero _).symm))
    have hmul : algebraMap (X1.presheaf.stalk x) X1.functionField g * X1.germToFunctionField U b =
        X1.germToFunctionField U a := by
      have h1 := congrArg (algebraMap (X1.presheaf.stalk x) X1.functionField) hsurj
      rw [map_mul] at h1
      have ha : algebraMap (X1.presheaf.stalk x) X1.functionField
          (algebraMap (X1.presheaf.obj (op U)) (X1.presheaf.stalk x) a) =
          X1.germToFunctionField U a := X1.algebraMap_germ_eq_germToFunctionField hx a
      have hb_eq : algebraMap (X1.presheaf.stalk x) X1.functionField
          (algebraMap (X1.presheaf.obj (op U)) (X1.presheaf.stalk x) b) =
          X1.germToFunctionField U b := X1.algebraMap_germ_eq_germToFunctionField hx b
      rw [ha, hb_eq] at h1
      exact h1
    exact (eq_div_iff hbK).mpr hmul
  · rintro ⟨a, b, hb, rfl⟩
    have hu : IsUnit (X1.presheaf.germ U x hx b) :=
      IsLocalization.map_units (M := (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
        (X1.presheaf.stalk x) ⟨b, hb⟩
    refine ⟨X1.presheaf.germ U x hx a * (hu.unit⁻¹).val, ?_⟩
    have hb0 : b ≠ 0 := fun h => hb (h ▸ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.zero_mem)
    have hbK : X1.germToFunctionField U b ≠ 0 := fun h =>
      hb0 (X1.germToFunctionField_injective U (h.trans (map_zero _).symm))
    rw [eq_div_iff hbK, map_mul, mul_assoc, ← X1.algebraMap_germ_eq_germToFunctionField hx b,
      ← map_mul]
    have hinv : (hu.unit⁻¹).val * X1.presheaf.germ U x hx b = 1 := by
      change (hu.unit⁻¹).val * hu.unit.val = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hinv, map_one, mul_one, X1.algebraMap_germ_eq_germToFunctionField hx a]

lemma stalkSubring_U0_exists_irred (x : X1) (hx0 : x ∈ U0) (hxne : x ≠ genericPoint X1) :
    ∃ p : P2, Irreducible p ∧
      (PrimeSpectrum.comap secU0Equiv.symm.toRingHom (hU0_aff.primeIdealOf ⟨x, hx0⟩)).asIdeal =
        Ideal.span {p} ∧
      ∀ f : X1.functionField, f ∈ stalkSubring x ↔ isRegularAtFinite p (kEquiv f) := by
  let P : PrimeSpectrum P2 :=
    PrimeSpectrum.comap secU0Equiv.symm.toRingHom (hU0_aff.primeIdealOf ⟨x, hx0⟩)
  have hPne : P ≠ ⊥ := by
    intro hbot
    apply hxne
    have h1 : hU0_aff.primeIdealOf ⟨x, hx0⟩ = (⊥ : PrimeSpectrum (X1.presheaf.obj (op U0))) := by
      apply PrimeSpectrum.ext
      ext s
      have := congrArg (fun Q : PrimeSpectrum P2 => secU0Equiv s ∈ Q.asIdeal) hbot
      simpa [P, PrimeSpectrum.comap] using this
    have : IsDomain (X1.presheaf.obj (op U0)) :=
      Function.Injective.isDomain secU0Equiv.toRingHom secU0Equiv.injective
    have hgen : hU0_aff.primeIdealOf
        ⟨genericPoint X1, ((genericPoint_spec X1).mem_open_set_iff U0.isOpen).mpr
          (by simpa using U0_nonempty)⟩ = ⊥ := by
      rw [hU0_aff.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    have hfrom := congrArg hU0_aff.fromSpec (h1.trans hgen.symm)
    rw [hU0_aff.fromSpec_primeIdealOf, hU0_aff.fromSpec_primeIdealOf] at hfrom
    exact hfrom
  obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal P.asIdeal
  have hp_eq : P.asIdeal = Ideal.span ({p} : Set P2) := hp
  have hp0 : p ≠ 0 := by
    intro h0
    apply hPne
    apply PrimeSpectrum.ext
    rw [hp_eq, h0, Set.singleton_zero, Ideal.span_zero]
    rfl
  have hp_prime : Prime p := (Ideal.span_singleton_prime hp0).mp (hp_eq ▸ P.isPrime)
  refine ⟨p, hp_prime.irreducible, hp_eq, fun f => ?_⟩
  rw [mem_stalkSubring_iff_of_isAffineOpen hU0_aff x hx0 f]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    refine ⟨secU0Equiv a, secU0Equiv b, ?_, ?_⟩
    · intro hdvd
      apply hb
      have hmem : secU0Equiv b ∈ P.asIdeal := hp_eq ▸ Ideal.mem_span_singleton.mpr hdvd
      simpa [P, PrimeSpectrum.comap] using hmem
    · rw [map_div₀, kEquiv_germ_U0, kEquiv_germ_U0]
  · rintro ⟨a, b, hpb, hf⟩
    refine ⟨secU0Equiv.symm a, secU0Equiv.symm b, ?_, ?_⟩
    · intro hmem
      apply hpb
      have : b ∈ P.asIdeal := by simpa [P, PrimeSpectrum.comap] using hmem
      exact Ideal.mem_span_singleton.mp (hp_eq ▸ this)
    · apply kEquiv.injective
      rw [hf, map_div₀, kEquiv_germ_U0, kEquiv_germ_U0, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply]

lemma mem_primeIdeal_U1_X_iff (x : X1) (hx1 : x ∈ U1) :
    secU1Equiv.symm Polynomial.X ∈ (hU1_aff.primeIdealOf ⟨x, hx1⟩).asIdeal ↔ x ∉ U0 := by
  have hiff_unit : secU1Equiv.symm Polynomial.X ∈ (hU1_aff.primeIdealOf ⟨x, hx1⟩).asIdeal ↔
      ¬ IsUnit (X1.presheaf.germ U1 x hx1 (secU1Equiv.symm Polynomial.X)) := by
    rw [hU1_aff.primeIdealOf_eq_map_closedPoint ⟨x, hx1⟩]
    change X1.presheaf.germ U1 x hx1 (secU1Equiv.symm Polynomial.X) ∈
      IsLocalRing.maximalIdeal (X1.presheaf.stalk x) ↔ _
    exact IsLocalRing.mem_maximalIdeal _
  rw [hiff_unit]
  constructor
  · intro hnu hx0
    apply hnu
    have h01 : x ∈ U01 := ⟨hx0, hx1⟩
    have hres_unit : IsUnit (X1.presheaf.map (homOfLE inf_le_right : U01 ⟶ U1).op
        (secU1Equiv.symm Polynomial.X)) := by
      have : secU01Equiv (X1.presheaf.map (homOfLE inf_le_right : U01 ⟶ U1).op
          (secU1Equiv.symm Polynomial.X)) = LaurentPolynomial.T (-1) := by
        rw [secU01Equiv_res_U1, RingEquiv.apply_symm_apply, toLaurentInv,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      have hu := LaurentPolynomial.isUnit_T (R := ZMod 2) (-1)
      rw [← this] at hu
      have h1 := hu.map secU01Equiv.symm.toRingHom
      change IsUnit (secU01Equiv.symm (secU01Equiv _)) at h1
      rwa [RingEquiv.symm_apply_apply] at h1
    have hres_germ := X1.presheaf.germ_res_apply (homOfLE inf_le_right : U01 ⟶ U1) x h01
      (secU1Equiv.symm Polynomial.X)
    rw [← hres_germ]
    exact hres_unit.map (X1.presheaf.germ U01 x h01).hom
  · intro hnot0 hu
    have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    rw [secU1Equiv_symm_X] at hu
    have hx1' : MvPolynomial.X (1 : Fin (1 + 1)) ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := hx1
    have hgerm := ProjectiveSpectrum.Proj.awayToSection_germ 𝒜1 (MvPolynomial.X 1) x hx1'
    have hgerm_a := ConcreteCategory.congr_hom hgerm x0OverX1
    have hst : (Proj.stalkIso' 𝒜1 x)
        (X1.presheaf.germ U1 x hx1
          ((Proj.basicOpenIsoAway 𝒜1 (MvPolynomial.X 1) hdegX1 zero_lt_one).hom x0OverX1)) =
        HomogeneousLocalization.mapId 𝒜1 (Submonoid.powers_le.mpr hx1') x0OverX1 := by
      rw [Proj.basicOpenIsoAway_hom]
      have h := congrArg (Proj.stalkIso' 𝒜1 x) hgerm_a
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom, RingEquiv.toCommRingCatIso_inv, RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply] at h
      exact h
    have hu_atp :
        IsUnit (HomogeneousLocalization.mapId 𝒜1 (Submonoid.powers_le.mpr hx1') x0OverX1) := by
      rw [← hst]
      exact hu.map (Proj.stalkIso' 𝒜1 x).toRingHom
    have hu_loc : IsUnit (HomogeneousLocalization.mapId 𝒜1
        (Submonoid.powers_le.mpr hx1') x0OverX1).val := by
      obtain ⟨v, hv⟩ := hu_atp
      refine ⟨⟨v.val.val, (v⁻¹).val.val, ?_, ?_⟩, ?_⟩
      · rw [← HomogeneousLocalization.val_mul, Units.mul_inv, HomogeneousLocalization.val_one]
      · rw [← HomogeneousLocalization.val_mul, Units.inv_mul, HomogeneousLocalization.val_one]
      · exact congrArg HomogeneousLocalization.val hv
    have hval : (HomogeneousLocalization.mapId 𝒜1 (Submonoid.powers_le.mpr hx1') x0OverX1).val =
        Localization.mk (MvPolynomial.X (0 : Fin (1 + 1))) ⟨MvPolynomial.X 1, hx1'⟩ := by
      let xp : ProjectiveSpectrum 𝒜1 := x
      have hx1p :
          MvPolynomial.X (1 : Fin (1 + 1)) ∈ xp.asHomogeneousIdeal.toIdeal.primeCompl := hx1'
      change (HomogeneousLocalization.map (GradedRingHom.id 𝒜1) (Submonoid.powers_le.mpr hx1p)
        (HomogeneousLocalization.mk _)).val = _
      rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
      rfl
    rw [hval] at hu_loc
    obtain ⟨w, hw⟩ := hu_loc
    have hmul1 : Localization.mk (MvPolynomial.X (0 : Fin (1 + 1))) ⟨MvPolynomial.X 1, hx1'⟩ *
        (w⁻¹).val = 1 := by
      rw [← hw]; exact Units.mul_inv w
    refine Localization.induction_on (w⁻¹).val (fun ⟨a, ⟨b, hb⟩⟩ => ?_) hmul1
    intro hmul
    rw [Localization.mk_mul,
      show (1 : Localization x.asHomogeneousIdeal.toIdeal.primeCompl) = Localization.mk 1 1 from
        ((Localization.mk_one_eq_algebraMap 1).trans (map_one _)).symm,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hmul
    obtain ⟨⟨c, hc⟩, heq⟩ := hmul
    have hX0 : MvPolynomial.X (0 : Fin (1 + 1)) ∈ x.asHomogeneousIdeal.toIdeal := by
      by_contra h
      exact hnot0 h
    have hmem : c * (MvPolynomial.X 1 * b * 1) ∈ x.asHomogeneousIdeal.toIdeal := by
      have : c * (MvPolynomial.X 1 * b * 1) = c * (1 * (MvPolynomial.X 0 * a)) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using heq.symm
      rw [this]
      exact x.asHomogeneousIdeal.toIdeal.mul_mem_left c
        (x.asHomogeneousIdeal.toIdeal.mul_mem_left 1
          (x.asHomogeneousIdeal.toIdeal.mul_mem_right a hX0))
    rw [mul_one] at hmem
    have hprime := x.isPrime
    rcases hprime.mem_or_mem hmem with hc' | hX1b
    · exact hc hc'
    · rcases hprime.mem_or_mem hX1b with hX1' | hb'
      · exact hx1' hX1'
      · exact hb hb'

lemma stalkSubring_not_mem_U0 (x : X1) (hx0 : x ∉ U0) :
    (∀ y : X1, y ∉ U0 → y = x) ∧
    (∀ f : X1.functionField, f ∈ stalkSubring x ↔ isRegularAtInf (kEquiv f)) := by
  have hx1 : x ∈ U1 := by
    have : x ∈ (U0 ⊔ U1 : X1.Opens) := by rw [U0_sup_U1]; trivial
    exact this.resolve_left hx0
  have hP_eq : ∀ (z : X1) (hz0 : z ∉ U0) (hz1 : z ∈ U1),
      (PrimeSpectrum.comap secU1Equiv.symm.toRingHom (hU1_aff.primeIdealOf ⟨z, hz1⟩)).asIdeal =
        Ideal.span {Polynomial.X} := fun z hz0 hz1 => by
    let P := PrimeSpectrum.comap secU1Equiv.symm.toRingHom (hU1_aff.primeIdealOf ⟨z, hz1⟩)
    have hXmem : Polynomial.X ∈ P.asIdeal := by
      have := (mem_primeIdeal_U1_X_iff z hz1).mpr hz0
      simpa [P, PrimeSpectrum.comap] using this
    have hmax : (Ideal.span ({Polynomial.X} : Set P2)).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    exact (hmax.eq_of_le P.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hXmem)).symm
  constructor
  · intro y hy0
    have hy1 : y ∈ U1 := by
      have : y ∈ (U0 ⊔ U1 : X1.Opens) := by rw [U0_sup_U1]; trivial
      exact this.resolve_left hy0
    have hEqP : hU1_aff.primeIdealOf ⟨y, hy1⟩ = hU1_aff.primeIdealOf ⟨x, hx1⟩ := by
      apply PrimeSpectrum.ext
      ext s
      have h1 := hP_eq y hy0 hy1
      have h2 := hP_eq x hx0 hx1
      have := congrArg (fun I : Ideal P2 => secU1Equiv s ∈ I) (h1.trans h2.symm)
      simpa [PrimeSpectrum.comap] using this
    have hfrom := congrArg hU1_aff.fromSpec hEqP
    rw [hU1_aff.fromSpec_primeIdealOf, hU1_aff.fromSpec_primeIdealOf] at hfrom
    exact hfrom
  · intro f
    rw [mem_stalkSubring_iff_of_isAffineOpen hU1_aff x hx1 f]
    have hPx := hP_eq x hx0 hx1
    constructor
    · rintro ⟨a, b, hb, rfl⟩
      refine ⟨secU1Equiv a, secU1Equiv b, ?_, ?_⟩
      · intro hc0
        apply hb
        have hdvd : Polynomial.X ∣ secU1Equiv b := Polynomial.X_dvd_iff.mpr hc0
        have hmem : secU1Equiv b ∈
            (PrimeSpectrum.comap secU1Equiv.symm.toRingHom
              (hU1_aff.primeIdealOf ⟨x, hx1⟩)).asIdeal :=
          hPx ▸ Ideal.mem_span_singleton.mpr hdvd
        simpa [PrimeSpectrum.comap] using hmem
      · rw [map_div₀, kEquiv_germ_U1, kEquiv_germ_U1]
    · rintro ⟨u, v, hv0, hf⟩
      refine ⟨secU1Equiv.symm u, secU1Equiv.symm v, ?_, ?_⟩
      · intro hmem
        apply hv0
        have : v ∈ Ideal.span ({Polynomial.X} : Set P2) := by
          rw [← hPx]; simpa [PrimeSpectrum.comap] using hmem
        exact Polynomial.X_dvd_iff.mp (Ideal.mem_span_singleton.mp this)
      · apply kEquiv.injective
        rw [hf, map_div₀, kEquiv_germ_U1, kEquiv_germ_U1, RingEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply]

lemma exists_point_not_mem_U0 : ∃ x : X1, x ∉ U0 := by
  let P0 : PrimeSpectrum P2 :=
    ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X)⟩
  let P1 : PrimeSpectrum (X1.presheaf.obj (op U1)) :=
    PrimeSpectrum.comap secU1Equiv.toRingHom P0
  let x : X1 := hU1_aff.fromSpec P1
  have hx1 : x ∈ U1 := by
    change x ∈ (U1 : Set X1)
    rw [← hU1_aff.range_fromSpec]
    exact ⟨P1, rfl⟩
  refine ⟨x, ?_⟩
  rw [← mem_primeIdeal_U1_X_iff x hx1]
  have hEq : hU1_aff.primeIdealOf ⟨x, hx1⟩ = P1 :=
    hU1_aff.fromSpec.isOpenEmbedding.injective (hU1_aff.fromSpec_primeIdealOf ⟨x, hx1⟩)
  rw [hEq]
  change secU1Equiv (secU1Equiv.symm Polynomial.X) ∈ Ideal.span {Polynomial.X}
  rw [RingEquiv.apply_symm_apply]
  exact Ideal.subset_span rfl

lemma exists_point_U0_of_irred (q : P2) (hq : Irreducible q) :
    ∃ x : X1, ∃ _ : x ∈ U0,
      ∀ f : X1.functionField, f ∈ stalkSubring x ↔ isRegularAtFinite q (kEquiv f) := by
  let P0 : PrimeSpectrum P2 :=
    ⟨Ideal.span {q},
      (Ideal.span_singleton_prime hq.ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq)⟩
  let P1 : PrimeSpectrum (X1.presheaf.obj (op U0)) :=
    PrimeSpectrum.comap secU0Equiv.toRingHom P0
  let x : X1 := hU0_aff.fromSpec P1
  have hx0 : x ∈ U0 := by
    change x ∈ (U0 : Set X1)
    rw [← hU0_aff.range_fromSpec]
    exact ⟨P1, rfl⟩
  have hEq : hU0_aff.primeIdealOf ⟨x, hx0⟩ = P1 :=
    hU0_aff.fromSpec.isOpenEmbedding.injective (hU0_aff.fromSpec_primeIdealOf ⟨x, hx0⟩)
  refine ⟨x, hx0, fun f => ?_⟩
  rw [mem_stalkSubring_iff_of_isAffineOpen hU0_aff x hx0 f, hEq]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    refine ⟨secU0Equiv a, secU0Equiv b, ?_, ?_⟩
    · intro hdvd; exact hb (Ideal.mem_span_singleton.mpr hdvd)
    · rw [map_div₀, kEquiv_germ_U0, kEquiv_germ_U0]
  · rintro ⟨a, b, hqb, hf⟩
    refine ⟨secU0Equiv.symm a, secU0Equiv.symm b, ?_, ?_⟩
    · intro hmem
      apply hqb
      have h1 : secU0Equiv (secU0Equiv.symm b) ∈ Ideal.span ({q} : Set P2) := hmem
      rw [RingEquiv.apply_symm_apply] at h1
      exact Ideal.mem_span_singleton.mp h1
    · apply kEquiv.injective
      rw [hf, map_div₀, kEquiv_germ_U0, kEquiv_germ_U0, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply]

lemma closed_of_ne_genericPoint (x : X1) (hx : x ≠ genericPoint X1) :
    IsClosed ({x} : Set X1) := by
  have hopen_chart : ∀ (U : X1.Opens) (hU : IsAffineOpen U)
      (eU : (X1.presheaf.obj (op U) : Type) ≃+* P2),
      IsOpen (({x} : Set X1)ᶜ ∩ (U : Set X1)) := fun U hU eU => by
    by_cases hxU : x ∈ U
    · have : Nonempty U := ⟨⟨x, hxU⟩⟩
      let P : PrimeSpectrum P2 :=
        PrimeSpectrum.comap eU.symm.toRingHom (hU.primeIdealOf ⟨x, hxU⟩)
      have hPne : P ≠ ⊥ := by
        intro hbot
        apply hx
        have h1 : hU.primeIdealOf ⟨x, hxU⟩ = ⊥ := by
          apply PrimeSpectrum.ext; ext s
          have := congrArg (fun Q : PrimeSpectrum P2 => eU s ∈ Q.asIdeal) hbot
          simpa [P, PrimeSpectrum.comap] using this
        have : IsDomain (X1.presheaf.obj (op U)) :=
          Function.Injective.isDomain eU.toRingHom eU.injective
        have hgen : hU.primeIdealOf
            ⟨genericPoint X1, ((genericPoint_spec X1).mem_open_set_iff U.isOpen).mpr
              (by simpa using ‹Nonempty U›)⟩ = ⊥ := by
          rw [hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
        have hfrom := congrArg hU.fromSpec (h1.trans hgen.symm)
        rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at hfrom
        exact hfrom
      obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal P.asIdeal
      have hp_eq : P.asIdeal = Ideal.span ({p} : Set P2) := hp
      have hp0 : p ≠ 0 := fun h0 => hPne (PrimeSpectrum.ext
        (by rw [hp_eq, h0, Set.singleton_zero, Ideal.span_zero]; rfl))
      have hp_irr : Irreducible p :=
        ((Ideal.span_singleton_prime hp0).mp (hp_eq ▸ P.isPrime)).irreducible
      have hPmax : P.asIdeal.IsMaximal :=
        hp_eq ▸ PrincipalIdealRing.isMaximal_of_irreducible hp_irr
      have hP_closed : IsClosed ({P} : Set (PrimeSpectrum P2)) :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal P).mpr hPmax
      let f : U.toScheme → PrimeSpectrum P2 :=
        fun y => PrimeSpectrum.comap eU.symm.toRingHom (hU.isoSpec.hom y)
      have hf_cont : Continuous f :=
        (PrimeSpectrum.continuous_comap _).comp hU.isoSpec.hom.continuous
      have hpre : f ⁻¹' {P} = ({⟨x, hxU⟩} : Set U.toScheme) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, f, P]
        constructor
        · intro hy
          let xU : U.toScheme := ⟨x, hxU⟩
          have hEq : hU.isoSpec.hom y = hU.isoSpec.hom xU := by
            apply PrimeSpectrum.ext; ext s
            have := congrArg (fun Q : PrimeSpectrum P2 => eU s ∈ Q.asIdeal) hy
            simpa [PrimeSpectrum.comap, IsAffineOpen.primeIdealOf, xU] using this
          have hinv := congrArg hU.isoSpec.inv hEq
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Iso.hom_inv_id] at hinv
          exact hinv
        · intro hy; rw [hy]; rfl
      have hcl_U : IsClosed ({⟨x, hxU⟩} : Set U.toScheme) := by
        rw [← hpre]; exact hP_closed.preimage hf_cont
      have hopen_U : IsOpen (({⟨x, hxU⟩} : Set U.toScheme)ᶜ) := hcl_U.isOpen_compl
      have himg := U.isOpenEmbedding'.isOpenMap _ hopen_U
      have himg_eq : U.ι '' (({⟨x, hxU⟩} : Set U.toScheme)ᶜ) =
          ({x} : Set X1)ᶜ ∩ (U : Set X1) := by
        ext z
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_inter_iff]
        constructor
        · rintro ⟨⟨z, hz⟩, hne, rfl⟩
          exact ⟨fun h => hne (Subtype.ext h), hz⟩
        · rintro ⟨hne, hz⟩
          exact ⟨⟨z, hz⟩, fun h => hne (congrArg Subtype.val h), rfl⟩
      change IsOpen (U.ι '' (({⟨x, hxU⟩} : Set U.toScheme)ᶜ)) at himg
      rwa [himg_eq] at himg
    · have heq : ({x} : Set X1)ᶜ ∩ (U : Set X1) = (U : Set X1) :=
        Set.inter_eq_right.mpr fun z hz hzx => hxU (hzx ▸ hz)
      rw [heq]
      exact U.isOpen
  rw [← isOpen_compl_iff]
  have hunion : ({x} : Set X1)ᶜ =
      (({x} : Set X1)ᶜ ∩ (U0 : Set X1)) ∪ (({x} : Set X1)ᶜ ∩ (U1 : Set X1)) := by
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro hz
      have hz01 : z ∈ (U0 : Set X1) ∨ z ∈ (U1 : Set X1) := by
        have : z ∈ (U0 ⊔ U1 : X1.Opens) := by rw [U0_sup_U1]; trivial
        exact this
      rcases hz01 with h0 | h1
      · exact Or.inl ⟨hz, h0⟩
      · exact Or.inr ⟨hz, h1⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  rw [hunion]
  exact (hopen_chart U0 hU0_aff secU0Equiv).union (hopen_chart U1 hU1_aff secU1Equiv)

lemma compl_finite_of_nonempty_open (U : X1.Opens) (hU : (U : Set X1).Nonempty) :
    ((U : Set X1)ᶜ).Finite := by
  have hU0_ne : (U0 : Set X1).Nonempty := ⟨U0_nonempty.some.1, U0_nonempty.some.2⟩
  obtain ⟨z, hzU, hz0⟩ := nonempty_preirreducible_inter U.isOpen U0.isOpen hU hU0_ne
  let φ : PrimeSpectrum P2 → U0.toScheme :=
    fun P => hU0_aff.isoSpec.inv (PrimeSpectrum.comap secU0Equiv.toRingHom P)
  let ψ : U0.toScheme → PrimeSpectrum P2 :=
    fun y => PrimeSpectrum.comap secU0Equiv.symm.toRingHom (hU0_aff.isoSpec.hom y)
  have hφ_cont : Continuous φ :=
    hU0_aff.isoSpec.inv.continuous.comp (PrimeSpectrum.continuous_comap _)
  have hφψ : ∀ y, φ (ψ y) = y := fun y => by
    have hc : PrimeSpectrum.comap secU0Equiv.toRingHom (ψ y) = hU0_aff.isoSpec.hom y := by
      apply PrimeSpectrum.ext; ext s
      change secU0Equiv.symm (secU0Equiv s) ∈ (hU0_aff.isoSpec.hom y).asIdeal ↔ _
      rw [RingEquiv.symm_apply_apply]
    change hU0_aff.isoSpec.inv (PrimeSpectrum.comap secU0Equiv.toRingHom (ψ y)) = y
    rw [hc, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  let W : Set (PrimeSpectrum P2) := (fun P => (φ P).1) ⁻¹' (U : Set X1)
  have hW_open : IsOpen W := U.isOpen.preimage (U0.isOpenEmbedding'.continuous.comp hφ_cont)
  let z0 : U0.toScheme := ⟨z, hz0⟩
  have hW_mem : ψ z0 ∈ W := by
    change (φ (ψ z0)).1 ∈ (U : Set X1)
    rw [hφψ]; exact hzU
  obtain ⟨_, ⟨f, rfl⟩, hf_mem, hf_sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hW_mem hW_open
  have hf_ne : f ≠ 0 := by
    intro h0
    subst h0
    simp [PrimeSpectrum.basicOpen_zero] at hf_mem
  have hfin_spec : ((PrimeSpectrum.basicOpen f : Set (PrimeSpectrum P2))ᶜ).Finite := by
    have heq : ((PrimeSpectrum.basicOpen f : Set (PrimeSpectrum P2))ᶜ) =
        {P : PrimeSpectrum P2 | f ∈ P.asIdeal} := by
      ext P
      simp
    rw [heq]
    exact primeSpectrum_poly_compl_basicOpen_finite f hf_ne
  have hfin_U0 : ((U : Set X1)ᶜ ∩ (U0 : Set X1)).Finite := by
    have hsub : ((U : Set X1)ᶜ ∩ (U0 : Set X1)) ⊆
        (fun P => (φ P).1) '' ((PrimeSpectrum.basicOpen f : Set (PrimeSpectrum P2))ᶜ) := by
      rintro y ⟨hyU, hy0⟩
      let y0 : U0.toScheme := ⟨y, hy0⟩
      refine ⟨ψ y0, ?_, by dsimp; rw [hφψ]⟩
      intro hmem
      exact hyU (by
        have := hf_sub hmem
        change (φ (ψ y0)).1 ∈ (U : Set X1) at this
        rwa [hφψ] at this)
    exact (hfin_spec.image _).subset hsub
  obtain ⟨xInf, hxInf0⟩ := exists_point_not_mem_U0
  have huniq := (stalkSubring_not_mem_U0 xInf hxInf0).1
  have hsub_all : (U : Set X1)ᶜ ⊆ ((U : Set X1)ᶜ ∩ (U0 : Set X1)) ∪ {xInf} := by
    intro y hy
    by_cases hy0 : y ∈ U0
    · exact Or.inl ⟨hy, hy0⟩
    · exact Or.inr (huniq y hy0)
  exact (hfin_U0.union (Set.finite_singleton xInf)).subset hsub_all

-- The two flasque sheaves `constK` and `principalParts`
noncomputable def constKSubgroup (U : Opens X1.carrier) :
    AddSubgroup (U → X1.functionField) where
  carrier := { f | ∀ a b : U, f a = f b }
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg a b := by change f a + g a = f b + g b; rw [hf a b, hg a b]
  neg_mem' {f} hf a b := by change -f a = -f b; rw [hf a b]

noncomputable def constKPresheaf : TopCat.Presheaf AddCommGrpCat.{0} X1.carrier where
  obj U := AddCommGrpCat.of (constKSubgroup U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f => ⟨fun x => f.1 ⟨x.1, leOfHom i.unop x.2⟩, fun _ _ => f.2 _ _⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma isSheaf_constK : TopCat.Presheaf.IsSheaf constKPresheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  let sf' (i : ι) : constKSubgroup (U i) := sf i
  have hval : ∀ (i j : ι) (x : U i) (y : U j), (sf' i).1 x = (sf' j).1 y := fun i j x y => by
    obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (U i).isOpen (U j).isOpen
      ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
    have hc := congrArg (fun f : constKSubgroup (U i ⊓ U j) => f.1 ⟨z, hz⟩) (hcompat i j)
    calc (sf' i).1 x = (sf' i).1 ⟨z, hz.1⟩ := (sf' i).2 x ⟨z, hz.1⟩
      _ = (sf' j).1 ⟨z, hz.2⟩ := hc
      _ = (sf' j).1 y := (sf' j).2 ⟨z, hz.2⟩ y
  have hglue : ∀ x : (⨆ i, U i : X1.Opens), ∃ i : ι, x.1 ∈ U i := fun x =>
    Opens.mem_iSup.mp x.2
  let s : constKSubgroup (⨆ i, U i) :=
    ⟨fun x => (sf' (hglue x).choose).1 ⟨x.1, (hglue x).choose_spec⟩,
      fun a b => hval _ _ _ _⟩
  refine ⟨s, fun i => ?_, fun s' hs' => ?_⟩
  · change (⟨fun x => s.1 ⟨x.1, _⟩, _⟩ : constKSubgroup (U i)) = sf' i
    apply Subtype.ext; ext x
    exact hval _ i _ x
  · let s'' : constKSubgroup (⨆ i, U i) := s'
    change s'' = s
    apply Subtype.ext; ext x
    have hi := hglue x
    exact congrArg (fun f : constKSubgroup (U hi.choose) => f.1 ⟨x.1, hi.choose_spec⟩)
      (hs' hi.choose)

noncomputable def constKSheaf :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X1.carrier) AddCommGrpCat.{0} :=
  ⟨constKPresheaf, isSheaf_constK⟩

lemma isFlasque_constK : TopCat.Sheaf.IsFlasque (X := X1.carrier) constKSheaf where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    let s' : constKSubgroup V.unop := s
    by_cases hne : Nonempty V.unop
    · refine ⟨(⟨fun _ => s'.1 hne.some, fun _ _ => rfl⟩ : constKSubgroup U.unop), ?_⟩
      change (⟨fun _ => s'.1 hne.some, _⟩ : constKSubgroup V.unop) = s'
      apply Subtype.ext; ext x
      exact s'.2 hne.some x
    · refine ⟨(0 : constKSubgroup U.unop), ?_⟩
      change (0 : constKSubgroup V.unop) = s'
      apply Subtype.ext; ext x
      exact (hne ⟨x⟩).elim

noncomputable abbrev PP (x : X1) : Type :=
  X1.functionField ⧸ (stalkSubring x).toAddSubgroup

noncomputable def ppSubgroup (U : Opens X1.carrier) :
    AddSubgroup (∀ x : U, PP x.1) where
  carrier := { s | {x : U | s x ≠ 0}.Finite }
  zero_mem' := by simp
  add_mem' {s t} hs ht := by
    show {x : U | (s + t) x ≠ 0}.Finite
    refine (hs.union ht).subset fun x hx => ?_
    by_cases h1 : s x = 0
    · right
      intro h2
      exact hx (by change s x + t x = 0; rw [h1, h2, add_zero])
    · exact Or.inl h1
  neg_mem' {s} hs := by
    show {x : U | (-s) x ≠ 0}.Finite
    have : {x : U | (-s) x ≠ 0} = {x : U | s x ≠ 0} := by ext x; simp
    rw [this]; exact hs

noncomputable def ppPresheaf : TopCat.Presheaf AddCommGrpCat.{0} X1.carrier where
  obj U := AddCommGrpCat.of (ppSubgroup U.unop)
  map {U V} i := AddCommGrpCat.ofHom
    { toFun := fun s =>
        ⟨fun x => s.1 ⟨x.1, leOfHom i.unop x.2⟩,
          s.2.preimage (f := fun x : V.unop => (⟨x.1, leOfHom i.unop x.2⟩ : U.unop))
            (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : U.unop => z.1) h))⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma isSheaf_pp : TopCat.Presheaf.IsSheaf ppPresheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  let sf' (i : ι) : ppSubgroup (U i) := sf i
  by_cases hne : ((⨆ i, U i : X1.Opens) : Set X1).Nonempty
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, hne.choose ∈ U i₀ := Opens.mem_iSup.mp hne.choose_spec
    have hglue : ∀ x : (⨆ i, U i : X1.Opens), ∃ i : ι, x.1 ∈ U i := fun x =>
      Opens.mem_iSup.mp x.2
    have hagree : ∀ (i j : ι) (x : X1) (hi : x ∈ U i) (hj : x ∈ U j),
        (sf' i).1 ⟨x, hi⟩ = (sf' j).1 ⟨x, hj⟩ := fun i j x hi hj =>
      congrArg (fun f : ppSubgroup (U i ⊓ U j) => f.1 ⟨x, hi, hj⟩) (hcompat i j)
    let raw : ∀ x : (⨆ i, U i : X1.Opens), PP x.1 :=
      fun x => (sf' (hglue x).choose).1 ⟨x.1, (hglue x).choose_spec⟩
    have hfin : {x : (⨆ i, U i : X1.Opens) | raw x ≠ 0}.Finite := by
      have hcompl_fin : ((U i₀ : Set X1)ᶜ).Finite :=
        compl_finite_of_nonempty_open (U i₀) ⟨hne.choose, hi₀⟩
      have hfin_out : {x : (⨆ i, U i : X1.Opens) | x.1 ∉ U i₀}.Finite :=
        hcompl_fin.preimage (Subtype.val_injective.injOn)
      have hfin_in :
          {x : (⨆ i, U i : X1.Opens) | ∃ h : x.1 ∈ U i₀, (sf' i₀).1 ⟨x.1, h⟩ ≠ 0}.Finite := by
        let incl : U i₀ → (⨆ i, U i : X1.Opens) := fun y => ⟨y.1, le_iSup U i₀ y.2⟩
        refine ((sf' i₀).2.image incl).subset ?_
        rintro x ⟨hx0, hne0⟩
        exact ⟨⟨x.1, hx0⟩, hne0, rfl⟩
      refine (hfin_in.union hfin_out).subset fun x hx => ?_
      by_cases hx0 : x.1 ∈ U i₀
      · left
        refine ⟨hx0, ?_⟩
        rwa [← hagree (hglue x).choose i₀ x.1 (hglue x).choose_spec hx0]
      · exact Or.inr hx0
    let s : ppSubgroup (⨆ i, U i) := ⟨raw, hfin⟩
    refine ⟨s, fun i => ?_, fun s' hs' => ?_⟩
    · change (⟨fun x => s.1 ⟨x.1, _⟩, _⟩ : ppSubgroup (U i)) = sf' i
      apply Subtype.ext; ext x
      exact hagree _ i x.1 _ x.2
    · let s'' : ppSubgroup (⨆ i, U i) := s'
      change s'' = s
      apply Subtype.ext; ext x
      have hi := hglue x
      exact congrArg (fun f : ppSubgroup (U hi.choose) => f.1 ⟨x.1, hi.choose_spec⟩) (hs' hi.choose)
  · refine ⟨(0 : ppSubgroup (⨆ i, U i)), fun i => ?_, fun s' _ => ?_⟩
    · change (0 : ppSubgroup (U i)) = sf' i
      apply Subtype.ext; ext x; exact (hne ⟨x.1, le_iSup U i x.2⟩).elim
    · let s'' : ppSubgroup (⨆ i, U i) := s'
      change s'' = 0
      apply Subtype.ext; ext x; exact (hne ⟨x.1, x.2⟩).elim

noncomputable def ppSheaf :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X1.carrier) AddCommGrpCat.{0} :=
  ⟨ppPresheaf, isSheaf_pp⟩

lemma isFlasque_pp : TopCat.Sheaf.IsFlasque (X := X1.carrier) ppSheaf where
  epi {U V} i := by
    classical
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    let s' : ppSubgroup V.unop := s
    let raw : ∀ x : U.unop, PP x.1 := fun x =>
      if hx : x.1 ∈ V.unop then s'.1 ⟨x.1, hx⟩ else 0
    have hfin : {x : U.unop | raw x ≠ 0}.Finite := by
      let incl : V.unop → U.unop := fun y => ⟨y.1, leOfHom i.unop y.2⟩
      refine (s'.2.image incl).subset fun x hx => ?_
      dsimp only [raw] at hx
      rw [Set.mem_ofPred_eq] at hx
      split_ifs at hx with hxV
      · exact ⟨⟨x.1, hxV⟩, hx, rfl⟩
      · exact (hx rfl).elim
    refine ⟨(⟨raw, hfin⟩ : ppSubgroup U.unop), ?_⟩
    change (⟨fun x => raw ⟨x.1, _⟩, _⟩ : ppSubgroup V.unop) = s'
    apply Subtype.ext; ext x
    simp [raw, x.2]

noncomputable abbrev gaSheafX1 :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X1.carrier) AddCommGrpCat.{0} :=
  gaSheaf X1

noncomputable def cousinIota : gaSheafX1 ⟶ constKSheaf :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom
       { toFun := fun s =>
           show constKSubgroup U.unop from
             ⟨fun x => have : Nonempty U.unop := ⟨x⟩; X1.germToFunctionField U.unop s,
               fun _ _ => rfl⟩
         map_zero' := by
           change (⟨fun x => have : Nonempty U.unop := ⟨x⟩; X1.germToFunctionField U.unop 0, _⟩ :
             constKSubgroup U.unop) = 0
           apply Subtype.ext; ext x; exact map_zero _
         map_add' := fun a b => by
           change (⟨fun x => have : Nonempty U.unop := ⟨x⟩;
             X1.germToFunctionField U.unop (a + b), _⟩ :
             constKSubgroup U.unop) =
             (⟨fun x => have : Nonempty U.unop := ⟨x⟩; X1.germToFunctionField U.unop a, _⟩ :
               constKSubgroup U.unop) +
             (⟨fun x => have : Nonempty U.unop := ⟨x⟩; X1.germToFunctionField U.unop b, _⟩ :
               constKSubgroup U.unop)
           apply Subtype.ext; ext x; exact map_add _ a b }
     naturality := fun U V i => by
       apply AddCommGrpCat.hom_ext
       ext s
       change (⟨fun x => _, _⟩ : constKSubgroup V.unop) = (⟨fun x => _, _⟩ : constKSubgroup V.unop)
       apply Subtype.ext; ext x
       have : Nonempty V.unop := ⟨x⟩
       dsimp [Scheme.germToFunctionField]
       exact X1.presheaf.germ_res_apply i.unop (genericPoint X1) _ s }⟩

noncomputable def cousinPi : constKSheaf ⟶ ppSheaf :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom
       { toFun := fun f =>
           let f' : constKSubgroup U.unop := f
           show ppSubgroup U.unop from
             ⟨fun x => QuotientAddGroup.mk (f'.1 x), by
               by_cases hne : Nonempty U.unop
               · let c : X1.functionField := f'.1 hne.some
                 by_cases hc : c = 0
                 · have h0 : {x : U.unop | (QuotientAddGroup.mk (f'.1 x) : PP x.1) ≠ 0} = ∅ := by
                     ext x
                     simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
                     rw [f'.2 x hne.some, show f'.1 hne.some = 0 from hc, QuotientAddGroup.mk_zero]
                   show {x : U.unop | (QuotientAddGroup.mk (f'.1 x) : PP x.1) ≠ 0}.Finite
                   rw [h0]
                   exact Set.finite_empty
                 · obtain ⟨V, _, s, hVne, hs, _⟩ := exists_isUnit_germ_eq X1 c hc
                   have hV_compl : ((V : Set X1)ᶜ).Finite :=
                     compl_finite_of_nonempty_open V ⟨hVne.some.1, hVne.some.2⟩
                   refine (hV_compl.preimage (Subtype.val_injective.injOn)).subset fun x hx => ?_
                   intro hxV
                   apply hx
                   dsimp only
                   rw [f'.2 x hne.some]
                   change (QuotientAddGroup.mk c : PP x.1) = 0
                   rw [← hs, QuotientAddGroup.eq_zero_iff]
                   exact ⟨X1.presheaf.germ V x.1 hxV s,
                     X1.algebraMap_germ_eq_germToFunctionField hxV s⟩
               · exact Set.finite_empty.subset fun x _ => (hne ⟨x⟩).elim⟩
         map_zero' := rfl
         map_add' := fun _ _ => rfl }
     naturality := fun _ _ _ => rfl }⟩

noncomputable def mkConstK (U : X1.Opens) (c : X1.functionField) :
    constKSheaf.obj.obj (op U) :=
  (⟨fun _ => c, fun _ _ => rfl⟩ : constKSubgroup U)

lemma cousin_comp_zero : cousinIota ≫ cousinPi = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  ext U : 2
  apply AddCommGrpCat.hom_ext
  ext s
  change (⟨fun x => _, _⟩ : ppSubgroup U.unop) = 0
  apply Subtype.ext; ext x
  have : Nonempty U.unop := ⟨x⟩
  change (QuotientAddGroup.mk (X1.germToFunctionField U.unop s) : PP x.1) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨X1.presheaf.germ U.unop x.1 x.2 s, X1.algebraMap_germ_eq_germToFunctionField x.2 s⟩

-- Stalk equivalences for `constKSheaf` and `ppSheaf`
noncomputable def constKStalkCocone (x : X1) :
    Cocone ((OpenNhds.inclusion x).op ⋙ constKPresheaf) where
  pt := AddCommGrpCat.of X1.functionField
  ι :=
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun f => (f : constKSubgroup U.unop.1).1 ⟨x, U.unop.2⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }

noncomputable def constKStalkEquiv (x : X1) :
    (constKPresheaf.stalk x : Type) ≃+ X1.functionField :=
  let toF : constKPresheaf.stalk x ⟶ AddCommGrpCat.of X1.functionField :=
    Limits.colimit.desc _ (constKStalkCocone x)
  let invF : X1.functionField → constKPresheaf.stalk x :=
    fun c => constKPresheaf.germ ⊤ x trivial (mkConstK ⊤ c)
  { toFun := toF
    invFun := invF
    map_add' := toF.hom.map_add
    left_inv := fun t => by
      obtain ⟨U, hxU, s, rfl⟩ := constKPresheaf.exists_germ_eq t
      let s' : constKSubgroup U := s
      have hto : toF (constKPresheaf.germ U x hxU s) = s'.1 ⟨x, hxU⟩ :=
        Limits.colimit.ι_desc_apply (constKStalkCocone x) (op (⟨U, hxU⟩ : OpenNhds x)) s
      rw [hto]
      let sTop : constKPresheaf.obj (op ⊤) := mkConstK ⊤ (s'.1 ⟨x, hxU⟩)
      have hres := constKPresheaf.germ_res_apply (homOfLE le_top : U ⟶ ⊤) x hxU sTop
      change constKPresheaf.germ ⊤ x trivial sTop = constKPresheaf.germ U x hxU s
      rw [← hres]
      congr 1
      change (⟨fun _ => s'.1 ⟨x, hxU⟩, _⟩ : constKSubgroup U) = s'
      apply Subtype.ext; ext y
      exact s'.2 ⟨x, hxU⟩ y
    right_inv := fun c =>
      Limits.colimit.ι_desc_apply (constKStalkCocone x)
        (op (⟨⊤, trivial⟩ : OpenNhds x)) (mkConstK ⊤ c) }

lemma constKStalkEquiv_germ (x : X1) (U : X1.Opens) (hxU : x ∈ U)
    (s : constKPresheaf.obj (op U)) :
    constKStalkEquiv x (constKPresheaf.germ U x hxU s) = (s : constKSubgroup U).1 ⟨x, hxU⟩ :=
  Limits.colimit.ι_desc_apply (constKStalkCocone x) (op (⟨U, hxU⟩ : OpenNhds x)) s

noncomputable def ppStalkCocone (x : X1) :
    Cocone ((OpenNhds.inclusion x).op ⋙ ppPresheaf) where
  pt := AddCommGrpCat.of (PP x)
  ι :=
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun s => (s : ppSubgroup U.unop.1).1 ⟨x, U.unop.2⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }

noncomputable def ppStalkEquiv (x : X1) :
    (ppPresheaf.stalk x : Type) ≃+ PP x :=
  let toF : ppPresheaf.stalk x ⟶ AddCommGrpCat.of (PP x) :=
    Limits.colimit.desc _ (ppStalkCocone x)
  let mkTop (q : PP x) : ppPresheaf.obj (op ⊤) := by
    classical
    exact (⟨fun y => if h : y.1 = x then h ▸ q else 0,
        (Set.finite_singleton (⟨x, trivial⟩ : (⊤ : X1.Opens))).subset fun y hy => by
          change (if h : y.1 = x then h ▸ q else 0) ≠ 0 at hy
          split_ifs at hy with h
          · exact Subtype.ext h
          · exact (hy rfl).elim⟩ : ppSubgroup ⊤)
  let invF : PP x → ppPresheaf.stalk x := fun q => ppPresheaf.germ ⊤ x trivial (mkTop q)
  { toFun := toF
    invFun := invF
    map_add' := toF.hom.map_add
    left_inv := fun t => by
      classical
      obtain ⟨U, hxU, s, rfl⟩ := ppPresheaf.exists_germ_eq t
      let s' : ppSubgroup U := s
      have hto : toF (ppPresheaf.germ U x hxU s) = s'.1 ⟨x, hxU⟩ :=
        Limits.colimit.ι_desc_apply (ppStalkCocone x) (op (⟨U, hxU⟩ : OpenNhds x)) s
      rw [hto]
      let C : Set X1 := Subtype.val '' ({y : U | s'.1 y ≠ 0} \ {⟨x, hxU⟩})
      have hC_fin : C.Finite := (s'.2.subset Set.sdiff_subset).image Subtype.val
      have hC_closed : IsClosed C := by
        have hsing : ∀ z ∈ C, IsClosed ({z} : Set X1) := by
          rintro z ⟨⟨z, hzU⟩, ⟨hz_ne0, _⟩, rfl⟩
          refine closed_of_ne_genericPoint z ?_
          intro hgen
          apply hz_ne0
          subst hgen
          obtain ⟨f, hf⟩ := QuotientAddGroup.mk_surjective (s'.1 ⟨genericPoint X1, hzU⟩)
          rw [← hf, QuotientAddGroup.eq_zero_iff]
          change f ∈ stalkSubring (genericPoint X1)
          rw [stalkSubring_genericPoint]; trivial
        have hbi : C = ⋃ z ∈ C, ({z} : Set X1) := by ext z; simp
        rw [hbi]
        exact hC_fin.isClosed_biUnion hsing
      have hxC : x ∉ C := by
        rintro ⟨y, ⟨_, hne⟩, hyx⟩
        exact hne (Subtype.ext hyx)
      let V : X1.Opens := U ⊓ ⟨Cᶜ, hC_closed.isOpen_compl⟩
      have hxV : x ∈ V := ⟨hxU, hxC⟩
      have hres1 := ppPresheaf.germ_res_apply (homOfLE inf_le_left : V ⟶ U) x hxV s
      let sTop := mkTop (s'.1 ⟨x, hxU⟩)
      have hres2 := ppPresheaf.germ_res_apply (homOfLE le_top : V ⟶ ⊤) x hxV sTop
      change ppPresheaf.germ ⊤ x trivial sTop = ppPresheaf.germ U x hxU s
      rw [← hres2, ← hres1]
      congr 1
      change (⟨fun y => (sTop : ppSubgroup ⊤).1 ⟨y.1, _⟩, _⟩ : ppSubgroup V) =
        (⟨fun y => s'.1 ⟨y.1, _⟩, _⟩ : ppSubgroup V)
      apply Subtype.ext; ext y
      rcases y with ⟨y, hy⟩
      dsimp only [sTop, mkTop]
      by_cases hyx : y = x
      · subst hyx; rw [dif_pos rfl]
      · rw [dif_neg hyx]
        symm
        by_contra hne0
        exact hy.2 ⟨⟨y, hy.1⟩, ⟨hne0, fun h => hyx (congrArg Subtype.val h)⟩, rfl⟩
    right_inv := fun q => by
      classical
      have h := Limits.colimit.ι_desc_apply (ppStalkCocone x)
        (op (⟨⊤, trivial⟩ : OpenNhds x)) (mkTop q)
      exact h.trans (dif_pos rfl) }

lemma ppStalkEquiv_germ (x : X1) (U : X1.Opens) (hxU : x ∈ U)
    (s : ppPresheaf.obj (op U)) :
    ppStalkEquiv x (ppPresheaf.germ U x hxU s) = (s : ppSubgroup U).1 ⟨x, hxU⟩ :=
  Limits.colimit.ι_desc_apply (ppStalkCocone x) (op (⟨U, hxU⟩ : OpenNhds x)) s

noncomputable def topToCatSheaf :
    TopCat.Sheaf AddCommGrpCat.{0} X1.carrier ⥤
      CategoryTheory.Sheaf (Opens.grothendieckTopology X1.carrier) AddCommGrpCat.{0} where
  obj F := F
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def catToTopSheaf :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X1.carrier) AddCommGrpCat.{0} ⥤
      TopCat.Sheaf AddCommGrpCat.{0} X1.carrier where
  obj F := F
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def topSheafEquiv :
    TopCat.Sheaf AddCommGrpCat.{0} X1.carrier ≌
      CategoryTheory.Sheaf (Opens.grothendieckTopology X1.carrier) AddCommGrpCat.{0} where
  functor := topToCatSheaf
  inverse := catToTopSheaf
  unitIso := Iso.refl _
  counitIso := Iso.refl _

lemma cousin_shortExact :
    (ShortComplex.mk cousinIota cousinPi cousin_comp_zero).ShortExact := by
  have : topToCatSheaf.IsEquivalence := topSheafEquiv.isEquivalence_functor
  have : topToCatSheaf.PreservesZeroMorphisms := ⟨fun _ _ => CategoryTheory.Sheaf.hom_ext rfl⟩
  let S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X1.carrier)
      AddCommGrpCat.{0}) :=
    ShortComplex.mk cousinIota cousinPi cousin_comp_zero
  have hMono : Mono S.f := by
    refine ⟨fun {G} a b hab => ?_⟩
    apply CategoryTheory.Sheaf.hom_ext
    ext U : 2
    apply AddCommGrpCat.hom_ext
    ext t
    have ht := ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app U) hab) t
    by_cases hne : Nonempty U.unop
    · apply X1.germToFunctionField_injective U.unop
      exact congrArg (fun f : constKSubgroup U.unop => f.1 hne.some) ht
    · have hbot : U.unop = ⊥ := by
        ext x; change x ∈ (U.unop : Set X1) ↔ False
        simp only [iff_false]; intro hx; exact hne ⟨⟨x, hx⟩⟩
      have hUeq : U = op (⊥ : X1.Opens) := Opposite.unop_injective hbot
      have hsub : Subsingleton (X1.presheaf.obj U) := by
        rw [hUeq]
        have hsup : (⨆ i : PEmpty.{1}, PEmpty.elim i : X1.Opens) = ⊥ := iSup_of_empty _
        have hsh : TopCat.Presheaf.IsSheaf X1.presheaf := X1.sheaf.property
        obtain ⟨_, _, huniq⟩ := hsh.isSheafUniqueGluing (ι := PEmpty.{1})
          (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
        refine ⟨fun u v => ?_⟩
        let e : X1.presheaf.obj (op ⊥) ≃ X1.presheaf.obj (op (⨆ i : PEmpty.{1}, PEmpty.elim i)) :=
          (X1.presheaf.mapIso (eqToIso hsup).op).commRingCatIsoToRingEquiv.toEquiv
        apply e.injective
        exact (huniq (e u) (fun i => i.elim)).trans (huniq (e v) (fun i => i.elim)).symm
      exact hsub.elim _ _
  have hExact : S.Exact := by
    let S_top : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X1.carrier) :=
      ShortComplex.mk
        (cousinIota : (gaSheaf X1 : TopCat.Sheaf _ _) ⟶ (constKSheaf : TopCat.Sheaf _ _))
        (cousinPi : (constKSheaf : TopCat.Sheaf _ _) ⟶ (ppSheaf : TopCat.Sheaf _ _))
        (CategoryTheory.Sheaf.hom_ext (congrArg (fun φ => φ.hom) cousin_comp_zero))
    have hEx_top : S_top.Exact := by
      rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
      intro x
      rw [ShortComplex.ab_exact_iff]
      intro y hy
      let c : X1.functionField := constKStalkEquiv x y
      let cTop : constKPresheaf.obj (op ⊤) := mkConstK ⊤ c
      have hy_eq : y = constKPresheaf.germ ⊤ x trivial cTop :=
        ((constKStalkEquiv x).left_inv y).symm
      let F_st := TopCat.Sheaf.forget AddCommGrpCat.{0} X1.carrier ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x
      have hpi_c : (QuotientAddGroup.mk c : PP x) = 0 := by
        have h1 : ppStalkEquiv x ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
            cousinPi.hom (constKPresheaf.germ ⊤ x trivial cTop)) = 0 := by
          rw [← hy_eq]
          change ppStalkEquiv x ((S_top.map F_st).g y) = 0
          rw [hy]
          exact map_zero (ppStalkEquiv x)
        have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{0})
          (⊤ : X1.Opens) x trivial cousinPi.hom cTop
        exact (ppStalkEquiv_germ x ⊤ trivial (cousinPi.hom.app (op ⊤) cTop)).symm.trans
          ((congrArg (ppStalkEquiv x) hg).symm.trans h1)
      rw [QuotientAddGroup.eq_zero_iff] at hpi_c
      obtain ⟨g, hg⟩ := hpi_c
      obtain ⟨U, hxU, s, rfl⟩ := X1.presheaf.exists_germ_eq g
      have : Nonempty U := ⟨⟨x, hxU⟩⟩
      let gaP : TopCat.Presheaf AddCommGrpCat.{0} X1.carrier := (gaSheaf X1).obj
      let s' : gaP.obj (op U) := s
      refine ⟨gaP.germ U x hxU s', ?_⟩
      have hf_germ := TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{0})
        U x hxU cousinIota.hom s'
      apply (constKStalkEquiv x).injective
      change constKStalkEquiv x ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
        cousinIota.hom (gaP.germ U x hxU s')) = constKStalkEquiv x y
      refine ((congrArg (constKStalkEquiv x) hf_germ).trans
        (constKStalkEquiv_germ x U hxU (cousinIota.hom.app (op U) s'))).trans ?_
      change X1.germToFunctionField U s = c
      rw [← X1.algebraMap_germ_eq_germToFunctionField hxU s]
      exact hg
    exact hEx_top.map topToCatSheaf
  have hEpi : Epi S.g := by
    let S2_top : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X1.carrier) :=
      ShortComplex.mk (cousinPi : (constKSheaf : TopCat.Sheaf _ _) ⟶ (ppSheaf : TopCat.Sheaf _ _))
        (0 : (ppSheaf : TopCat.Sheaf _ _) ⟶ 0) Limits.comp_zero
    have hEx2_top : S2_top.Exact := by
      rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
      intro x
      rw [ShortComplex.ab_exact_iff]
      intro z _
      obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (ppStalkEquiv x z)
      let cTop : constKPresheaf.obj (op ⊤) := mkConstK ⊤ c
      refine ⟨constKPresheaf.germ ⊤ x (trivial : x ∈ (⊤ : X1.Opens)) cTop, ?_⟩
      apply (ppStalkEquiv x).injective
      have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{0})
        (⊤ : X1.Opens) x trivial cousinPi.hom cTop
      change ppStalkEquiv x ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map cousinPi.hom
        (constKPresheaf.germ ⊤ x (trivial : x ∈ (⊤ : X1.Opens)) cTop)) = ppStalkEquiv x z
      exact (congrArg (ppStalkEquiv x) hg).trans
        ((ppStalkEquiv_germ x ⊤ trivial (cousinPi.hom.app (op ⊤) cTop)).trans hc)
    have hEx2 : (S2_top.map topToCatSheaf).Exact := hEx2_top.map topToCatSheaf
    exact hEx2.epi_f (topToCatSheaf.map_zero _ _)
  exact ShortComplex.ShortExact.mk hExact

lemma cousinPi_top_surjective :
    Function.Surjective (cousinPi.hom.app (op ⊤)) := by
  intro s
  classical
  let supp (t : ppSubgroup ⊤) : Finset (⊤ : Opens X1.carrier) :=
    Set.Finite.toFinset (show {x : (⊤ : Opens X1.carrier) | t.1 x ≠ 0}.Finite from t.2)
  suffices h : ∀ (n : ℕ) (t : ppSubgroup ⊤), (supp t).card = n →
      ∃ c : X1.functionField,
        (cousinPi.hom.app (op ⊤) (mkConstK ⊤ c) : ppSubgroup ⊤) = t by
    let s' : ppSubgroup ⊤ := s
    obtain ⟨c, hc⟩ := h (supp s').card s' rfl
    exact ⟨mkConstK ⊤ c, hc⟩
  intro n
  induction n with
  | zero =>
      intro t ht
      refine ⟨0, ?_⟩
      change (0 : ppSubgroup ⊤) = t
      apply Subtype.ext; ext x
      symm
      by_contra hne
      have hmem : x ∈ supp t := (Set.Finite.mem_toFinset _).mpr hne
      rw [Finset.card_eq_zero.mp ht] at hmem
      exact Finset.notMem_empty x hmem
  | succ k ih =>
      intro t ht
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (supp t).card)
      have hx₀_ne0 : t.1 x₀ ≠ 0 := (Set.Finite.mem_toFinset _).mp hx₀
      have hx₀_ne_gen : x₀.1 ≠ genericPoint X1 := by
        intro hgen
        apply hx₀_ne0
        obtain ⟨f, hf⟩ := QuotientAddGroup.mk_surjective (t.1 x₀)
        rw [← hf, QuotientAddGroup.eq_zero_iff]
        change f ∈ stalkSubring x₀.1
        rw [hgen, stalkSubring_genericPoint]; trivial
      obtain ⟨f₀, hf₀⟩ := QuotientAddGroup.mk_surjective (t.1 x₀)
      have hg_exists : ∃ g : X1.functionField,
          f₀ - g ∈ stalkSubring x₀.1 ∧ ∀ y : X1, y ≠ x₀.1 → g ∈ stalkSubring y := by
        by_cases hx₀U0 : x₀.1 ∈ U0
        · obtain ⟨p, hp_irr, hp_eq, hp_iff⟩ := stalkSubring_U0_exists_irred x₀.1 hx₀U0 hx₀_ne_gen
          obtain ⟨gK, hg_p, hg_other, hg_inf⟩ := mittagLeffler_finite p hp_irr (kEquiv f₀)
          refine ⟨kEquiv.symm gK, ?_, ?_⟩
          · rw [hp_iff, map_sub, RingEquiv.apply_symm_apply]; exact hg_p
          · intro y hy
            by_cases hygen : y = genericPoint X1
            · rw [hygen, stalkSubring_genericPoint]; trivial
            · by_cases hy0 : y ∈ U0
              · obtain ⟨q, hq_irr, hq_eq, hq_iff⟩ := stalkSubring_U0_exists_irred y hy0 hygen
                rw [hq_iff, RingEquiv.apply_symm_apply]
                refine hg_other q hq_irr ?_
                intro hassoc
                apply hy
                have hIdeals : (PrimeSpectrum.comap secU0Equiv.symm.toRingHom
                    (hU0_aff.primeIdealOf ⟨y, hy0⟩)).asIdeal =
                    (PrimeSpectrum.comap secU0Equiv.symm.toRingHom
                      (hU0_aff.primeIdealOf ⟨x₀.1, hx₀U0⟩)).asIdeal := by
                  rw [hq_eq, hp_eq, Ideal.span_singleton_eq_span_singleton]
                  exact hassoc.symm
                have hPeq : hU0_aff.primeIdealOf ⟨y, hy0⟩ = hU0_aff.primeIdealOf ⟨x₀.1, hx₀U0⟩ := by
                  apply PrimeSpectrum.ext; ext r
                  have := congrArg (fun I : Ideal P2 => secU0Equiv r ∈ I) hIdeals
                  simpa [PrimeSpectrum.comap] using this
                have := congrArg hU0_aff.fromSpec hPeq
                rw [hU0_aff.fromSpec_primeIdealOf, hU0_aff.fromSpec_primeIdealOf] at this
                exact this
              · rw [(stalkSubring_not_mem_U0 y hy0).2, RingEquiv.apply_symm_apply]
                exact hg_inf
        · obtain ⟨gP, hg_inf⟩ := mittagLeffler_inf (kEquiv f₀)
          let g : X1.functionField := kEquiv.symm (algebraMap P2 K2 gP)
          refine ⟨g, ?_, ?_⟩
          · rw [(stalkSubring_not_mem_U0 x₀.1 hx₀U0).2, map_sub, RingEquiv.apply_symm_apply]
            exact hg_inf
          · intro y hy
            have hy0 : y ∈ U0 := by
              by_contra hy0'
              exact hy ((stalkSubring_not_mem_U0 x₀.1 hx₀U0).1 y hy0')
            by_cases hygen : y = genericPoint X1
            · rw [hygen, stalkSubring_genericPoint]; trivial
            · obtain ⟨q, hq_irr, _, hq_iff⟩ := stalkSubring_U0_exists_irred y hy0 hygen
              rw [hq_iff, RingEquiv.apply_symm_apply]
              exact ⟨gP, 1, fun hdvd => hq_irr.not_isUnit (isUnit_of_dvd_one hdvd), by simp⟩
      obtain ⟨g, hg_x0, hg_other⟩ := hg_exists
      let gImg : ppSubgroup ⊤ := cousinPi.hom.app (op ⊤) (mkConstK ⊤ g)
      let t' : ppSubgroup ⊤ := t - gImg
      have hmem_supp (u : ppSubgroup ⊤) (z) : z ∈ supp u ↔ u.1 z ≠ 0 :=
        Set.Finite.mem_toFinset _
      have hsupp_eq : supp t' = (supp t).erase x₀ := by
        ext y
        rw [Finset.mem_erase, hmem_supp, hmem_supp]
        change t.1 y - QuotientAddGroup.mk g ≠ 0 ↔ y ≠ x₀ ∧ t.1 y ≠ 0
        by_cases hy : y = x₀
        · subst hy
          simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_not]
          rw [← hf₀, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
          exact hg_x0
        · have hgy : (QuotientAddGroup.mk g : PP y.1) = 0 := by
            rw [QuotientAddGroup.eq_zero_iff]
            exact hg_other y.1 (fun h => hy (Subtype.ext h))
          rw [hgy, sub_zero]
          simp [hy]
      have hcard' : (supp t').card = k := by
        rw [hsupp_eq, Finset.card_erase_of_mem hx₀, ht]
        omega
      obtain ⟨c', hc'⟩ := ih t' hcard'
      refine ⟨c' + g, ?_⟩
      have hadd : mkConstK ⊤ (c' + g) = mkConstK ⊤ c' + mkConstK ⊤ g := rfl
      let cImg : ppSubgroup ⊤ := cousinPi.hom.app (op ⊤) (mkConstK ⊤ c')
      have hmap : (cousinPi.hom.app (op ⊤) (mkConstK ⊤ c' + mkConstK ⊤ g) : ppSubgroup ⊤) =
          cImg + gImg :=
        (cousinPi.hom.app (op ⊤)).hom.map_add (mkConstK ⊤ c') (mkConstK ⊤ g)
      change (cousinPi.hom.app (op ⊤) (mkConstK ⊤ (c' + g)) : ppSubgroup ⊤) = t
      rw [hadd, hmap]
      have hcImg : cImg = t' := hc'
      rw [hcImg]
      exact sub_add_cancel t gImg

noncomputable def projOne_H0_ga : zarCohom X1 (gaSheaf X1) 0 ≃+ ZMod 2 := by
  let F : CategoryTheory.Sheaf (Opens.grothendieckTopology X1.carrier) AddCommGrpCat.{0} :=
    gaSheaf X1
  let Z := (constantSheaf (Opens.grothendieckTopology X1.carrier) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of (ULift ℤ))
  have hSE := cousin_shortExact
  let e0 : F.H 0 ≃+ F.obj.obj (op ⊤) := Sheaf.H.equiv₀ F opensTopIsTerminal
  have : Nonempty (⊤ : X1.Opens) := ⟨⟨genericPoint X1, trivial⟩⟩
  have hreg : ∀ s : F.obj.obj (op ⊤),
      isRegularAtInf (kEquiv (X1.germToFunctionField ⊤ s)) ∧
      ∀ q : P2, Irreducible q → isRegularAtFinite q (kEquiv (X1.germToFunctionField ⊤ s)) :=
    fun s => ⟨by
      obtain ⟨xInf, hxInf0⟩ := exists_point_not_mem_U0
      rw [← (stalkSubring_not_mem_U0 xInf hxInf0).2]
      exact ⟨X1.presheaf.germ ⊤ xInf trivial s,
        X1.algebraMap_germ_eq_germToFunctionField (U := ⊤) trivial s⟩,
      fun q hq => by
        obtain ⟨xq, _, hxq⟩ := exists_point_U0_of_irred q hq
        rw [← hxq]
        exact ⟨X1.presheaf.germ ⊤ xq trivial s,
          X1.algebraMap_germ_eq_germToFunctionField (U := ⊤) trivial s⟩⟩
  let toZMod2 : F.obj.obj (op ⊤) →+ ZMod 2 :=
    { toFun := fun s =>
        Classical.choose
          ((regular_all_places_iff (kEquiv (X1.germToFunctionField ⊤ s))).mp (hreg s))
      map_zero' := by
        apply RatFunc.C_injective
        have hspec := Classical.choose_spec
          ((regular_all_places_iff (kEquiv (X1.germToFunctionField ⊤ 0))).mp (hreg 0))
        have h0 : kEquiv (X1.germToFunctionField ⊤ (0 : F.obj.obj (op ⊤))) = 0 := by
          change kEquiv (X1.germToFunctionField ⊤ (0 : X1.presheaf.obj (op ⊤))) = 0
          rw [map_zero, map_zero]
        exact hspec.symm.trans (h0.trans (map_zero RatFunc.C).symm)
      map_add' := fun a b => by
        apply RatFunc.C_injective
        have ha := Classical.choose_spec
          ((regular_all_places_iff (kEquiv (X1.germToFunctionField ⊤ a))).mp (hreg a))
        have hb := Classical.choose_spec
          ((regular_all_places_iff (kEquiv (X1.germToFunctionField ⊤ b))).mp (hreg b))
        have hab := Classical.choose_spec
          ((regular_all_places_iff (kEquiv (X1.germToFunctionField ⊤ (a + b)))).mp (hreg (a + b)))
        let a' : X1.presheaf.obj (op ⊤) := a
        let b' : X1.presheaf.obj (op ⊤) := b
        have hadd : kEquiv (X1.germToFunctionField ⊤ (a + b)) =
            kEquiv (X1.germToFunctionField ⊤ a) + kEquiv (X1.germToFunctionField ⊤ b) := by
          change kEquiv (X1.germToFunctionField ⊤ (a' + b')) =
            kEquiv (X1.germToFunctionField ⊤ a') + kEquiv (X1.germToFunctionField ⊤ b')
          rw [map_add, map_add]
        exact hab.symm.trans
          (hadd.trans ((congrArg₂ (· + ·) ha hb).trans (map_add RatFunc.C _ _).symm)) }
  have hspec : ∀ s : F.obj.obj (op ⊤),
      kEquiv (X1.germToFunctionField ⊤ s) = RatFunc.C (toZMod2 s) := fun s =>
    Classical.choose_spec
      ((regular_all_places_iff (kEquiv (X1.germToFunctionField ⊤ s))).mp (hreg s))
  have hinj : Function.Injective toZMod2 := fun a b hab => by
    apply X1.germToFunctionField_injective ⊤
    apply kEquiv.injective
    rw [hspec a, hspec b, hab]
  have hsurj : Function.Surjective toZMod2 := fun c => by
    let fK : constKSheaf.obj.obj (op ⊤) := mkConstK ⊤ (kEquiv.symm (RatFunc.C c))
    have hπ0 : cousinPi.hom.app (op ⊤) fK = 0 := by
      change (⟨fun x => _, _⟩ : ppSubgroup ⊤) = 0
      apply Subtype.ext; ext x
      change (QuotientAddGroup.mk (kEquiv.symm (RatFunc.C c)) : PP x.1) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      change kEquiv.symm (RatFunc.C c) ∈ stalkSubring x.1
      by_cases hxgen : x.1 = genericPoint X1
      · rw [hxgen, stalkSubring_genericPoint]; trivial
      · by_cases hx0 : x.1 ∈ U0
        · obtain ⟨p, hp_irr, _, hp_iff⟩ := stalkSubring_U0_exists_irred x.1 hx0 hxgen
          rw [hp_iff, RingEquiv.apply_symm_apply]
          exact ((regular_all_places_iff (RatFunc.C c)).mpr ⟨c, rfl⟩).2 p hp_irr
        · rw [(stalkSubring_not_mem_U0 x.1 hx0).2, RingEquiv.apply_symm_apply]
          exact ((regular_all_places_iff (RatFunc.C c)).mpr ⟨c, rfl⟩).1
    let eK : constKSheaf.H 0 ≃+ constKSheaf.obj.obj (op ⊤) :=
      Sheaf.H.equiv₀ constKSheaf opensTopIsTerminal
    let eP : ppSheaf.H 0 ≃+ ppSheaf.obj.obj (op ⊤) :=
      Sheaf.H.equiv₀ ppSheaf opensTopIsTerminal
    have hzero : Sheaf.H.map cousinPi 0 (eK.symm fK) = 0 := by
      apply eP.injective
      rw [← Sheaf.H.equiv₀_naturality opensTopIsTerminal cousinPi (eK.symm fK),
        eK.apply_symm_apply, hπ0, map_zero]
    have hEx0 := Abelian.Ext.covariant_sequence_exact₂' Z hSE 0
    obtain ⟨x, hx⟩ := (ShortComplex.ab_exact_iff _).mp hEx0 (eK.symm fK) hzero
    refine ⟨e0 x, ?_⟩
    apply RatFunc.C_injective
    rw [← hspec (e0 x)]
    have hfx : cousinIota.hom.app (op ⊤) (e0 x) = fK := by
      rw [Sheaf.H.equiv₀_naturality opensTopIsTerminal cousinIota x]
      change eK (Sheaf.H.map cousinIota 0 x) = fK
      rw [show Sheaf.H.map cousinIota 0 x = eK.symm fK from hx, eK.apply_symm_apply]
    have hval := congrArg (fun f : constKSubgroup ⊤ => f.1 ⟨genericPoint X1, trivial⟩) hfx
    change X1.germToFunctionField ⊤ (e0 x) = kEquiv.symm (RatFunc.C c) at hval
    rw [hval, RingEquiv.apply_symm_apply]
  exact e0.trans (AddEquiv.ofBijective toZMod2 ⟨hinj, hsurj⟩)

lemma projOne_Hsucc_ga (p : ℕ) :
    Subsingleton (zarCohom X1 (gaSheaf X1) (p + 1)) := by
  let Z := (constantSheaf (Opens.grothendieckTopology X1.carrier) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of (ULift ℤ))
  have hSE := cousin_shortExact
  have hK_flasque : Subsingleton (constKSheaf.H (p + 1)) :=
    @flasque_subsingleton_H X1.carrier p constKSheaf isFlasque_constK
  cases p with
  | zero =>
      let eK : constKSheaf.H 0 ≃+ constKSheaf.obj.obj (op ⊤) :=
        Sheaf.H.equiv₀ constKSheaf opensTopIsTerminal
      let eP : ppSheaf.H 0 ≃+ ppSheaf.obj.obj (op ⊤) :=
        Sheaf.H.equiv₀ ppSheaf opensTopIsTerminal
      refine subsingleton_of_forall_eq 0 fun y => ?_
      have hK0 : y.comp (Abelian.Ext.mk₀ cousinIota) (add_zero 1) = 0 := Subsingleton.elim _ _
      obtain ⟨z, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ Z hSE y hK0 rfl
      obtain ⟨fK, hfK⟩ := cousinPi_top_surjective (eP z)
      have hz_eq : (eK.symm fK).comp (Abelian.Ext.mk₀ cousinPi) (add_zero 0) = z := by
        apply eP.injective
        change eP (Sheaf.H.map cousinPi 0 (eK.symm fK)) = eP z
        rw [← Sheaf.H.equiv₀_naturality opensTopIsTerminal cousinPi (eK.symm fK),
          eK.apply_symm_apply, hfK]
      rw [← hz_eq, Abelian.Ext.comp_assoc (eK.symm fK) (Abelian.Ext.mk₀ cousinPi) hSE.extClass
        (add_zero 0) (zero_add 1) (zero_add 1),
        hSE.comp_extClass, Abelian.Ext.comp_zero]
      rfl
  | succ q =>
      have hP_flasque : Subsingleton (ppSheaf.H (q + 1)) :=
        @flasque_subsingleton_H X1.carrier q ppSheaf isFlasque_pp
      refine subsingleton_of_forall_eq 0 fun y => ?_
      have hK0 : y.comp (Abelian.Ext.mk₀ cousinIota) (add_zero (q + 2)) = 0 := Subsingleton.elim _ _
      obtain ⟨z, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ Z hSE y hK0 rfl
      rw [Subsingleton.elim z 0, Abelian.Ext.zero_comp]
      rfl

lemma two_zsmul_eq_zero_of_zmod2 {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (m : M) :
    (2 : ℤ) • m = 0 := by
  rw [← Int.cast_smul_eq_zsmul (ZMod 2)]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h2, zero_smul]

lemma two_zsmul_tmul_eq_zero {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod 2) M] (x : TensorProduct ℤ M N) : (2 : ℤ) • x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => rw [TensorProduct.smul_tmul', two_zsmul_eq_zero_of_zmod2, TensorProduct.zero_tmul]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

lemma add_self_eq_zero_of_two_zsmul {A : Type} [AddCommGroup A]
    (h2 : ∀ x : A, (2 : ℤ) • x = 0) (x : A) : x + x = 0 := by
  have := h2 x
  rwa [two_zsmul] at this

/-- Over `ZMod 2`, any `ℤ`-bilinear map between `ZMod 2`-vector spaces is `ZMod 2`-bilinear,
yielding a canonical additive equivalence `M ⊗[ℤ] N ≃+ M ⊗[ZMod 2] N`. -/
noncomputable def tensorIntEquivZMod2 (M N : Type) [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod 2) M] [Module (ZMod 2) N] :
    TensorProduct ℤ M N ≃+ TensorProduct (ZMod 2) M N :=
  let toF : TensorProduct ℤ M N →ₗ[ℤ] TensorProduct (ZMod 2) M N :=
    TensorProduct.lift
      { toFun := fun m =>
          { toFun := fun n => m ⊗ₜ[ZMod 2] n
            map_add' := fun n₁ n₂ => TensorProduct.tmul_add m n₁ n₂
            map_smul' := fun k n => by
              simp only [RingHom.id_apply]
              rw [← Int.cast_smul_eq_zsmul (ZMod 2), ← Int.cast_smul_eq_zsmul (ZMod 2),
                TensorProduct.tmul_smul] }
        map_add' := fun m₁ m₂ => by ext n; exact TensorProduct.add_tmul m₁ m₂ n
        map_smul' := fun k m => by
          ext n
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [← Int.cast_smul_eq_zsmul (ZMod 2), ← Int.cast_smul_eq_zsmul (ZMod 2),
            TensorProduct.smul_tmul'] }
  let invF : TensorProduct (ZMod 2) M N →ₗ[ZMod 2] TensorProduct ℤ M N :=
    TensorProduct.lift
      { toFun := fun m =>
          { toFun := fun n => m ⊗ₜ[ℤ] n
            map_add' := fun n₁ n₂ => TensorProduct.tmul_add m n₁ n₂
            map_smul' := fun c n => by
              fin_cases c
              · change m ⊗ₜ[ℤ] ((0 : ZMod 2) • n) = (0 : ZMod 2) • (m ⊗ₜ[ℤ] n)
                rw [zero_smul, TensorProduct.tmul_zero, zero_smul]
              · change m ⊗ₜ[ℤ] ((1 : ZMod 2) • n) = (1 : ZMod 2) • (m ⊗ₜ[ℤ] n)
                rw [one_smul, one_smul] }
        map_add' := fun m₁ m₂ => by ext n; exact TensorProduct.add_tmul m₁ m₂ n
        map_smul' := fun c m => by
          ext n
          fin_cases c
          · change ((0 : ZMod 2) • m) ⊗ₜ[ℤ] n = (0 : ZMod 2) • (m ⊗ₜ[ℤ] n)
            rw [zero_smul, TensorProduct.zero_tmul, zero_smul]
          · change ((1 : ZMod 2) • m) ⊗ₜ[ℤ] n = (1 : ZMod 2) • (m ⊗ₜ[ℤ] n)
            rw [one_smul, one_smul] }
  { toFun := toF
    invFun := invF
    left_inv := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul m n => rfl
      | add x y hx hy => simp [map_add, hx, hy]
    right_inv := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul m n => rfl
      | add x y hx hy => simp [map_add, hx, hy]
    map_add' := toF.map_add }

lemma tensorIntEquivZMod2_tmul {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod 2) M] [Module (ZMod 2) N] (m : M) (n : N) :
    tensorIntEquivZMod2 M N (m ⊗ₜ[ℤ] n) = m ⊗ₜ[ZMod 2] n := rfl

lemma tensorIntEquivZMod2_naturality {M₁ M₂ N₁ N₂ : Type}
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module (ZMod 2) M₁] [Module (ZMod 2) M₂] [Module (ZMod 2) N₁] [Module (ZMod 2) N₂]
    (f : M₁ →ₗ[ZMod 2] M₂) (g : N₁ →ₗ[ZMod 2] N₂) (x : TensorProduct ℤ M₁ N₁) :
    tensorIntEquivZMod2 M₂ N₂
      (TensorProduct.map f.toAddMonoidHom.toIntLinearMap g.toAddMonoidHom.toIntLinearMap x) =
    TensorProduct.map f g (tensorIntEquivZMod2 M₁ N₁ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => rfl
  | add x y hx hy => simp [map_add, hx, hy]

/-- Over a field `k`, tensor product of two injective linear maps is injective. -/
lemma tensorMap_injective_of_field {k V₁ V₂ W₁ W₂ : Type} [Field k]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {f : V₁ →ₗ[k] W₁} {g : V₂ →ₗ[k] W₂} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨fl, hfl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨gl, hgl⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  refine Function.LeftInverse.injective (g := TensorProduct.map fl gl) fun x => ?_
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hfl, hgl, TensorProduct.map_id]
  rfl

/-- Over a field `k`, `⋂ᵢ (Wᵢ ⊗ Wᵢ) = (⋂ᵢ Wᵢ) ⊗ (⋂ᵢ Wᵢ)` inside `V ⊗ V`. -/
lemma tensor_iInf_submodules {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {ι : Type*} (W : ι → Submodule k V) (s : TensorProduct k V V)
    (hs : ∀ i : ι, s ∈ LinearMap.range (TensorProduct.map (W i).subtype (W i).subtype)) :
    s ∈ LinearMap.range (TensorProduct.map (⨅ i, W i).subtype (⨅ i, W i).subtype) := by
  classical
  let B := Module.Basis.ofVectorSpace k V
  let coeffL (α : Module.Basis.ofVectorSpaceIndex k V) : TensorProduct k V V →ₗ[k] V :=
    (TensorProduct.rid k V).toLinearMap.comp
      (TensorProduct.map LinearMap.id (B.coord α))
  have hs_expand : ∀ x : TensorProduct k V V,
      ∃ S : Finset (Module.Basis.ofVectorSpaceIndex k V),
        x = ∑ α ∈ S, coeffL α x ⊗ₜ[k] B α := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨∅, by simp⟩
    | tmul u v =>
        refine ⟨(B.repr v).support, ?_⟩
        conv_lhs => rw [← B.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hc : coeffL α (u ⊗ₜ[k] v) = (B.repr v α) • u := by
          simp [coeffL, Module.Basis.coord_apply]
        rw [hc, TensorProduct.smul_tmul]
    | add x y ihx ihy =>
        obtain ⟨Sx, hx⟩ := ihx
        obtain ⟨Sy, hy⟩ := ihy
        refine ⟨Sx ∪ Sy, ?_⟩
        have hzero : ∀ (z : TensorProduct k V V) (S : Finset _),
            (z = ∑ α ∈ S, coeffL α z ⊗ₜ[k] B α) →
            ∀ β ∉ S, coeffL β z = 0 := fun z S hz β hβ => by
          rw [hz, map_sum, Finset.sum_eq_zero]
          intro α hα
          have hne : β ≠ α := fun h => hβ (h ▸ hα)
          simp [coeffL, Module.Basis.coord_apply, B.repr_self, Finsupp.single_eq_of_ne hne]
        have hx' : ∑ α ∈ Sx ∪ Sy, coeffL α x ⊗ₜ[k] B α = x := by
          rw [← Finset.sum_subset Finset.subset_union_left]
          · exact hx.symm
          · intro β _ hβ; rw [hzero x Sx hx β hβ, TensorProduct.zero_tmul]
        have hy' : ∑ α ∈ Sx ∪ Sy, coeffL α y ⊗ₜ[k] B α = y := by
          rw [← Finset.sum_subset Finset.subset_union_right]
          · exact hy.symm
          · intro β _ hβ; rw [hzero y Sy hy β hβ, TensorProduct.zero_tmul]
        simp_rw [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx', hy']
  have hcoeffL_mem : ∀ α, coeffL α s ∈ ⨅ i, W i := fun α => by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨t, ht⟩ := hs i
    rw [← ht]
    clear ht hs
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
        change (B.coord α b.1) • a.1 ∈ W i
        exact (W i).smul_mem _ a.2
    | add x y hx hy => rw [map_add, map_add]; exact (W i).add_mem hx hy
  let W0 := ⨅ i, W i
  let BW := Module.Basis.ofVectorSpace k W0
  obtain ⟨S, hS⟩ := hs_expand s
  let s' : TensorProduct k W0 V := ∑ α ∈ S, (⟨coeffL α s, hcoeffL_mem α⟩ : W0) ⊗ₜ[k] B α
  have hs' : TensorProduct.map W0.subtype LinearMap.id s' = s := by
    rw [hS, map_sum]
    refine Finset.sum_congr rfl fun α _ => rfl
  let coeffR (β : Module.Basis.ofVectorSpaceIndex k W0) : TensorProduct k W0 V →ₗ[k] V :=
    (TensorProduct.lid k V).toLinearMap.comp (TensorProduct.map (BW.coord β) LinearMap.id)
  have hcoordR_mem : ∀ β : Module.Basis.ofVectorSpaceIndex k W0, coeffR β s' ∈ W0 := fun β => by
    obtain ⟨r, hr⟩ := W0.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr W0.subtype_injective)
    let gβ : V →ₗ[k] k := (BW.coord β).comp r
    have hgβ : gβ.comp W0.subtype = BW.coord β := by
      rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]
    have heq : coeffR β s' =
        ((TensorProduct.lid k V).toLinearMap.comp (TensorProduct.map gβ LinearMap.id)) s := by
      rw [← hs', ← LinearMap.comp_apply, LinearMap.comp_assoc, ← TensorProduct.map_comp,
        hgβ, LinearMap.comp_id]
    rw [heq, Submodule.mem_iInf]
    intro i
    obtain ⟨t, ht⟩ := hs i
    rw [← ht]
    have hmem : ∀ z : TensorProduct k (W i) (W i),
        ((TensorProduct.lid k V).toLinearMap.comp (TensorProduct.map gβ LinearMap.id))
          (TensorProduct.map (W i).subtype (W i).subtype z) ∈ W i := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
          change (gβ a.1) • b.1 ∈ W i
          exact (W i).smul_mem _ b.2
      | add x y hx hy => rw [map_add, map_add]; exact (W i).add_mem hx hy
    exact hmem t
  have hs'_expand : ∀ x : TensorProduct k W0 V,
      ∃ T : Finset (Module.Basis.ofVectorSpaceIndex k W0),
        x = ∑ β ∈ T, BW β ⊗ₜ[k] coeffR β x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨∅, by simp⟩
    | tmul w v =>
        refine ⟨(BW.repr w).support, ?_⟩
        conv_lhs => rw [← BW.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hc : coeffR β (w ⊗ₜ[k] v) = (BW.repr w β) • v := by
          simp [coeffR, Module.Basis.coord_apply]
        rw [hc, TensorProduct.smul_tmul]
    | add x y ihx ihy =>
        obtain ⟨Tx, hx⟩ := ihx
        obtain ⟨Ty, hy⟩ := ihy
        refine ⟨Tx ∪ Ty, ?_⟩
        have hzero : ∀ (z : TensorProduct k W0 V) (T : Finset _),
            (z = ∑ β ∈ T, BW β ⊗ₜ[k] coeffR β z) →
            ∀ γ ∉ T, coeffR γ z = 0 := fun z T hz γ hγ => by
          rw [hz, map_sum, Finset.sum_eq_zero]
          intro β hβ
          have hne : γ ≠ β := fun h => hγ (h ▸ hβ)
          simp [coeffR, Module.Basis.coord_apply, BW.repr_self, Finsupp.single_eq_of_ne hne]
        have hx' : ∑ β ∈ Tx ∪ Ty, BW β ⊗ₜ[k] coeffR β x = x := by
          rw [← Finset.sum_subset Finset.subset_union_left]
          · exact hx.symm
          · intro γ _ hγ; rw [hzero x Tx hx γ hγ, TensorProduct.tmul_zero]
        have hy' : ∑ β ∈ Tx ∪ Ty, BW β ⊗ₜ[k] coeffR β y = y := by
          rw [← Finset.sum_subset Finset.subset_union_right]
          · exact hy.symm
          · intro γ _ hγ; rw [hzero y Ty hy γ hγ, TensorProduct.tmul_zero]
        simp_rw [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx', hy']
  obtain ⟨T, hT⟩ := hs'_expand s'
  refine ⟨∑ β ∈ T, BW β ⊗ₜ[k] ⟨coeffR β s', hcoordR_mem β⟩, ?_⟩
  rw [← hs']
  conv_rhs => rw [hT]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ => rfl

/-- The bilinear functional `(coeff (n + 1)) ⊗ (coeff (-1))` on `𝔽₂[T, T⁻¹] ⊗ 𝔽₂[T, T⁻¹]`
separates `T^{n+1} ⊗ T^{-1}` from `𝔽₂[T]^{\otimes 2} + 𝔽₂[T⁻¹]^{\otimes 2}`. -/
noncomputable def laurentCoeffLinear (m : ℤ) :
    LaurentPolynomial (ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun p := p.coeff m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def laurentSepFunctional (n : ℕ) :
    TensorProduct (ZMod 2) (LaurentPolynomial (ZMod 2)) (LaurentPolynomial (ZMod 2)) →ₗ[ZMod 2]
      ZMod 2 :=
  (TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap.comp
    (TensorProduct.map (laurentCoeffLinear ((n : ℤ) + 1)) (laurentCoeffLinear (-1)))

lemma laurentSepFunctional_tmul (n : ℕ) (p q : LaurentPolynomial (ZMod 2)) :
    laurentSepFunctional n (p ⊗ₜ[ZMod 2] q) = p.coeff ((n : ℤ) + 1) * q.coeff (-1) := rfl

/-- Any `AddMonoidHom` between `ZMod 2`-modules is `ZMod 2`-linear. -/
def addMonoidHomToZMod2Linear {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod 2) M] [Module (ZMod 2) N] (f : M →+ N) : M →ₗ[ZMod 2] N where
  toFun := f
  map_add' := f.map_add
  map_smul' c m := by
    fin_cases c
    · change f ((0 : ZMod 2) • m) = (0 : ZMod 2) • f m
      rw [zero_smul, map_zero, zero_smul]
    · change f ((1 : ZMod 2) • m) = (1 : ZMod 2) • f m
      rw [one_smul, one_smul]

/-- Natural `ZMod 2`-algebra structure on sections of `X1`. -/
noncomputable def secZMod2RingHom (U : X1.Opens) : ZMod 2 →+* X1.presheaf.obj (op U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (ZMod 2))).inv ≫
    (projectiveSpaceToSpec (ZMod 2) 1).appLE ⊤ U le_top).hom

noncomputable local instance secZMod2Alg (U : X1.Opens) :
    Algebra (ZMod 2) (X1.presheaf.obj (op U)) :=
  (secZMod2RingHom U).toAlgebra

noncomputable local instance funcFieldZMod2Alg : Algebra (ZMod 2) X1.functionField :=
  haveI : Nonempty (⊤ : X1.Opens) := ⟨⟨genericPoint X1, trivial⟩⟩
  ((X1.germToFunctionField ⊤).hom.comp (secZMod2RingHom ⊤)).toAlgebra

noncomputable def germLin (U : X1.Opens) [Nonempty U] :
    X1.presheaf.obj (op U) →ₗ[ZMod 2] X1.functionField :=
  addMonoidHomToZMod2Linear (X1.germToFunctionField U).hom.toAddMonoidHom

noncomputable def tensorGerm (U : X1.Opens) [Nonempty U] :
    (gaTensorPresheaf X1).obj (op U) →+
      TensorProduct (ZMod 2) X1.functionField X1.functionField :=
  (TensorProduct.map (germLin U) (germLin U)).toAddMonoidHom.comp
    (tensorIntEquivZMod2 (X1.presheaf.obj (op U)) (X1.presheaf.obj (op U))).toAddMonoidHom

lemma tensorGerm_injective (U : X1.Opens) [Nonempty U] :
    Function.Injective (tensorGerm U) := by
  have h1 : Function.Injective (germLin U) := X1.germToFunctionField_injective U
  exact (tensorMap_injective_of_field h1 h1).comp (tensorIntEquivZMod2 _ _).injective

lemma tensorGerm_res (U V : X1.Opens) [Nonempty U] [Nonempty V] (hUV : U ≤ V)
    (s : (gaTensorPresheaf X1).obj (op V)) :
    tensorGerm U ((gaTensorPresheaf X1).map (homOfLE hUV).op s) = tensorGerm V s := by
  let rLin : X1.presheaf.obj (op V) →ₗ[ZMod 2] X1.presheaf.obj (op U) :=
    addMonoidHomToZMod2Linear (X1.presheaf.map (homOfLE hUV).op).hom.toAddMonoidHom
  let s' : TensorProduct ℤ (X1.presheaf.obj (op V)) (X1.presheaf.obj (op V)) := s
  change TensorProduct.map (germLin U) (germLin U)
      (tensorIntEquivZMod2 (X1.presheaf.obj (op U)) (X1.presheaf.obj (op U))
        (TensorProduct.map rLin.toAddMonoidHom.toIntLinearMap
          rLin.toAddMonoidHom.toIntLinearMap s')) =
    TensorProduct.map (germLin V) (germLin V)
      (tensorIntEquivZMod2 (X1.presheaf.obj (op V)) (X1.presheaf.obj (op V)) s')
  rw [tensorIntEquivZMod2_naturality]
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  have hg : (germLin U).comp rLin = germLin V := by
    ext a
    exact X1.presheaf.germ_res_apply (homOfLE hUV) (genericPoint X1)
      (((genericPoint_spec X1).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)) a
  rw [hg]

lemma subsingleton_presheaf_of_eq_bot (U : X1.Opens) (hU : U = ⊥) :
    Subsingleton (X1.presheaf.obj (op U)) := by
  subst hU
  have hsup : (⨆ i : PEmpty.{1}, PEmpty.elim i : X1.Opens) = ⊥ := iSup_of_empty _
  have hsh : TopCat.Presheaf.IsSheaf X1.presheaf := X1.sheaf.property
  obtain ⟨s₀, _, huniq⟩ := hsh.isSheafUniqueGluing (ι := PEmpty.{1})
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  refine ⟨fun a b => ?_⟩
  let e : X1.presheaf.obj (op ⊥) ≃ X1.presheaf.obj (op (⨆ i : PEmpty.{1}, PEmpty.elim i)) :=
    (X1.presheaf.mapIso (eqToIso hsup).op).commRingCatIsoToRingEquiv.toEquiv
  apply e.injective
  exact (huniq (e a) (fun i => i.elim)).trans (huniq (e b) (fun i => i.elim)).symm

lemma subsingleton_tensor_of_eq_bot (U : X1.Opens) (hU : U = ⊥) :
    Subsingleton ((gaTensorPresheaf X1).obj (op U)) := by
  have hsub := subsingleton_presheaf_of_eq_bot U hU
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ z : TensorProduct ℤ (X1.presheaf.obj (op U)) (X1.presheaf.obj (op U)), z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact (h0 x).trans (h0 y).symm

/-- Section 5 (sheaf half): `gaTensorPresheaf X1` is ALREADY a Zariski sheaf on `ℙ¹_{𝔽₂}`! -/
lemma isSheaf_gaTensorPresheaf_X1 :
    TopCat.Presheaf.IsSheaf (gaTensorPresheaf X1) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  by_cases hne : ((⨆ i, U i : X1.Opens) : Set X1).Nonempty
  · have hSup_ne : Nonempty (⨆ i, U i : X1.Opens) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    obtain ⟨i₀, hi₀_mem⟩ : ∃ i₀ : ι, hne.choose ∈ U i₀ := by
      have := hne.choose_spec
      simpa using this
    have hi₀_ne : Nonempty (U i₀) := ⟨⟨hne.choose, hi₀_mem⟩⟩
    let sK : TensorProduct (ZMod 2) X1.functionField X1.functionField :=
      tensorGerm (U i₀) (sf i₀)
    have hagree : ∀ (i : ι) (hi : Nonempty (U i)),
        tensorGerm (U i) (sf i) = sK := fun i hi => by
      have hUi_ne : ((U i : X1.Opens) : Set X1).Nonempty := ⟨hi.some.1, hi.some.2⟩
      have hUi0_ne : ((U i₀ : X1.Opens) : Set X1).Nonempty := ⟨hne.choose, hi₀_mem⟩
      obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (U i).isOpen (U i₀).isOpen hUi_ne hUi0_ne
      have hinf_ne : Nonempty (U i ⊓ U i₀ : X1.Opens) := ⟨⟨z, hz⟩⟩
      calc tensorGerm (U i) (sf i)
          = tensorGerm (U i ⊓ U i₀)
              ((gaTensorPresheaf X1).map (homOfLE inf_le_left).op (sf i)) :=
            (tensorGerm_res (U i ⊓ U i₀) (U i) inf_le_left (sf i)).symm
        _ = tensorGerm (U i ⊓ U i₀)
              ((gaTensorPresheaf X1).map (homOfLE inf_le_right).op (sf i₀)) := by
            rw [show (homOfLE inf_le_left : U i ⊓ U i₀ ⟶ U i) = (U i).infLELeft (U i₀) from
                Subsingleton.elim _ _,
              hcompat i i₀,
              show (U i).infLERight (U i₀) = homOfLE inf_le_right from Subsingleton.elim _ _]
        _ = sK :=
            tensorGerm_res (U i ⊓ U i₀) (U i₀) inf_le_right (sf i₀)
    -- Index nonempty opens in the cover
    let I := { i : ι // Nonempty (U i) }
    let W (j : I) : Submodule (ZMod 2) X1.functionField :=
      LinearMap.range (@germLin (U j.1) j.2)
    have hsK_mem : ∀ j : I,
        sK ∈ LinearMap.range (TensorProduct.map (W j).subtype (W j).subtype) := fun j => by
      have := j.2
      rw [← hagree j.1 j.2]
      let g : X1.presheaf.obj (op (U j.1)) →ₗ[ZMod 2] W j :=
        (germLin (U j.1)).rangeRestrict
      refine ⟨TensorProduct.map g g (tensorIntEquivZMod2 _ _ (sf j.1)), ?_⟩
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      rfl
    have hsK_iInf := tensor_iInf_submodules W sK hsK_mem
    -- Now prove `⨅ j, W j ≤ LinearMap.range (germLin (⨆ i, U i))` using `X1.sheaf`!
    have hiInf_le : (⨅ j : I, W j) ≤ LinearMap.range (germLin (⨆ i, U i)) := by
      intro f hf
      rw [Submodule.mem_iInf] at hf
      have hex : ∀ i : ι, ∃ a : X1.presheaf.obj (op (U i)),
          ∀ (hi : Nonempty (U i)), @germLin (U i) hi a = f := fun i => by
        by_cases hi : Nonempty (U i)
        · obtain ⟨a, ha⟩ := hf ⟨i, hi⟩
          exact ⟨a, fun _ => ha⟩
        · exact ⟨0, fun h => (hi h).elim⟩
      choose af haf using hex
      have hcompat_O : TopCat.Presheaf.IsCompatible X1.presheaf U af := fun i j => by
        by_cases hinf : Nonempty (U i ⊓ U j : X1.Opens)
        · have : Nonempty (U i) := ⟨⟨hinf.some.1, hinf.some.2.1⟩⟩
          have : Nonempty (U j) := ⟨⟨hinf.some.1, hinf.some.2.2⟩⟩
          apply X1.germToFunctionField_injective (U i ⊓ U j)
          have h1 : X1.germToFunctionField (U i ⊓ U j)
              (X1.presheaf.map (homOfLE inf_le_left).op (af i)) = f := by
            have := X1.presheaf.germ_res_apply (homOfLE (inf_le_left : U i ⊓ U j ≤ U i))
              (genericPoint X1)
              (((genericPoint_spec X1).mem_open_set_iff (U i ⊓ U j).isOpen).mpr
                (by simpa using hinf)) (af i)
            exact this.trans (haf i inferInstance)
          have h2 : X1.germToFunctionField (U i ⊓ U j)
              (X1.presheaf.map (homOfLE inf_le_right).op (af j)) = f := by
            have := X1.presheaf.germ_res_apply (homOfLE (inf_le_right : U i ⊓ U j ≤ U j))
              (genericPoint X1)
              (((genericPoint_spec X1).mem_open_set_iff (U i ⊓ U j).isOpen).mpr
                (by simpa using hinf)) (af j)
            exact this.trans (haf j inferInstance)
          exact h1.trans h2.symm
        · have hbot : (U i ⊓ U j : X1.Opens) = ⊥ := by
            ext x
            change _ ↔ False; simp only [iff_false]
            intro hx
            exact hinf ⟨⟨x, hx⟩⟩
          have := subsingleton_presheaf_of_eq_bot (U i ⊓ U j) hbot
          exact Subsingleton.elim _ _
      have hshX1 : TopCat.Presheaf.IsSheaf X1.presheaf := X1.sheaf.property
      obtain ⟨a, ha_glue, _⟩ := hshX1.isSheafUniqueGluing U af hcompat_O
      refine ⟨a, ?_⟩
      have hres := X1.presheaf.germ_res_apply (homOfLE (le_iSup U i₀)) (genericPoint X1)
        (((genericPoint_spec X1).mem_open_set_iff (U i₀).isOpen).mpr (by simpa using hi₀_ne)) a
      calc germLin (⨆ i, U i) a
          = germLin (U i₀) (X1.presheaf.map (homOfLE (le_iSup U i₀)).op a) := hres.symm
        _ = germLin (U i₀) (af i₀) := by
            rw [show (homOfLE (le_iSup U i₀) : U i₀ ⟶ ⨆ i, U i) = Opens.leSupr U i₀ from
              Subsingleton.elim _ _, ha_glue i₀]
        _ = f := haf i₀ hi₀_ne
    -- Lift `sK` along `tensorGerm (⨆ i, U i)`
    let WInf : Submodule (ZMod 2) X1.functionField := ⨅ j : I, W j
    obtain ⟨t, ht⟩ := hsK_iInf
    let eSup : WInf →ₗ[ZMod 2] X1.presheaf.obj (op (⨆ i, U i)) :=
      (LinearEquiv.ofInjective (germLin (⨆ i, U i))
        (X1.germToFunctionField_injective _)).symm.toLinearMap.comp
        (Submodule.inclusion hiInf_le)
    have heSup : (germLin (⨆ i, U i)).comp eSup = WInf.subtype := by
      ext w
      exact congrArg Subtype.val ((LinearEquiv.ofInjective (germLin (⨆ i, U i))
        (X1.germToFunctionField_injective _)).apply_symm_apply ⟨w.1, hiInf_le w.2⟩)
    let s : (gaTensorPresheaf X1).obj (op (⨆ i, U i)) :=
      (tensorIntEquivZMod2 (X1.presheaf.obj (op (⨆ i, U i)))
        (X1.presheaf.obj (op (⨆ i, U i)))).symm (TensorProduct.map eSup eSup t)
    have hs_germ : tensorGerm (⨆ i, U i) s = sK := by
      change TensorProduct.map (germLin (⨆ i, U i)) (germLin (⨆ i, U i))
        (tensorIntEquivZMod2 _ _
          ((tensorIntEquivZMod2 _ _).symm (TensorProduct.map eSup eSup t))) = sK
      rw [AddEquiv.apply_symm_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp, heSup, ht]
    refine ⟨s, ?_, ?_⟩
    · intro i
      by_cases hi : Nonempty (U i)
      · apply tensorGerm_injective (U i)
        rw [show (Opens.leSupr U i : U i ⟶ ⨆ j, U j) = homOfLE (le_iSup U i) from
            Subsingleton.elim _ _,
          tensorGerm_res (U i) (⨆ j, U j) (le_iSup U i) s, hs_germ, hagree i hi]
      · have hbot : U i = ⊥ := by
          ext x; change _ ↔ False; simp only [iff_false]; intro hx; exact hi ⟨⟨x, hx⟩⟩
        have := subsingleton_tensor_of_eq_bot (U i) hbot
        exact Subsingleton.elim _ _
    · intro s' hs'
      apply tensorGerm_injective (⨆ i, U i)
      rw [hs_germ]
      calc tensorGerm (⨆ i, U i) s'
          = tensorGerm (U i₀)
              ((gaTensorPresheaf X1).map (homOfLE (le_iSup U i₀)).op s') :=
            (tensorGerm_res (U i₀) (⨆ i, U i) (le_iSup U i₀) s').symm
        _ = sK := by
            rw [show (homOfLE (le_iSup U i₀) : U i₀ ⟶ ⨆ i, U i) = Opens.leSupr U i₀ from
              Subsingleton.elim _ _, hs' i₀]
  · have hbot : (⨆ i, U i : X1.Opens) = ⊥ := by
      ext x; change _ ↔ False; simp only [iff_false]; intro hx; exact hne ⟨x, hx⟩
    have := subsingleton_tensor_of_eq_bot (⨆ i, U i) hbot
    refine ⟨0, fun i => ?_, fun _ _ => Subsingleton.elim _ _⟩
    have hbot_i : U i = ⊥ := le_bot_iff.mp (hbot ▸ le_iSup U i)
    have := subsingleton_tensor_of_eq_bot (U i) hbot_i
    exact Subsingleton.elim _ _

/-- Section 6: `zarCohom X1 (gaTensorSheaf X1) 1` is `Infinite` via Mayer-Vietoris! -/
lemma projOne_H1_gaTensor_infinite :
    Infinite (zarCohom X1 (gaTensorSheaf X1) 1) := by
  let F : CategoryTheory.Sheaf (Opens.grothendieckTopology X1.carrier) AddCommGrpCat.{0} :=
    gaTensorSheaf X1
  have hSh : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X1.carrier)
      (gaTensorPresheaf X1) :=
    isSheaf_gaTensorPresheaf_X1
  have hIsoToSh : IsIso (CategoryTheory.toSheafify (Opens.grothendieckTopology X1.carrier)
      (gaTensorPresheaf X1)) :=
    CategoryTheory.isIso_toSheafify (Opens.grothendieckTopology X1.carrier) hSh
  let eSh : gaTensorPresheaf X1 ≅ F.obj :=
    @asIso _ _ _ _ (CategoryTheory.toSheafify (Opens.grothendieckTopology X1.carrier)
      (gaTensorPresheaf X1)) hIsoToSh
  let S := Opens.mayerVietorisSquare U0 U1
  -- Additive equivalences on `H'^0(S.X₂), H'^0(S.X₃), H'^0(S.X₁)`
  let e0Lin : (X1.presheaf.obj (op U0) : Type) ≃ₗ[ZMod 2] Polynomial (ZMod 2) :=
    { addMonoidHomToZMod2Linear secU0Equiv.toAddEquiv.toAddMonoidHom with
      invFun := secU0Equiv.symm
      left_inv := secU0Equiv.left_inv
      right_inv := secU0Equiv.right_inv }
  let e1Lin : (X1.presheaf.obj (op U1) : Type) ≃ₗ[ZMod 2] Polynomial (ZMod 2) :=
    { addMonoidHomToZMod2Linear secU1Equiv.toAddEquiv.toAddMonoidHom with
      invFun := secU1Equiv.symm
      left_inv := secU1Equiv.left_inv
      right_inv := secU1Equiv.right_inv }
  let e01Lin : (X1.presheaf.obj (op U01) : Type) ≃ₗ[ZMod 2] LaurentPolynomial (ZMod 2) :=
    { addMonoidHomToZMod2Linear secU01Equiv.toAddEquiv.toAddMonoidHom with
      invFun := secU01Equiv.symm
      left_inv := secU01Equiv.left_inv
      right_inv := secU01Equiv.right_inv }
  let e0Int : ((gaTensorPresheaf X1).obj (op S.X₂) : Type) ≃+
      TensorProduct (ZMod 2) (X1.presheaf.obj (op U0)) (X1.presheaf.obj (op U0)) :=
    tensorIntEquivZMod2 (X1.presheaf.obj (op U0)) (X1.presheaf.obj (op U0))
  let e1Int : ((gaTensorPresheaf X1).obj (op S.X₃) : Type) ≃+
      TensorProduct (ZMod 2) (X1.presheaf.obj (op U1)) (X1.presheaf.obj (op U1)) :=
    tensorIntEquivZMod2 (X1.presheaf.obj (op U1)) (X1.presheaf.obj (op U1))
  let e01Int : ((gaTensorPresheaf X1).obj (op S.X₁) : Type) ≃+
      TensorProduct (ZMod 2) (X1.presheaf.obj (op U01)) (X1.presheaf.obj (op U01)) :=
    tensorIntEquivZMod2 (X1.presheaf.obj (op U01)) (X1.presheaf.obj (op U01))
  let H0_U0 : F.H' 0 S.X₂ ≃+
      TensorProduct (ZMod 2) (Polynomial (ZMod 2)) (Polynomial (ZMod 2)) :=
    (H'_zero_addEquiv F S.X₂).trans <|
      (eSh.app (op S.X₂)).symm.addCommGroupIsoToAddEquiv.trans <|
        e0Int.trans (TensorProduct.congr e0Lin e0Lin).toAddEquiv
  let H0_U1 : F.H' 0 S.X₃ ≃+
      TensorProduct (ZMod 2) (Polynomial (ZMod 2)) (Polynomial (ZMod 2)) :=
    (H'_zero_addEquiv F S.X₃).trans <|
      (eSh.app (op S.X₃)).symm.addCommGroupIsoToAddEquiv.trans <|
        e1Int.trans (TensorProduct.congr e1Lin e1Lin).toAddEquiv
  let H0_U01 : F.H' 0 S.X₁ ≃+
      TensorProduct (ZMod 2) (LaurentPolynomial (ZMod 2)) (LaurentPolynomial (ZMod 2)) :=
    (H'_zero_addEquiv F S.X₁).trans <|
      (eSh.app (op S.X₁)).symm.addCommGroupIsoToAddEquiv.trans <|
        e01Int.trans (TensorProduct.congr e01Lin e01Lin).toAddEquiv
  let toLaurentLin : Polynomial (ZMod 2) →ₗ[ZMod 2] LaurentPolynomial (ZMod 2) :=
    addMonoidHomToZMod2Linear (Polynomial.toLaurent (R := ZMod 2)).toAddMonoidHom
  let toLaurentInvLin : Polynomial (ZMod 2) →ₗ[ZMod 2] LaurentPolynomial (ZMod 2) :=
    addMonoidHomToZMod2Linear toLaurentInv.toAddMonoidHom
  have hres0 : ∀ y : F.H' 0 S.X₂,
      H0_U01 ((F.cohomologyPresheaf 0).map S.f₁₂.op y) =
        TensorProduct.map toLaurentLin toLaurentLin (H0_U0 y) := fun y => by
    dsimp only [H0_U01, H0_U0, AddEquiv.trans_apply]
    rw [H'_zero_addEquiv_naturality F S.f₁₂ y]
    have hnat : (eSh.app (op S.X₁)).inv (F.obj.map S.f₁₂.op (H'_zero_addEquiv F S.X₂ y)) =
        (gaTensorPresheaf X1).map S.f₁₂.op
          ((eSh.app (op S.X₂)).inv (H'_zero_addEquiv F S.X₂ y)) := by
      have := ConcreteCategory.congr_hom (eSh.inv.naturality S.f₁₂.op) (H'_zero_addEquiv F S.X₂ y)
      exact this
    change (TensorProduct.congr e01Lin e01Lin)
      (e01Int ((eSh.app (op S.X₁)).inv (F.obj.map S.f₁₂.op (H'_zero_addEquiv F S.X₂ y)))) = _
    rw [hnat]
    let r0 : X1.presheaf.obj (op U0) →ₗ[ZMod 2] X1.presheaf.obj (op U01) :=
      addMonoidHomToZMod2Linear (X1.presheaf.map S.f₁₂.op).hom.toAddMonoidHom
    let v0 : TensorProduct ℤ (X1.presheaf.obj (op U0)) (X1.presheaf.obj (op U0)) :=
      (eSh.app (op S.X₂)).inv (H'_zero_addEquiv F S.X₂ y)
    change (TensorProduct.congr e01Lin e01Lin)
      (tensorIntEquivZMod2 (X1.presheaf.obj (op U01)) (X1.presheaf.obj (op U01))
        (TensorProduct.map r0.toAddMonoidHom.toIntLinearMap r0.toAddMonoidHom.toIntLinearMap v0)) =
      TensorProduct.map toLaurentLin toLaurentLin
        ((TensorProduct.congr e0Lin e0Lin)
          (tensorIntEquivZMod2 (X1.presheaf.obj (op U0)) (X1.presheaf.obj (op U0)) v0))
    rw [tensorIntEquivZMod2_naturality]
    change (TensorProduct.map e01Lin.toLinearMap e01Lin.toLinearMap) (TensorProduct.map r0 r0 _) =
      TensorProduct.map toLaurentLin toLaurentLin
        ((TensorProduct.map e0Lin.toLinearMap e0Lin.toLinearMap) _)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp]
    have hcomp : e01Lin.toLinearMap.comp r0 = toLaurentLin.comp e0Lin.toLinearMap :=
      LinearMap.ext fun s => secU01Equiv_res_U0 s
    rw [hcomp]
  have hres1 : ∀ y : F.H' 0 S.X₃,
      H0_U01 ((F.cohomologyPresheaf 0).map S.f₁₃.op y) =
        TensorProduct.map toLaurentInvLin toLaurentInvLin (H0_U1 y) := fun y => by
    dsimp only [H0_U01, H0_U1, AddEquiv.trans_apply]
    rw [H'_zero_addEquiv_naturality F S.f₁₃ y]
    have hnat : (eSh.app (op S.X₁)).inv (F.obj.map S.f₁₃.op (H'_zero_addEquiv F S.X₃ y)) =
        (gaTensorPresheaf X1).map S.f₁₃.op
          ((eSh.app (op S.X₃)).inv (H'_zero_addEquiv F S.X₃ y)) := by
      have := ConcreteCategory.congr_hom (eSh.inv.naturality S.f₁₃.op) (H'_zero_addEquiv F S.X₃ y)
      exact this
    change (TensorProduct.congr e01Lin e01Lin)
      (e01Int ((eSh.app (op S.X₁)).inv (F.obj.map S.f₁₃.op (H'_zero_addEquiv F S.X₃ y)))) = _
    rw [hnat]
    let r1 : X1.presheaf.obj (op U1) →ₗ[ZMod 2] X1.presheaf.obj (op U01) :=
      addMonoidHomToZMod2Linear (X1.presheaf.map S.f₁₃.op).hom.toAddMonoidHom
    let v1 : TensorProduct ℤ (X1.presheaf.obj (op U1)) (X1.presheaf.obj (op U1)) :=
      (eSh.app (op S.X₃)).inv (H'_zero_addEquiv F S.X₃ y)
    change (TensorProduct.congr e01Lin e01Lin)
      (tensorIntEquivZMod2 (X1.presheaf.obj (op U01)) (X1.presheaf.obj (op U01))
        (TensorProduct.map r1.toAddMonoidHom.toIntLinearMap r1.toAddMonoidHom.toIntLinearMap v1)) =
      TensorProduct.map toLaurentInvLin toLaurentInvLin
        ((TensorProduct.congr e1Lin e1Lin)
          (tensorIntEquivZMod2 (X1.presheaf.obj (op U1)) (X1.presheaf.obj (op U1)) v1))
    rw [tensorIntEquivZMod2_naturality]
    change (TensorProduct.map e01Lin.toLinearMap e01Lin.toLinearMap) (TensorProduct.map r1 r1 _) =
      TensorProduct.map toLaurentInvLin toLaurentInvLin
        ((TensorProduct.map e1Lin.toLinearMap e1Lin.toLinearMap) _)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp]
    have hcomp : e01Lin.toLinearMap.comp r1 = toLaurentInvLin.comp e1Lin.toLinearMap :=
      LinearMap.ext fun s => secU01Equiv_res_U1 s
    rw [hcomp]
  -- Extract exactness of `fromBiprod ⟶ δ` from `S.sequence_exact F 0 1 rfl`
  have hExactMV : ∀ x : F.H' 0 S.X₁,
      S.δ F 0 1 rfl x = 0 →
      ∃ (y₀ : F.H' 0 S.X₂) (y₁ : F.H' 0 S.X₃),
        (F.cohomologyPresheaf 0).map S.f₁₂.op y₀ -
          (F.cohomologyPresheaf 0).map S.f₁₃.op y₁ = x := by
    intro x hx
    have hsc :
        (ShortComplex.mk (S.fromBiprod F 0) (S.δ F 0 1 rfl) (S.fromBiprod_δ F 0 1 rfl)).Exact :=
      (S.sequence_exact F 0 1 rfl).exact 1 (by omega)
    obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp hsc x hx
    obtain ⟨⟨y₀, y₁⟩, rfl⟩ :=
      (AddCommGrpCat.biprodIsoProd (F.H' 0 S.X₂)
        (F.H' 0 S.X₃)).addCommGroupIsoToAddEquiv.symm.surjective y
    refine ⟨y₀, y₁, ?_⟩
    rw [← hy]
    exact (S.fromBiprod_biprodIsoProd_inv_apply F y₀ y₁).symm
  -- Vanishing of `laurentSepFunctional m` on `im(toLaurent ⊗ toLaurent)` and
  -- `im(toLaurentInv ⊗ toLaurentInv)`
  have hvan0 : ∀ (m : ℕ) (a : TensorProduct (ZMod 2) (Polynomial (ZMod 2)) (Polynomial (ZMod 2))),
      laurentSepFunctional m (TensorProduct.map toLaurentLin toLaurentLin a) = 0 := fun m a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
        rw [TensorProduct.map_tmul, laurentSepFunctional_tmul]
        have hq : (toLaurentLin q).coeff (-1) = 0 := toLaurent_coeff_neg q (-1) (by omega)
        rw [hq, mul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have hvan1 : ∀ (m : ℕ) (b : TensorProduct (ZMod 2) (Polynomial (ZMod 2)) (Polynomial (ZMod 2))),
      laurentSepFunctional m
        (TensorProduct.map toLaurentInvLin toLaurentInvLin b) = 0 := fun m b => by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
        rw [TensorProduct.map_tmul, laurentSepFunctional_tmul]
        have hp : (toLaurentInvLin p).coeff ((m : ℤ) + 1) = 0 :=
          toLaurentInv_coeff_pos p ((m : ℤ) + 1) (by omega)
        rw [hp, zero_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  -- Define infinite injective family `c : ℕ → zarCohom X1 (gaTensorSheaf X1) 1`
  let elem (n : ℕ) :
      TensorProduct (ZMod 2) (LaurentPolynomial (ZMod 2)) (LaurentPolynomial (ZMod 2)) :=
    LaurentPolynomial.T ((n : ℤ) + 1) ⊗ₜ[ZMod 2] LaurentPolynomial.T (-1)
  let topIso : F.H' 1 S.X₄ ≅ F.H' 1 ⊤ :=
    (F.cohomologyPresheaf 1).mapIso (eqToIso U0_sup_U1.symm).op
  let c (n : ℕ) : zarCohom X1 (gaTensorSheaf X1) 1 :=
    H'_top_addEquiv_H F 1 (topIso.hom (S.δ F 0 1 rfl (H0_U01.symm (elem n))))
  have hc_inj : Function.Injective c := by
    intro m n hmn
    have h1 : topIso.hom (S.δ F 0 1 rfl (H0_U01.symm (elem m))) =
        topIso.hom (S.δ F 0 1 rfl (H0_U01.symm (elem n))) :=
      (H'_top_addEquiv_H F 1).injective hmn
    have h2 : S.δ F 0 1 rfl (H0_U01.symm (elem m)) = S.δ F 0 1 rfl (H0_U01.symm (elem n)) :=
      topIso.addCommGroupIsoToAddEquiv.injective h1
    have hsub : S.δ F 0 1 rfl (H0_U01.symm (elem m - elem n)) = 0 := by
      rw [map_sub, map_sub, h2, sub_self]
    obtain ⟨y₀, y₁, hy⟩ := hExactMV (H0_U01.symm (elem m - elem n)) hsub
    have heq : elem m - elem n =
        TensorProduct.map toLaurentLin toLaurentLin (H0_U0 y₀) -
          TensorProduct.map toLaurentInvLin toLaurentInvLin (H0_U1 y₁) := by
      rw [← H0_U01.apply_symm_apply (elem m - elem n), ← hy, map_sub]
      exact congrArg₂ (· - ·) (hres0 y₀) (hres1 y₁)
    have hsep := congrArg (laurentSepFunctional m) heq
    rw [map_sub, map_sub, hvan0, hvan1, sub_self] at hsep
    have hm_val : laurentSepFunctional m (elem m) = 1 := by
      rw [laurentSepFunctional_tmul]
      change (Finsupp.single ((m : ℤ) + 1) (1 : ZMod 2) ((m : ℤ) + 1)) *
        (Finsupp.single (-1 : ℤ) (1 : ZMod 2) (-1)) = 1
      simp
    by_contra hne
    have hn_val : laurentSepFunctional m (elem n) = 0 := by
      rw [laurentSepFunctional_tmul]
      change (Finsupp.single ((n : ℤ) + 1) (1 : ZMod 2) ((m : ℤ) + 1)) *
        (Finsupp.single (-1 : ℤ) (1 : ZMod 2) (-1)) = 0
      rw [Finsupp.single_eq_of_ne (by omega), zero_mul]
    rw [hm_val, hn_val, sub_zero] at hsep
    exact one_ne_zero hsep
  exact Infinite.of_injective c hc_inj

end OMA.P_mo_295041

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295041.main) :=
  open OMA.S_mo_295041 OMA.P_mo_295041 in by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro (hL | hR)
  · obtain ⟨m, r, q, ⟨e⟩⟩ :=
      hL (ZMod 2) X1 (projectiveSpaceToSpec (ZMod 2) 1) projOne_isSmoothProjective 1
    have hfin_ga : ∀ n : ℕ, Finite (zarCohom X1 (gaSheaf X1) n)
      | 0 => Finite.of_equiv (ZMod 2) projOne_H0_ga.symm.toEquiv
      | n + 1 =>
          have : Subsingleton (zarCohom X1 (gaSheaf X1) (n + 1)) := projOne_Hsucc_ga n
          inferInstance
    have : ∀ i : Fin m,
        Finite (iterTensor (fun n => zarCohom X1 (gaSheaf X1) n) (r i) (q i)) :=
      fun i => finite_iterTensor _ hfin_ga (r i) (q i)
    have : Finite (∀ i : Fin m,
        iterTensor (fun n => zarCohom X1 (gaSheaf X1) n) (r i) (q i)) :=
      Pi.finite
    have : Finite (zarCohom X1 (gaTensorSheaf X1) 1) :=
      Finite.of_equiv _ e.symm.toEquiv
    have := projOne_H1_gaTensor_infinite
    exact not_finite (zarCohom X1 (gaTensorSheaf X1) 1)
  · have hHga : ∀ q : ℕ,
        Nonempty (zarCohom (projectiveSpace (ZMod 2) 0)
            (gaSheaf (projectiveSpace (ZMod 2) 0)) q ≃+
          zarCohom X1 (gaSheaf X1) q)
      | 0 => ⟨projZero_H0_ga.trans projOne_H0_ga.symm⟩
      | q + 1 =>
          have := projZero_Hsucc_ga q
          have := projOne_Hsucc_ga q
          ⟨AddEquiv.ofBijective (0 : _ →+ _)
            ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩⟩
    obtain ⟨e1⟩ :=
      hR (ZMod 2) (projectiveSpace (ZMod 2) 0) X1
        (projectiveSpaceToSpec (ZMod 2) 0) (projectiveSpaceToSpec (ZMod 2) 1)
        projZero_isSmoothProjective projOne_isSmoothProjective hHga 1
    have := projZero_H1_gaTensor
    have : Subsingleton (zarCohom X1 (gaTensorSheaf X1) 1) :=
      e1.symm.injective.subsingleton
    have := projOne_H1_gaTensor_infinite
    exact not_finite (zarCohom X1 (gaTensorSheaf X1) 1)
