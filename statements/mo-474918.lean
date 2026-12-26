import Mathlib

/-!
# Cofibrancy is invisible in the infinity category of spectra

Source: https://mathoverflow.net/questions/474918

The question compares two models of spectra: Omega spectra of fibrant objects with no condition on
the structure maps, and the fibrant and cofibrant objects of the Bousfield Friedlander model
structure, where in addition the structure maps are cofibrations. It asks why the cofibrancy
condition is not important and how to prove that both give the same infinity category.

Encoding. C is a model category whose factorizations into a cofibration followed by a trivial
fibration can be chosen functorially (for example pointed simplicial sets), S and O are adjoint
endofunctors (suspension and loops), and O sends trivial fibrations to weak equivalences.
A prespectrum is a sequence of objects X n with maps S (X n) to X (n + 1). OmegaSp is the full
subcategory of levelwise fibrant prespectra whose adjoint structure maps are weak equivalences;
CofOmegaSp adds that X 0 is cofibrant and that all structure maps are cofibrations. Weak
equivalences are levelwise (these are the stable equivalences between Omega spectra; this standard
fact is quoted, not formalized).

Proved scope. There is a functor Q from OmegaSp to CofOmegaSp and natural maps from Q X to X, over
OmegaSp and also over CofOmegaSp, which are levelwise trivial fibrations. Consequently, for every
small category J, the inclusion of J shaped diagrams of cofibrant Omega spectra into J shaped
diagrams of Omega spectra becomes an equivalence after inverting the objectwise weak equivalences.
For J a point these are the homotopy categories; for all J at once this is the equivalence of the
associated homotopy coherent diagram categories, which is much stronger than an equivalence of
homotopy categories.

Caveats. The infinity categories themselves (simplicial localization, stabilization in the sense
of Lurie) are not formalized, and neither is the comparison of strict prespectra of Kan complexes
with the limit of the tower of loop functors.
-/

namespace OMA.S_mo_474918

open CategoryTheory HomotopicalAlgebra

variable {C : Type 1} [Category.{0} C]

/-- Sequential prespectra for the suspension functor S. -/
structure PreSp (S : C ⥤ C) where
  X : ℕ → C
  str : ∀ n, S.obj (X n) ⟶ X (n + 1)

/-- Maps of prespectra commute strictly with the structure maps. -/
structure PreSpHom {S : C ⥤ C} (X Y : PreSp S) where
  f : ∀ n, X.X n ⟶ Y.X n
  comm : ∀ n, S.map (f n) ≫ Y.str n = X.str n ≫ f (n + 1)

instance (S : C ⥤ C) : Category (PreSp S) where
  Hom X Y := PreSpHom X Y
  id X := { f := fun n => 𝟙 _, comm := by simp }
  comp a b := { f := fun n => a.f n ≫ b.f n, comm := fun n => by rw [S.map_comp, Category.assoc, b.comm, ← Category.assoc, a.comm, Category.assoc] }
  id_comp a := (PreSpHom.mk.injEq _ _ _ _).mpr (funext fun _ => Category.id_comp _)
  comp_id a := (PreSpHom.mk.injEq _ _ _ _).mpr (funext fun _ => Category.comp_id _)
  assoc a b c := (PreSpHom.mk.injEq _ _ _ _).mpr (funext fun _ => Category.assoc _ _ _)

/-- The class of maps of prespectra which levelwise belong to a given class. -/
def levelwise {S : C ⥤ C} (W : MorphismProperty C) : MorphismProperty (PreSp S) :=
  fun _ _ a => ∀ n, W (PreSpHom.f a n)

variable [ModelCategory C]

/-- Omega spectra: levelwise fibrant, with adjoint structure maps weak equivalences. -/
def IsOmega {S O : C ⥤ C} (adj : S ⊣ O) : ObjectProperty (PreSp S) := fun X =>
  (∀ n, IsFibrant (X.X n)) ∧
    ∀ n, weakEquivalences C (adj.homEquiv _ _ (X.str n))

/-- Omega spectra which are moreover cofibrant. -/
def IsCofOmega {S O : C ⥤ C} (adj : S ⊣ O) : ObjectProperty (PreSp S) := fun X =>
  IsOmega adj X ∧ IsCofibrant (X.X 0) ∧ ∀ n, cofibrations C (X.str n)

abbrev OmegaSp {S O : C ⥤ C} (adj : S ⊣ O) := (IsOmega adj).FullSubcategory

abbrev CofOmegaSp {S O : C ⥤ C} (adj : S ⊣ O) := (IsCofOmega adj).FullSubcategory

/-- Forget cofibrancy. -/
def incl {S O : C ⥤ C} (adj : S ⊣ O) : CofOmegaSp adj ⥤ OmegaSp adj :=
  ObjectProperty.ιOfLE (fun _ h => h.1)

/-- Levelwise weak equivalences of Omega spectra. -/
def WO {S O : C ⥤ C} (adj : S ⊣ O) : MorphismProperty (OmegaSp adj) :=
  (levelwise (weakEquivalences C)).inverseImage (IsOmega adj).ι

/-- Levelwise weak equivalences of cofibrant Omega spectra. -/
def WC {S O : C ⥤ C} (adj : S ⊣ O) : MorphismProperty (CofOmegaSp adj) :=
  (levelwise (weakEquivalences C)).inverseImage (IsCofOmega adj).ι

theorem main : ∀ (C : Type 1) [Category.{0} C] [ModelCategory C]
    [MorphismProperty.HasFunctorialFactorization (cofibrations C) (trivialFibrations C)]
    (S O : C ⥤ C) (adj : S ⊣ O),
    (∀ (X Y : C) (p : X ⟶ Y), trivialFibrations C p → weakEquivalences C (O.map p)) →
    (∃ (Q : OmegaSp adj ⥤ CofOmegaSp adj) (q : Q ⋙ incl adj ⟶ 𝟭 _) (q' : incl adj ⋙ Q ⟶ 𝟭 _),
      (∀ X, levelwise (trivialFibrations C) ((IsOmega adj).ι.map (q.app X))) ∧
      (∀ X, levelwise (trivialFibrations C) ((IsCofOmega adj).ι.map (q'.app X)))) ∧
    ∀ (J : Type) [Category.{0} J],
      ∃ e : ((WC adj).functorCategory J).Localization ≌ ((WO adj).functorCategory J).Localization,
        Nonempty (((WC adj).functorCategory J).Q ⋙ e.functor ≅
          (Functor.whiskeringRight J _ _).obj (incl adj) ⋙ ((WO adj).functorCategory J).Q) := by
  sorry

end OMA.S_mo_474918
