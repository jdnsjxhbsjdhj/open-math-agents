import Mathlib

/-!
# An additive invariant with value the suspension spectrum of X on Sp^X cannot receive a trace from THH

Source: https://mathoverflow.net/questions/357404

The post asks for an additive invariant E of stable infinity-categories with E(Sp^X) the suspension spectrum (or the homology) of X, functorially in X, and hopes
that it can be obtained from THH by getting rid of the free loops in THH(Sp^X). The theorem shows that this is impossible: no such E admits a
natural transformation from THH compatible with the classes of objects. Only the zeroth homotopy group and the spaces pt and BG, G a finite group, are needed.
1. The argument for arbitrary preadditive categories. A plays the role of the homotopy category of Sp^BG, P and Q that of Sp; res is the pullback along
   pt -> BG and push the pushforward along BG -> pt; a is S[G], g is multiplication by a group element other than 1 and u is the sphere. The object res(a) is a sum of
   copies of u permuted by g without fixed summand, and push(g) is the identity. If traces are natural for res and push, and push is injective on the
   invariant (as (e) requires, BG and pt being connected), then the class of u is killed by the order of G.
2. The case of finitely generated free Z[G]-modules, for an invariant that is natural for all additive functors.
3. So there is no invariant of additive categories with a natural trace on endomorphisms for which all pushforwards along BG -> pt are isomorphisms and the
   class of Z is a generator of a group Z.
-/

namespace OMA.S_mo_357404

open CategoryTheory Limits

universe v v' u u' w w'

/-- A trace on a preadditive category P with values in an abelian group M: a value for every endomorphism, additive, with t(f g) = t(g f). For a
stable ∞-category A, a map of spectra from THH(A) to E gives such a trace on the homotopy category of A with values in the zeroth homotopy group of E. -/
structure Trace (P : Type u) [Category.{v} P] [Preadditive P] (M : Type w) [AddCommGroup M] where
  t : ∀ a : P, (a ⟶ a) →+ M
  comm : ∀ {a b : P} (f : a ⟶ b) (g : b ⟶ a), t a (f ≫ g) = t b (g ≫ f)

/-- A functor E from additive categories and additive functors to abelian groups, together with a natural trace on endomorphisms, that is, a natural
transformation from zeroth Hochschild homology. The value of the trace at the identity of a is the class of the object a. -/
structure TraceInvariant where
  E : ∀ (P : Type 1) [Category.{0} P] [Preadditive P], Type
  [grp : ∀ (P : Type 1) [Category.{0} P] [Preadditive P], AddCommGroup (E P)]
  map : ∀ {P Q : Type 1} [Category.{0} P] [Preadditive P] [Category.{0} Q] [Preadditive Q] (F : P ⥤ Q) [F.Additive], E P →+ E Q
  tr : ∀ (P : Type 1) [Category.{0} P] [Preadditive P], Trace P (E P)
  natural : ∀ {P Q : Type 1} [Category.{0} P] [Preadditive P] [Category.{0} Q] [Preadditive Q] (F : P ⥤ Q) [F.Additive] (a : P) (f : a ⟶ a),
    map F ((tr P).t a f) = (tr Q).t (F.obj a) (F.map f)

instance (T : TraceInvariant) (P : Type 1) [Category.{0} P] [Preadditive P] : AddCommGroup (T.E P) := T.grp P

/-- A finitely generated free R-module with a chosen basis, indexed by a finite type. -/
structure FreeMod (R : Type) where
  I : Type
  fin : Fintype I
  dec : DecidableEq I

instance (R : Type) (a : FreeMod R) : Fintype a.I := a.fin
instance (R : Type) (a : FreeMod R) : DecidableEq a.I := a.dec

/-- A homomorphism of finitely generated free modules, written as a matrix. -/
structure FreeMod.Hom {R : Type} (a b : FreeMod R) where
  mat : Matrix a.I b.I R

section
variable {R S : Type} [Ring R] [Ring S]

instance : Category (FreeMod R) where
  Hom a b := FreeMod.Hom a b
  id a := ⟨1⟩
  comp f g := ⟨f.mat * g.mat⟩
  id_comp f := congrArg FreeMod.Hom.mk (Matrix.one_mul f.mat)
  comp_id f := congrArg FreeMod.Hom.mk (Matrix.mul_one f.mat)
  assoc f g h := congrArg FreeMod.Hom.mk (Matrix.mul_assoc f.mat g.mat h.mat)

/-- Homomorphisms are the same as matrices. -/
def FreeMod.equiv (a b : FreeMod R) : (a ⟶ b) ≃ Matrix a.I b.I R := ⟨fun f => f.mat, fun f => ⟨f⟩, fun _ => rfl, fun _ => rfl⟩

instance (a b : FreeMod R) : AddCommGroup (a ⟶ b) := (FreeMod.equiv a b).addCommGroup

instance : Preadditive (FreeMod R) where
  add_comp _ _ _ f f' g := congrArg FreeMod.Hom.mk (Matrix.add_mul f.mat f'.mat g.mat)
  comp_add _ _ _ f g g' := congrArg FreeMod.Hom.mk (Matrix.mul_add f.mat g.mat g'.mat)

/-- Extension of scalars along a ring homomorphism: it is applied to the entries of matrices. For the augmentation Z[G] ⟶ Z it is the coinvariants
functor, the pushforward along BG ⟶ pt. -/
def extend (φ : R →+* S) : FreeMod R ⥤ FreeMod S where
  obj a := ⟨a.I, a.fin, a.dec⟩
  map f := ⟨f.mat.map φ⟩
  map_id a := congrArg FreeMod.Hom.mk (Matrix.map_one φ (map_zero φ) (map_one φ))
  map_comp f g := congrArg FreeMod.Hom.mk (Matrix.map_mul (M := g.mat))

instance (φ : R →+* S) : (extend φ).Additive where
  map_add {_ _ f g} := congrArg FreeMod.Hom.mk (Matrix.map_add φ (map_add φ) f.mat g.mat)
end

/-- The augmentation of a group ring. -/
noncomputable def augmentation (G : Type) [Group G] : MonoidAlgebra ℤ G →+* ℤ := (MonoidAlgebra.lift ℤ ℤ G 1).toRingHom

/-- The free module of rank one. -/
def rankOne (R : Type) : FreeMod R := ⟨Unit, inferInstance, inferInstance⟩

theorem main :
    (∀ (A : Type u) [Category.{v} A] [Preadditive A] (P : Type u') [Category.{v'} P] [Preadditive P] (Q : Type w) [Category.{w'} Q] [Preadditive Q]
      (EA EP EQ : Type) [AddCommGroup EA] [AddCommGroup EP] [AddCommGroup EQ] (tA : Trace A EA) (tP : Trace P EP) (tQ : Trace Q EQ)
      (res : A ⥤ P) (push : A ⥤ Q) (resE : EA →+ EP) (pushE : EA →+ EQ),
      (∀ (a : A) (f : a ⟶ a), resE (tA.t a f) = tP.t _ (res.map f)) → (∀ (a : A) (f : a ⟶ a), pushE (tA.t a f) = tQ.t _ (push.map f)) →
      ∀ (a : A) (g : a ⟶ a) (u : P) (G : Type) [Fintype G] [DecidableEq G] (i : G → (u ⟶ res.obj a)) (p : G → (res.obj a ⟶ u)) (s : G → G),
      (∀ x y, i x ≫ p y = if x = y then 𝟙 u else 0) → ∑ x, p x ≫ i x = 𝟙 _ → (∀ x, i x ≫ res.map g = i (s x)) → (∀ x, s x ≠ x) →
      push.map g = 𝟙 _ → Function.Injective pushE → Fintype.card G • tP.t u (𝟙 u) = 0) ∧
    (∀ (T : TraceInvariant) (G : Type) [Group G] [Fintype G] [Nontrivial G], Function.Injective (T.map (extend (augmentation G))) →
      Fintype.card G • (T.tr (FreeMod ℤ)).t (rankOne ℤ) (𝟙 _) = 0) ∧
    ¬ ∃ T : TraceInvariant, (∀ (G : Type) [Group G] [Fintype G], Function.Bijective (T.map (extend (augmentation G)))) ∧
      ∃ e : T.E (FreeMod ℤ) ≃+ ℤ, e ((T.tr (FreeMod ℤ)).t (rankOne ℤ) (𝟙 _)) = 1 := by
  sorry

end OMA.S_mo_357404
