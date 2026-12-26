import Mathlib

/-!
# Lifting autoequivalences to equivariant categories of a cyclic group

Source: https://mathoverflow.net/questions/431862

A cyclic group of order n acts on a category C (not on a variety), as for D = D^b(X) in the question. Such an
action is an endofunctor φ with a coherent isomorphism τ : φ^n ≅ id, and an equivariant object is an object A
with θ : A ≅ φ A whose n-fold iterate A ⟶ φ^n A becomes the identity under τ.

main compares, for k algebraically closed with n nonzero in k, equivalences e : C ≌ C' with equivalences of the
equivariant categories, when the natural automorphisms of the identity functor of C' are scalars.
(1) If e commutes with the generators, that is φ ⋙ e ≅ e ⋙ φ' for SOME isomorphism, with no coherence assumed,
    then e lifts to an equivalence C^G ≌ C'^G compatible with the forgetful functors.
(2) The isomorphisms φ ⋙ e ≅ e ⋙ φ' that are coherent with τ and τ' form a torsor under the characters of G,
    that is under the n-th roots of unity, so there are exactly n of them.
(3) Each n-th root of unity ζ gives an autoequivalence of C^G over the identity of C, multiplicatively in ζ,
    and it is not isomorphic to the identity for ζ ≠ 1 as soon as one equivariant object has only scalar
    endomorphisms in C.
So with G cyclic the centralizer of φ in Aut(C) lifts to C^G, with ambiguity the dual group of G.
-/

namespace OMA.S_mo_431862

open CategoryTheory

universe w v u

section
variable {C : Type u} [Category.{v} C]

/-- The iterates of an endofunctor. -/
def iter (φ : C ⥤ C) : ℕ → (C ⥤ C)
  | 0 => 𝟭 C
  | m + 1 => iter φ m ⋙ φ

/-- The iterates A ⟶ φ^m A of a map A ⟶ φ A. -/
def iterMap (φ : C ⥤ C) {A : C} (θ : A ⟶ φ.obj A) : ∀ m : ℕ, A ⟶ (iter φ m).obj A
  | 0 => 𝟙 A
  | m + 1 => θ ≫ φ.map (iterMap φ θ m)

/-- The canonical identification of φ (φ^m A) with φ^m (φ A). -/
def iterComm (φ : C ⥤ C) (A : C) : ∀ m : ℕ, φ.obj ((iter φ m).obj A) ⟶ (iter φ m).obj (φ.obj A)
  | 0 => 𝟙 _
  | m + 1 => φ.map (iterComm φ A m)

end

/-- An action of the cyclic group of order n on C. -/
structure CycAction (n : ℕ) (C : Type u) [Category.{v} C] where
  /-- the action of the generator -/
  φ : C ⥤ C
  /-- the n-th power of the generator acts trivially -/
  τ : iter φ n ≅ 𝟭 C
  /-- the two identifications of φ^(n+1) with φ agree -/
  coherent : ∀ A : C, φ.map (τ.hom.app A) = iterComm φ A n ≫ τ.hom.app (φ.obj A)

/-- Equivariant objects. -/
structure Eqv {n : ℕ} {C : Type u} [Category.{v} C] (a : CycAction n C) where
  /-- the underlying object -/
  obj : C
  /-- the linearization -/
  θ : obj ≅ a.φ.obj obj
  /-- the n-fold iterate of the linearization is trivial -/
  cocycle : iterMap a.φ θ.hom n ≫ a.τ.hom.app obj = 𝟙 obj

/-- Equivariant maps. -/
structure Eqv.Hom {n : ℕ} {C : Type u} [Category.{v} C] {a : CycAction n C} (A B : Eqv a) where
  /-- the underlying map -/
  f : A.obj ⟶ B.obj
  /-- compatibility with the linearizations -/
  comm : A.θ.hom ≫ a.φ.map f = f ≫ B.θ.hom

instance {n : ℕ} {C : Type u} [Category.{v} C] (a : CycAction n C) : Category (Eqv a) where
  Hom A B := Eqv.Hom A B
  id A := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.f ≫ g.f, by rw [Functor.map_comp, ← Category.assoc, f.comm, Category.assoc, g.comm,
    Category.assoc]⟩
  id_comp f := by
    obtain ⟨f, h⟩ := f
    change Eqv.Hom.mk _ _ = Eqv.Hom.mk _ _
    congr 1
    exact Category.id_comp f
  comp_id f := by
    obtain ⟨f, h⟩ := f
    change Eqv.Hom.mk _ _ = Eqv.Hom.mk _ _
    congr 1
    exact Category.comp_id f
  assoc f g h := by
    change Eqv.Hom.mk _ _ = Eqv.Hom.mk _ _
    congr 1
    exact Category.assoc _ _ _

/-- The forgetful functor from equivariant objects. -/
def forget {n : ℕ} {C : Type u} [Category.{v} C] (a : CycAction n C) : Eqv a ⥤ C where
  obj A := A.obj
  map f := f.f

section
variable {C C' : Type u} [Category.{v} C] [Category.{v} C'] {n : ℕ}

/-- The iterates F φ^m ⟶ φ'^m F of a transformation F φ ⟶ φ' F. -/
def iterNat {φ : C ⥤ C} {φ' : C' ⥤ C'} {F : C ⥤ C'} (σ : φ ⋙ F ⟶ F ⋙ φ') (A : C) :
    ∀ m : ℕ, F.obj ((iter φ m).obj A) ⟶ (iter φ' m).obj (F.obj A)
  | 0 => 𝟙 _
  | m + 1 => σ.app ((iter φ m).obj A) ≫ φ'.map (iterNat σ A m)

/-- Isomorphisms F φ ≅ φ' F that are coherent with the trivializations of the n-th powers. -/
def Coherent (a : CycAction n C) (a' : CycAction n C') (F : C ⥤ C') (σ : a.φ ⋙ F ≅ F ⋙ a'.φ) : Prop :=
  ∀ A : C, iterNat σ.hom A n ≫ a'.τ.hom.app (F.obj A) = F.map (a.τ.hom.app A)
end

theorem main : ∀ (k : Type w) [Field k] [IsAlgClosed k] (n : ℕ), (n : k) ≠ 0 →
    ∀ (C C' : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
      [Category.{v} C'] [Preadditive C'] [Linear k C']
      (a : CycAction n C) (a' : CycAction n C') [a.φ.Additive] [a.φ.Linear k]
      [a'.φ.Additive] [a'.φ.Linear k],
    (∃ A : C', (𝟙 A : A ⟶ A) ≠ 0) →
    (∀ α : 𝟭 C' ≅ 𝟭 C', ∃ c : k, ∀ A : C', α.hom.app A = c • 𝟙 A) →
    -- (1) lifting
    (∀ (e : C ≌ C') [e.functor.Additive] [e.functor.Linear k],
      Nonempty (a.φ ⋙ e.functor ≅ e.functor ⋙ a'.φ) →
      ∃ E : Eqv a ≌ Eqv a', Nonempty (E.functor ⋙ forget a' ≅ forget a ⋙ e.functor)) ∧
    -- (2) the coherent isomorphisms are a torsor under the characters
    (∀ (e : C ≌ C') [e.functor.Additive] [e.functor.Linear k],
      Nonempty (a.φ ⋙ e.functor ≅ e.functor ⋙ a'.φ) →
      {σ | Coherent a a' e.functor σ}.ncard = n ∧
      ∀ σ σ', Coherent a a' e.functor σ → Coherent a a' e.functor σ' →
        ∃! ζ : k, ζ ^ n = 1 ∧ ∀ A, σ'.hom.app A = ζ • σ.hom.app A) ∧
    -- (3) twisting by characters
    (∃ T : rootsOfUnity n k → (Eqv a' ≌ Eqv a'),
      (∀ ζ, (T ζ).functor ⋙ forget a' = forget a') ∧
      (∀ ζ ξ, Nonempty ((T ζ).functor ⋙ (T ξ).functor ≅ (T (ζ * ξ)).functor)) ∧
      ((∃ A : Eqv a', (𝟙 A.obj : A.obj ⟶ A.obj) ≠ 0 ∧ ∀ f : A.obj ⟶ A.obj, ∃ c : k, f = c • 𝟙 _) →
        ∀ ζ, Nonempty ((T ζ).functor ≅ 𝟭 _) → ζ = 1)) := by
  sorry

end OMA.S_mo_431862
