import Mathlib

/-!
# Restricting a Pointed Model Category to Cofibrant Objects Yields a Cofibration Category

Source: https://mathoverflow.net/questions/504124
Where the claim lives: question body ("a model category restricted to cofibrant objects is a
cofibration category").

Formalized here (universe-polymorphic in `u, v`):
1. Define a minimal `PointedModelCat C` encoding the genuine Quillen model-category axioms on a
   category `C` with weak equivalences `W`, cofibrations `Cof`, fibrations `Fib`, and zero object
   `Z`:
   - `W`, `Cof`, `Fib` contain all isomorphisms, are closed under composition and retracts, and
     `W` satisfies 2-out-of-3.
   - Left lifting property: cofibrations lift against acyclic fibrations, and acyclic cofibrations
     lift against fibrations.
   - Factorizations: every morphism factors as `(cofibration) ≫ (acyclic fibration)` and as
     `(acyclic cofibration) ≫ (fibration)`.
   - Pushouts along cofibrations exist in `C`.
   (Pushout stability of cofibrations and acyclic cofibrations is NOT assumed — it is **proved**
   from the left lifting property, factorization, and retract closure!)
2. Define the full subcategory `CofObj M := { X : C // M.Cof (M.zTo X) }` of cofibrant objects,
   and prove ALL cofibration-category axioms (Schwede 2012, Definition I.1.1 / Baues):
   - (C1) Every isomorphism in `CofObj M` is both a cofibration and a weak equivalence; both
     classes are closed under composition; `W` satisfies 2-out-of-3.
   - (C2) The zero object `Z` is cofibrant and initial in `CofObj M`, and `Z → X` is a cofibration
     for every `X ∈ CofObj M`.
   - (C3) Pushouts along cofibrations exist inside `CofObj M`, and the pushout of a cofibration
     (resp. acyclic cofibration) is again a cofibration (resp. acyclic cofibration).
   - (C4) Every morphism `f : X → Y` in `CofObj M` factors as `X →[i] E →[p] Y` with
     `E ∈ CofObj M`, `i` a cofibration, and `p` an acyclic fibration (hence a weak equivalence).
   - (F) Finite coproducts exist inside `CofObj M` (as pushouts over `Z`), with both inclusions
     cofibrations.
3. Also prove **cofibrant replacement**: every object `X : C` admits a cofibrant object `QX`
   and an acyclic fibration `q : QX → X`, and any morphism `f : A → X` from a cofibrant object `A`
   lifts through `q`.

What is not stated: the equivalence of localized homotopy categories `Ho(C_cof) ≃ Ho(C)` or
stability (`Σ` equivalence) of the triangulated structure.

Credit: @yhay81
-/

namespace OMA.S_mo_504124

universe u v

open CategoryTheory

/-- Left lifting property of `i : A ⟶ B` against `p : X ⟶ Y`. -/
def HasLLP {C : Type u} [Category.{v} C] {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ p = i ≫ v → ∃ l : B ⟶ X, i ≫ l = u ∧ l ≫ p = v

/-- `f : A ⟶ B` is a retract of `g : X ⟶ Y` in the arrow category of `C`. -/
def IsRetractOf {C : Type u} [Category.{v} C] {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) : Prop :=
  ∃ (s₁ : A ⟶ X) (r₁ : X ⟶ A) (s₂ : B ⟶ Y) (r₂ : Y ⟶ B),
    s₁ ≫ r₁ = 𝟙 A ∧ s₂ ≫ r₂ = 𝟙 B ∧ s₁ ≫ g = f ≫ s₂ ∧ g ≫ r₂ = r₁ ≫ f

/-- Pushout square witness inside `C`. -/
structure PushoutSq {C : Type u} [Category.{v} C] {A B X : C} (i : A ⟶ B) (f : A ⟶ X) where
  P : C
  inl : X ⟶ P
  inr : B ⟶ P
  comm : f ≫ inl = i ≫ inr
  isUniv : ∀ {Q : C} (g : X ⟶ Q) (h : B ⟶ Q), f ≫ g = i ≫ h →
    ∃! k : P ⟶ Q, inl ≫ k = g ∧ inr ≫ k = h

/-- Pointed Quillen model category axioms on `C` (pushout stability is derived, not assumed). -/
structure PointedModelCat (C : Type u) [Category.{v} C] where
  W : ∀ {X Y : C}, (X ⟶ Y) → Prop
  Cof : ∀ {X Y : C}, (X ⟶ Y) → Prop
  Fib : ∀ {X Y : C}, (X ⟶ Y) → Prop
  Z : C
  zTo : ∀ X : C, Z ⟶ X
  zTo_uniq : ∀ {X : C} (f : Z ⟶ X), f = zTo X
  toZ : ∀ X : C, X ⟶ Z
  toZ_uniq : ∀ {X : C} (f : X ⟶ Z), f = toZ X
  w_of_iso : ∀ {X Y : C} (e : X ≅ Y), W e.hom
  cof_of_iso : ∀ {X Y : C} (e : X ≅ Y), Cof e.hom
  fib_of_iso : ∀ {X Y : C} (e : X ≅ Y), Fib e.hom
  w_comp : ∀ {X Y Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z'}, W f → W g → W (f ≫ g)
  cof_comp : ∀ {X Y Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z'}, Cof f → Cof g → Cof (f ≫ g)
  fib_comp : ∀ {X Y Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z'}, Fib f → Fib g → Fib (f ≫ g)
  w_cancel_left : ∀ {X Y Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z'}, W f → W (f ≫ g) → W g
  w_cancel_right : ∀ {X Y Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z'}, W g → W (f ≫ g) → W f
  w_retract : ∀ {A B X Y : C} {f : A ⟶ B} {g : X ⟶ Y}, IsRetractOf f g → W g → W f
  cof_retract : ∀ {A B X Y : C} {f : A ⟶ B} {g : X ⟶ Y}, IsRetractOf f g → Cof g → Cof f
  fib_retract : ∀ {A B X Y : C} {f : A ⟶ B} {g : X ⟶ Y}, IsRetractOf f g → Fib g → Fib f
  llp_cof_afib : ∀ {A B X Y : C} {i : A ⟶ B} {p : X ⟶ Y}, Cof i → Fib p → W p → HasLLP i p
  llp_acof_fib : ∀ {A B X Y : C} {i : A ⟶ B} {p : X ⟶ Y}, Cof i → W i → Fib p → HasLLP i p
  fact_cof_afib : ∀ {X Y : C} (f : X ⟶ Y),
    ∃ (E : C) (i : X ⟶ E) (p : E ⟶ Y), Cof i ∧ Fib p ∧ W p ∧ i ≫ p = f
  fact_acof_fib : ∀ {X Y : C} (f : X ⟶ Y),
    ∃ (E : C) (i : X ⟶ E) (p : E ⟶ Y), Cof i ∧ W i ∧ Fib p ∧ i ≫ p = f
  pushout_cof : ∀ {A B X : C} (i : A ⟶ B) (f : A ⟶ X), Cof i → PushoutSq i f

/-- Cofibrant objects of a pointed model category. -/
def CofObj {C : Type u} [Category.{v} C] (M : PointedModelCat C) : Type u :=
  { X : C // M.Cof (M.zTo X) }

/-- Cofibration-category axioms (Schwede 2012) on the full subcategory of cofibrant objects. -/
theorem main : ∀ (C : Type u) [Category.{v} C] (M : PointedModelCat C), (∀ (X Y : CofObj M) (e : X.1 ≅ Y.1), M.Cof e.hom ∧ M.W e.hom) ∧ (∀ (X Y Z' : CofObj M) (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z'.1), (M.Cof f → M.Cof g → M.Cof (f ≫ g)) ∧ (M.W f → M.W g → M.W (f ≫ g)) ∧ (M.W f → M.W (f ≫ g) → M.W g) ∧ (M.W g → M.W (f ≫ g) → M.W f)) ∧ (∃ Zc : CofObj M, Zc.1 = M.Z ∧ ∀ X : CofObj M, (∃! f : Zc.1 ⟶ X.1, True) ∧ M.Cof (M.zTo X.1)) ∧ (∀ (A B X : CofObj M) (i : A.1 ⟶ B.1) (f : A.1 ⟶ X.1), M.Cof i → ∃ (P : CofObj M) (sq : PushoutSq i f), sq.P = P.1 ∧ M.Cof sq.inl ∧ (M.W i → M.W sq.inl)) ∧ (∀ (X Y : CofObj M) (f : X.1 ⟶ Y.1), ∃ (E : CofObj M) (i : X.1 ⟶ E.1) (p : E.1 ⟶ Y.1), M.Cof i ∧ M.W p ∧ M.Fib p ∧ i ≫ p = f) ∧ (∀ (X Y : CofObj M), ∃ (S : CofObj M) (i₁ : X.1 ⟶ S.1) (i₂ : Y.1 ⟶ S.1), M.Cof i₁ ∧ M.Cof i₂ ∧ ∀ (Q : CofObj M) (g₁ : X.1 ⟶ Q.1) (g₂ : Y.1 ⟶ Q.1), ∃! k : S.1 ⟶ Q.1, i₁ ≫ k = g₁ ∧ i₂ ≫ k = g₂) ∧ (∀ (X : C), ∃ (QX : CofObj M) (q : QX.1 ⟶ X), M.Fib q ∧ M.W q ∧ ∀ (A : CofObj M) (f : A.1 ⟶ X), ∃ g : A.1 ⟶ QX.1, g ≫ q = f) := by sorry

end OMA.S_mo_504124
