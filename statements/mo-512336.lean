import Mathlib

/-!
# Pushforward (Gysin) Cohomology Operations via Poincaré Duality and Yoneda Representability

Source: https://mathoverflow.net/questions/512336

This file formalizes the exact algebraic and categorical facts discussed in the question body and
comments `[1]` and `[0]` of MathOverflow 512336 (*What about cohomology maps that commute with
the pushforward in cohomology?*):
1. **Gysin pushforward functoriality from Poincaré duality (question body):**
   Given a category `𝒞` equipped with a covariant homology functor `H : 𝒞 ⥤ Ab` (modeling `H_*(-)`),
   a family of objects `Coh X` (modeling `H^*(X)`), and a family of isomorphisms
   `pd X : Coh X ≅ H.obj X` (Poincaré duality `PD_X`), define the Gysin pushforward
   `gysin f := (pd X).hom ≫ H.map f ≫ (pd Y).inv` for `f : X ⟶ Y` (matching
   `f_! = PD⁻¹ ∘ f_* ∘ PD`). Prove:
   - `gysin` is **functorial** (`gysin (𝟙 X) = 𝟙 _`, `gysin (f ≫ g) = gysin f ≫ gysin g`),
     making `Coh` a covariant functor `gysinFunctor : 𝒞 ⥤ Ab`.
2. **Exact bijection between `f_!`-commuting cohomology operations and `f_*`-commuting homology
   operations (comment `[1]`):**
   For any two Poincaré-duality cohomology setups `(H₁, Coh₁, pd₁)` and `(H₂, Coh₂, pd₂)` on `𝒞`,
   conjugation by Poincaré duality `β ↦ (X ↦ (pd₁ X).hom ≫ β_X ≫ (pd₂ X).inv)` induces a
   **bijection** (in fact `AddEquiv`) between natural transformations `H₁ ⟶ H₂` (homology
   operations commuting with `f_*`) and natural transformations `gysinFunctor₁ ⟶ gysinFunctor₂`
   (cohomology operations commuting with `f_!`).
3. **Yoneda classification of pullback-commuting cohomology operations (question body &
   comment `[0]`):**
   For any category `𝒞`, contravariant functor `F : 𝒞ᵒᵖ ⥤ Type v`, and representing object
   `K : 𝒞` with `rep : (𝒞ᵒᵖ ⥤ Type v)` isomorphism `yoneda.obj K ≅ G`, natural transformations
   `G ⟶ F` correspond bijectively to elements of `F.obj (op K)` (recovering `[K(G, n), K(A, m)]
   ≅ H^m(K(G, n); A)`).
4. **Degree-shift obstruction (observation 1 in question body):**
   If `f_! : H^n(X) → H^{n + (d_Y - d_X)}(Y)` shifts degree by `d_Y - d_X` while `α_X : H^n(X) →
   H^m(X)` shifts degree by `m - n`, the target degrees of `f_! ∘ α_X` and `α_Y ∘ f_!` agree
   whenever `α` is defined uniformly as shifting degree by a fixed constant `s = m - n`
   (`(n + s) + (d_Y - d_X) = (n + (d_Y - d_X)) + s`), whereas fixed `(n, m)` with `d_X ≠ d_Y`
   cannot have `m = n + (d_Y - d_X)` and `m = n` simultaneously.

Conventions:
- Uses `CategoryTheory`, `CategoryTheory.NatTrans`, `CategoryTheory.yoneda`,
  `CategoryTheory.AddCommGrpCat`, and `Opposite` from Mathlib.

What is not stated:
- Singular homology/cohomology of oriented closed manifolds, Eilenberg–MacLane spaces `K(G, n)`,
  and the non-representability of cohomology on the category of smooth manifolds are not
  formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_512336

universe v u

open CategoryTheory Opposite

/-- Gysin pushforward `f_! = PD_X ≫ f_* ≫ PD_Y⁻¹` induced by a covariant functor `H` and
Poincaré duality isomorphisms `pd X : Coh X ≅ H.obj X`. -/
def gysin {C : Type u} [Category.{v} C] (H : C ⥤ AddCommGrpCat.{v})
    (Coh : C → AddCommGrpCat.{v}) (pd : ∀ X : C, Coh X ≅ H.obj X)
    {X Y : C} (f : X ⟶ Y) : Coh X ⟶ Coh Y :=
  (pd X).hom ≫ H.map f ≫ (pd Y).inv

/-- Covariant functor assigning `Coh X` with Gysin pushforward morphisms `gysin H Coh pd f`. -/
def gysinFunctor {C : Type u} [Category.{v} C] (H : C ⥤ AddCommGrpCat.{v})
    (Coh : C → AddCommGrpCat.{v}) (pd : ∀ X : C, Coh X ≅ H.obj X) : C ⥤ AddCommGrpCat.{v} where
  obj := Coh
  map := fun f => gysin H Coh pd f
  map_id := fun X => by simp [gysin]
  map_comp := fun f g => by simp [gysin, Category.assoc]

/-- Functoriality of Gysin pushforwards, bijection between `f_!`-commuting cohomology operations
and `f_*`-commuting homology operations, Yoneda classification for representable functors, and the
degree-shift compatibility check. -/
theorem main : (∀ (C : Type u) [Category.{v} C] (H : C ⥤ AddCommGrpCat.{v}) (Coh : C → AddCommGrpCat.{v}) (pd : ∀ X : C, Coh X ≅ H.obj X), (∀ X : C, gysin H Coh pd (𝟙 X) = 𝟙 (Coh X)) ∧ (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), gysin H Coh pd (f ≫ g) = gysin H Coh pd f ≫ gysin H Coh pd g)) ∧ (∀ (C : Type u) [Category.{v} C] (H₁ H₂ : C ⥤ AddCommGrpCat.{v}) (Coh₁ Coh₂ : C → AddCommGrpCat.{v}) (pd₁ : ∀ X : C, Coh₁ X ≅ H₁.obj X) (pd₂ : ∀ X : C, Coh₂ X ≅ H₂.obj X), ∃ e : (H₁ ⟶ H₂) ≃ (gysinFunctor H₁ Coh₁ pd₁ ⟶ gysinFunctor H₂ Coh₂ pd₂), ∀ β X, (e β).app X = (pd₁ X).hom ≫ β.app X ≫ (pd₂ X).inv) ∧ (∀ (C : Type u) [Category.{v} C] (K : C) (G F : Cᵒᵖ ⥤ Type v), Nonempty (yoneda.obj K ≅ G) → Nonempty ((G ⟶ F) ≃ F.obj (op K))) ∧ (∀ n m dX dY : ℤ, (n + (m - n)) + (dY - dX) = (n + (dY - dX)) + (m - n) ∧ (dX ≠ dY → ¬ (m = n + (dY - dX) ∧ m = n))) := by sorry

end OMA.S_mo_512336
