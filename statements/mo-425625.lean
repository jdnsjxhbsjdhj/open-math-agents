import Mathlib

/-!
# Right-Transferred Model Structures, Left Quillen Property, and Cofibrant Forgetful Criterion

Source: https://mathoverflow.net/questions/425625

In MathOverflow question 425625, the author considers a monoidal model category
`M` and an operad `O` whose algebra category `Alg` inherits a right-transferred
model structure along the free–forgetful adjunction `F ⊣ U` (where `f` is a weak
equivalence or fibration in `Alg` iff `U(f)` is one in `M`), and asks when
property `(*)` holds: every cofibrant `O`-algebra forgets to a cofibrant object
in `M`.

This statement formalizes the exact model-categorical core for any adjunction
`F ⊣ U : M ⇄ Alg` with a right-transferred model structure:
1. **Retract-argument lifting characterization**: in any Quillen model category
   (two-out-of-three, retract closure, lifting, factorizations), `l` is a
   cofibration iff `l ⋔ r` for every acyclic fibration `r`, and `l` is an
   acyclic cofibration iff `l ⋔ r` for every fibration `r`.
2. **Adjoint lifting equivalence**: for any adjunction `F ⊣ U`, `F(l) ⋔ r ↔
   l ⋔ U(r)`.
3. **Left Quillen property**: when `(W_A, Cof_A, Fib_A)` is right-transferred
   from `(W_M, Cof_M, Fib_M)` along `F ⊣ U`, `F` automatically preserves both
   cofibrations and acyclic cofibrations.
4. **Property `(*)` necessary & sufficient criteria**:
   - Necessary condition (initial-algebra / Lewis obstruction): if `(*)` holds,
     then `U(init_Alg)` is cofibrant in `M` (for `Com`-algebras, `U(init_Com)`
     is the monoidal unit `I`).
   - Sufficient condition: if `U(init_Alg)` is cofibrant in `M` and `U` maps
     every cofibration out of an object `A` with cofibrant `U(A)` to a
     cofibration in `M`, then `(*)` holds.

What is not stated: the operadic pushout filtration for symmetric/orthogonal
spectra and the open Problems 6.2.8–6.2.10 of White–Yau for positive flat model
structures.

Credit: @yhay81
-/

namespace OMA.S_mo_425625

open CategoryTheory

universe u v

/-- Left lifting property `l ⋔ r` in a category `C`. -/
def LLP {C : Type u} [Category.{v} C] {A B X Y : C} (l : A ⟶ B) (r : X ⟶ Y) : Prop :=
  ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ r = l ≫ v → ∃ h : B ⟶ X, l ≫ h = u ∧ h ≫ r = v

/-- Morphism `f` is a retract of `g` in the arrow category of `C`. -/
def IsRetract {C : Type u} [Category.{v} C] {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B') : Prop :=
  ∃ (iA : A ⟶ A') (rA : A' ⟶ A) (iB : B ⟶ B') (rB : B' ⟶ B),
    iA ≫ rA = 𝟙 A ∧ iB ≫ rB = 𝟙 B ∧ iA ≫ g = f ≫ iB ∧ rA ≫ f = g ≫ rB

/-- Predicate asserting that `(W, Cof, Fib)` satisfies the Quillen model axioms. -/
structure IsModelStructure {C : Type u} [Category.{v} C]
    (W Cof Fib : ∀ {X Y : C}, (X ⟶ Y) → Prop) : Prop where
  two_of_three_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W f → W g → W (f ≫ g)
  two_of_three_left : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W f → W (f ≫ g) → W g
  two_of_three_right : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W g → W (f ≫ g) → W f
  retract_W : ∀ {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}, IsRetract f g → W g → W f
  retract_Cof : ∀ {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}, IsRetract f g → Cof g → Cof f
  retract_Fib : ∀ {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}, IsRetract f g → Fib g → Fib f
  lift_cof_acfib : ∀ {A B X Y : C} (l : A ⟶ B) (r : X ⟶ Y), Cof l → W r → Fib r → LLP l r
  lift_accof_fib : ∀ {A B X Y : C} (l : A ⟶ B) (r : X ⟶ Y), W l → Cof l → Fib r → LLP l r
  factor_cof_acfib : ∀ {X Y : C} (f : X ⟶ Y), ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧ Cof i ∧ W p ∧ Fib p
  factor_accof_fib : ∀ {X Y : C} (f : X ⟶ Y), ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧ W i ∧ Cof i ∧ Fib p

/-- An object `X` is cofibrant relative to an initial object `init`. -/
def IsCofibrant {C : Type u} [Category.{v} C] (init : C)
    (Cof : ∀ {X Y : C}, (X ⟶ Y) → Prop) (X : C) : Prop :=
  ∃ i : init ⟶ X, Cof i

/-- Predicate asserting `(W_A, Cof_A, Fib_A)` is right-transferred along `U`. -/
def IsRightTransferred {M Alg : Type u} [Category.{v} M] [Category.{v} Alg]
    (U : Alg ⥤ M)
    (W_M Fib_M : ∀ {X Y : M}, (X ⟶ Y) → Prop)
    (W_A Fib_A : ∀ {X Y : Alg}, (X ⟶ Y) → Prop) : Prop :=
  (∀ {X Y : Alg} (f : X ⟶ Y), W_A f ↔ W_M (U.map f)) ∧
  (∀ {X Y : Alg} (f : X ⟶ Y), Fib_A f ↔ Fib_M (U.map f))

theorem main : (∀ {C : Type u} [Category.{v} C] (W Cof Fib : ∀ {X Y : C}, (X ⟶ Y) → Prop), IsModelStructure W Cof Fib → (∀ {A B : C} (l : A ⟶ B), Cof l ↔ ∀ {X Y : C} (r : X ⟶ Y), W r → Fib r → LLP l r) ∧ (∀ {A B : C} (l : A ⟶ B), (W l ∧ Cof l) ↔ ∀ {X Y : C} (r : X ⟶ Y), Fib r → LLP l r)) ∧ (∀ {M Alg : Type u} [Category.{v} M] [Category.{v} Alg] (F : M ⥤ Alg) (U : Alg ⥤ M) (_ : F ⊣ U) {A B : M} {X Y : Alg} (l : A ⟶ B) (r : X ⟶ Y), LLP (F.map l) r ↔ LLP l (U.map r)) ∧ (∀ {M Alg : Type u} [Category.{v} M] [Category.{v} Alg] (F : M ⥤ Alg) (U : Alg ⥤ M) (_ : F ⊣ U) (W_M Cof_M Fib_M : ∀ {X Y : M}, (X ⟶ Y) → Prop) (W_A Cof_A Fib_A : ∀ {X Y : Alg}, (X ⟶ Y) → Prop), IsModelStructure W_M Cof_M Fib_M → IsModelStructure W_A Cof_A Fib_A → IsRightTransferred U W_M Fib_M W_A Fib_A → (∀ {A B : M} (l : A ⟶ B), Cof_M l → Cof_A (F.map l)) ∧ (∀ {A B : M} (l : A ⟶ B), W_M l → Cof_M l → W_A (F.map l) ∧ Cof_A (F.map l))) ∧ (∀ {M Alg : Type u} [Category.{v} M] [Category.{v} Alg] (U : Alg ⥤ M) (initM : M) (initA : Alg) (Cof_M : ∀ {X Y : M}, (X ⟶ Y) → Prop) (Cof_A : ∀ {X Y : Alg}, (X ⟶ Y) → Prop), Cof_A (𝟙 initA) → ((∀ A : Alg, IsCofibrant initA Cof_A A → IsCofibrant initM Cof_M (U.obj A)) → IsCofibrant initM Cof_M (U.obj initA)) ∧ (IsCofibrant initM Cof_M (U.obj initA) → (∀ {X Y : Alg} (f : X ⟶ Y), IsCofibrant initM Cof_M (U.obj X) → Cof_A f → Cof_M (U.map f)) → (∀ {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z), Cof_M f → Cof_M g → Cof_M (f ≫ g)) → ∀ A : Alg, IsCofibrant initA Cof_A A → IsCofibrant initM Cof_M (U.obj A))) := by sorry

end OMA.S_mo_425625
