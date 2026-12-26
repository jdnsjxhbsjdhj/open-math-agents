import Mathlib

/-!
# Monadic Bar Resolution for Algebras and Modules over an Operad

Source: https://mathoverflow.net/questions/97701

MathOverflow question 97701 asks for a Boardman–Vogt `W`-construction giving
cofibrant resolutions of right or left modules over an operad (by analogy with
Salvatore's cofibrant replacement for algebras over an operad).

Because left and right modules over an operad (as well as algebras over an
operad) are algebras over a monad `T` (the free-module / composition-product
monad), this statement formalizes the exact universal algebraic core behind
cofibrant resolutions of operadic modules and algebras:
1. For any monad `(T, η, μ)` on `Type u` (with explicit functoriality, unit,
   and associativity laws):
   - **Free–forgetful adjunction:** for every `X : Type u` and every `T`-algebra
     `(A, α)`, `freeAlg T X = (T X, μ X)` is a `T`-algebra and
     `(TAlgHom (freeAlg T X) A) ≃ (X → A)` canonically (`f ↦ f ∘ η_X`).
   - **Projectivity (LLP) of free algebras and their retracts:** every free
     `T`-algebra (and every retract of a free `T`-algebra) satisfies the left
     lifting property against every surjective `T`-algebra morphism
     `p : A → B`.
   - **Two-sided monadic bar resolution `B_•(T, T, A)`:** setting
     `B_n = T^{n+1} A`, with face maps `d_i` (applying `μ` for `i < n` and `α`
     for `i = n`), degeneracies `s_j` (inserting `η`), augmentation `ε = α : B_0 → A`,
     and extra degeneracy `s_{-1} = η : B_n → B_{n+1}`:
     - Every bar level `B_n` is a free `T`-algebra (`freeAlg T (T^n A)`).
     - The augmentation `ε : B_0 → A` is a surjective `T`-algebra morphism.
     - Exact simplicial contraction identities hold:
       `ε ∘ s_{-1} = id_A`, `d_0 ∘ s_{-1} = id_{B_n}`,
       `d_{i+1} ∘ s_{-1} = s_{-1} ∘ d_i`, `s_{j+1} ∘ s_{-1} = s_{-1} ∘ s_j`,
       and `ε ∘ d_0 = ε ∘ d_1` (augmented simplicial homotopy equivalence).
2. **Concrete instantiation for right `M`-modules (unary operads):** for any
   monoid `M : Type u`, the monad `T X = X × M` has `T`-algebras precisely the
   right `M`-sets, so `B_n = A × M^{n+1}` resolves every right `M`-module by
   free right `M`-modules!

What is not stated: the geometric realization / topological interval-length
parametrization of Boardman–Vogt trees and symmetric-sequence Reedy model
structures on topological operadic modules.

Credit: @yhay81
-/

namespace OMA.S_mo_97701

universe u

/-- A monad `(T, η, μ)` on `Type u`. -/
structure TypeMonad where
  T : Type u → Type u
  map : ∀ {X Y : Type u}, (X → Y) → T X → T Y
  map_id : ∀ {X : Type u} (x : T X), map id x = x
  map_comp : ∀ {X Y Z : Type u} (f : X → Y) (g : Y → Z) (x : T X),
    map (g ∘ f) x = map g (map f x)
  η : ∀ {X : Type u}, X → T X
  η_nat : ∀ {X Y : Type u} (f : X → Y) (x : X), map f (η x) = η (f x)
  μ : ∀ {X : Type u}, T (T X) → T X
  μ_nat : ∀ {X Y : Type u} (f : X → Y) (x : T (T X)), map f (μ x) = μ (map (map f) x)
  μ_η : ∀ {X : Type u} (x : T X), μ (η x) = x
  μ_map_η : ∀ {X : Type u} (x : T X), μ (map η x) = x
  μ_assoc : ∀ {X : Type u} (x : T (T (T X))), μ (μ x) = μ (map μ x)

/-- An algebra over a monad `M` on `Type u`. -/
structure MAlg (M : TypeMonad.{u}) where
  carrier : Type u
  act : M.T carrier → carrier
  act_η : ∀ x : carrier, act (M.η x) = x
  act_μ : ∀ x : M.T (M.T carrier), act (M.μ x) = act (M.map act x)

/-- A morphism of `M`-algebras. -/
structure MAlgHom {M : TypeMonad.{u}} (A B : MAlg M) where
  toFun : A.carrier → B.carrier
  map_act : ∀ x : M.T A.carrier, toFun (A.act x) = B.act (M.map toFun x)

/-- The free `M`-algebra on `X`. -/
def freeAlg (M : TypeMonad.{u}) (X : Type u) : MAlg M where
  carrier := M.T X
  act := M.μ
  act_η := M.μ_η
  act_μ := M.μ_assoc

/-- `n`-fold iteration of `M.T`. -/
def iterT (M : TypeMonad.{u}) : ℕ → Type u → Type u
  | 0, X => X
  | n + 1, X => M.T (iterT M n X)

/-- Bar level `B_n(M, M, A) = M.T^{n+1} A`. -/
def barObj {M : TypeMonad.{u}} (A : MAlg M) (n : ℕ) : Type u :=
  M.T (iterT M n A.carrier)

/-- Face map `d_i : B_{n+1} → B_n` (`0 ≤ i ≤ n+1`). -/
def barFace {M : TypeMonad.{u}} (A : MAlg M) :
    ∀ {n : ℕ}, Fin (n + 2) → barObj A (n + 1) → barObj A n
  | 0, ⟨0, _⟩, x => M.μ x
  | 0, ⟨1, _⟩, x => M.map A.act x
  | _ + 1, ⟨0, _⟩, x => M.μ x
  | _ + 1, ⟨i + 1, hi⟩, x => M.map (barFace A ⟨i, Nat.lt_of_succ_lt_succ hi⟩) x

/-- Degeneracy map `s_j : B_n → B_{n+1}` (`0 ≤ j ≤ n`). -/
def barDegen {M : TypeMonad.{u}} (A : MAlg M) :
    ∀ {n : ℕ}, Fin (n + 1) → barObj A n → barObj A (n + 1)
  | 0, ⟨0, _⟩, x => M.map M.η x
  | _ + 1, ⟨0, _⟩, x => M.map M.η x
  | _ + 1, ⟨j + 1, hj⟩, x => M.map (barDegen A ⟨j, Nat.lt_of_succ_lt_succ hj⟩) x

/-- Extra degeneracy `s_{-1} = η : B_n → B_{n+1}`. -/
def barExtra {M : TypeMonad.{u}} (A : MAlg M) {n : ℕ} (x : barObj A n) : barObj A (n + 1) :=
  M.η x

/-- The right-module monad `X ↦ X × M` associated to a monoid `M`. -/
def rightModMonad (M : Type u) [Monoid M] : TypeMonad.{u} where
  T X := X × M
  map f p := (f p.1, p.2)
  map_id _ := rfl
  map_comp _ _ _ := rfl
  η x := (x, 1)
  η_nat _ _ := rfl
  μ p := (p.1.1, p.1.2 * p.2)
  μ_nat _ _ := rfl
  μ_η p := by dsimp only; rw [mul_one]
  μ_map_η p := by dsimp only; rw [one_mul]
  μ_assoc p := by dsimp only; rw [mul_assoc]

theorem main : (∀ (M : TypeMonad.{u}) (X : Type u) (A : MAlg M), Function.Bijective (fun (f : MAlgHom (freeAlg M X) A) => fun x : X => f.toFun (M.η x))) ∧ (∀ (M : TypeMonad.{u}) (X : Type u) {A B : MAlg M} (p : MAlgHom A B), Function.Surjective p.toFun → ∀ (u : MAlgHom (freeAlg M X) B), ∃ l : MAlgHom (freeAlg M X) A, ∀ x, p.toFun (l.toFun x) = u.toFun x) ∧ (∀ (M : TypeMonad.{u}) (R : MAlg M) (X : Type u) (i : MAlgHom R (freeAlg M X)) (r : MAlgHom (freeAlg M X) R), (∀ x, r.toFun (i.toFun x) = x) → ∀ {A B : MAlg M} (p : MAlgHom A B), Function.Surjective p.toFun → ∀ (u : MAlgHom R B), ∃ l : MAlgHom R A, ∀ x, p.toFun (l.toFun x) = u.toFun x) ∧ (∀ (M : TypeMonad.{u}) (A : MAlg M), (∀ a : A.carrier, A.act (M.η a) = a) ∧ (∀ x : barObj A 1, barFace A 0 x = M.μ x ∧ barFace A 1 x = M.map A.act x ∧ A.act (barFace A 0 x) = A.act (barFace A 1 x)) ∧ (∀ {n : ℕ} (x : barObj A n), barFace A 0 (barExtra A x) = x) ∧ (∀ {n : ℕ} (i : Fin (n + 2)) (x : barObj A (n + 1)), barFace A i.succ (barExtra A x) = barExtra A (barFace A i x)) ∧ (∀ {n : ℕ} (j : Fin (n + 1)) (x : barObj A n), barDegen A j.succ (barExtra A x) = barExtra A (barDegen A j x))) ∧ (∀ (G : Type u) [Monoid G] (A : MAlg (rightModMonad G)) (a : A.carrier) (g₁ g₂ : G), A.act (a, 1) = a ∧ A.act (A.act (a, g₁), g₂) = A.act (a, g₁ * g₂)) := by sorry

end OMA.S_mo_97701
