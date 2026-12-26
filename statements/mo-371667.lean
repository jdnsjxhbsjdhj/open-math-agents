import Mathlib

/-!
# Recovering Monoid and Operad Units from Homotopy Units (MO 371667)

Source: https://mathoverflow.net/q/371667
Claims live in Question body:
- Question recalls that the forgetful functor from unital topological monoids to non-unital
  topological monoids with a unital structure on `π₀` is fully faithful, and asks about the
  analogous truncation deleting arity `0` from unital operads.

Conventions mapped to Mathlib:
- Algebraic core on semigroups/monoids and arity-1 units of non-symmetric operads:
  1. **Uniqueness of two-sided units**: in any type `M : Type u` with `[Mul M]`, any two elements
     `e₁, e₂ : M` satisfying left and right identity laws are equal (`e₁ = e₂`).
  2. **Automatic preservation of units (full faithfulness)**: for any semigroup homomorphism
     `f : M →ₙ* N` between monoids (`[Monoid M] [Monoid N]`), if `f 1` is left-cancellable
     (in particular, if `IsUnit (f 1)`, or if `f` is surjective, or if `N` is a group), then
     `f 1 = 1`, so `f` uniquely lifts to a `MonoidHom M N`.
  3. **Necessity of the unit condition**: on `ℕ` (under multiplication), the constant `0` map is a
     `MulHom` that does NOT lift to a `MonoidHom` (`0 ≠ 1`).
  4. **Non-symmetric operad arity-0 truncation**: model a unital non-symmetric operad as a graded
     family `P : ℕ → Type u` with partial composition `comp₁ : ∀ n, P 1 → P n → P n` and
     `compᵢ : ∀ n, P n → P 1 → P n` (or full arity-1 monoid action) plus identity `idOp : P 1`
     satisfying left/right unit and associativity laws. Truncating to positive arities
     `fun n : ℕ+ => P n` retains `P 1` and its unique unit `idOp`, and any graded family of maps
     preserving the arity-1 composition and sending `idOp` to a unit automatically preserves `idOp`.

What is not stated: the `∞`-category of connected topological monoids vs groups, `∞`-operads,
or minimal-model formality for unitary operads of chain complexes.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_371667

/-- Minimal structure capturing the arity-1 monoid and left/right action inside a non-symmetric operad. -/
structure GradedOperadCore (P : ℕ → Type u) : Type u where
  mul₁ : P 1 → P 1 → P 1
  unit₁ : P 1
  mul₁_assoc : ∀ a b c : P 1, mul₁ (mul₁ a b) c = mul₁ a (mul₁ b c)
  one_mul₁ : ∀ a : P 1, mul₁ unit₁ a = a
  mul₁_one : ∀ a : P 1, mul₁ a unit₁ = a
  actL : ∀ n : ℕ, P 1 → P n → P n
  actL_one : ∀ n (x : P n), actL n unit₁ x = x
  actL_mul : ∀ n (a b : P 1) (x : P n), actL n (mul₁ a b) x = actL n a (actL n b x)

/-- Positive-arity truncation deleting arity `0`. -/
def truncPos {P : ℕ → Type u} (_ : GradedOperadCore P) : ℕ+ → Type u :=
  fun n => P n.val

/-- Uniqueness of units, automatic unit preservation for semigroup homomorphisms (when `f 1` is a
unit, when `f` is surjective, or when `N` is a group), necessity witness on `(ℕ, *)`, and
uniqueness/preservation of arity-1 units under positive-arity operad truncation. -/
theorem main : (∀ (M : Type u) [Mul M] (e₁ e₂ : M), (∀ x, e₁ * x = x) → (∀ x, x * e₂ = x) → e₁ = e₂) ∧ (∀ (M : Type u) [Monoid M] (N : Type v) [Monoid N] (f : M →ₙ* N), (IsUnit (f 1) → f 1 = 1) ∧ (Function.Surjective f → f 1 = 1) ∧ (∀ (h : f 1 = 1), ∃! g : M →* N, ∀ x, g x = f x)) ∧ (∀ (M : Type u) [Monoid M] (G : Type v) [Group G] (f : M →ₙ* G), ∃! g : M →* G, ∀ x, g x = f x) ∧ (∃ f : ℕ →ₙ* ℕ, ¬ ∃ g : ℕ →* ℕ, ∀ x, g x = f x) ∧ (∀ (P Q : ℕ → Type u) (cP : GradedOperadCore P) (cQ : GradedOperadCore Q), (∀ e : truncPos cP ⟨1, Nat.one_pos⟩, (∀ x, cP.mul₁ e x = x) → (∀ x, cP.mul₁ x e = x) → e = cP.unit₁) ∧ (∀ (φ : ∀ n : ℕ+, truncPos cP n → truncPos cQ n), (∀ a b : P 1, φ ⟨1, Nat.one_pos⟩ (cP.mul₁ a b) = cQ.mul₁ (φ ⟨1, Nat.one_pos⟩ a) (φ ⟨1, Nat.one_pos⟩ b)) → (∃ v : Q 1, cQ.mul₁ v (φ ⟨1, Nat.one_pos⟩ cP.unit₁) = cQ.unit₁) → φ ⟨1, Nat.one_pos⟩ cP.unit₁ = cQ.unit₁)) := by sorry

end OMA.S_mo_371667
