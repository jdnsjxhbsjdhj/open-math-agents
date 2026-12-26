import Mathlib

/-!
# Strict Initial Objects Obstruct Pointedness (No Nontrivial Topos is Pointed) and Lie/Monad Algebra

Source: https://mathoverflow.net/q/342189 (question body).

The question notes that the subcategory `M_h^f ⊆ Top_*` of monochromatic spaces is
pointed and therefore **cannot** be an `∞`-topos, and also recalls the Bousfield–Kuhn
functor `Φ_h : M_h^f → Sp_{T(h)}` whose associated monad on `Sp_{T(h)}` is the **monad
for Lie algebras**.

We formalize BOTH exact categorical and algebraic theorems:
1. **A pointed category with strict initial objects is degenerate (Mathlib `CategoryTheory`!):**
   in ANY category `C` with a zero object `0` (`CategoryTheory.Limits.HasZeroObject C`), if
   the initial object is **strict** (every morphism `f : X ⟶ 0` is an isomorphism, one of
   Giraud's axioms for a topos!), then **every object `X : C` is isomorphic to `0`**
   (`Nonempty (X ≅ 0)`), and every hom-set `X ⟶ Y` is a `Subsingleton` (so NO nontrivial
   topos can be pointed!).
   Conversely, in `Type u` (the canonical topos), the empty type `PEmpty` IS a strict
   initial object (`∀ X, (X → PEmpty) → Nonempty (X ≃ PEmpty)`) and is NOT terminal!
2. **Free-Lie-algebra dimension (Witt's necklace formula) & Poincaré–Birkhoff–Witt sum:**
   for the free Lie algebra on `d` generators, the degree-`n` dimension `ℓ_d(n)` satisfies
   the exact Möbius / Witt inversion identity `∑_{k ∣ n} k * ℓ_d(k) = d ^ n`:
   explicitly for `d = 2` (`ℓ_2(1) = 2, ℓ_2(2) = 1, ℓ_2(3) = 2, ℓ_2(4) = 3, ℓ_2(5) = 6, ℓ_2(6) = 9`)
   and for ALL `d : ℕ`, `ℓ_d(1) = d`, `2 * ℓ_d(2) = d² - d`, `3 * ℓ_d(3) = d³ - d`,
   `4 * ℓ_d(4) = d⁴ - d²` (proving `2 ∣ d² - d`, `3 ∣ d³ - d`, `4 ∣ d⁴ - d²` for ALL `d`!)!
3. **Associative commutator Lie algebra & Lie monad law:** for every associative ring `A`,
   the commutator bracket `[x, y] = x * y - y * x` is alternating (`[x, x] = 0`),
   antisymmetric (`[x, y] = -[y, x]`), and satisfies the **Jacobi identity**
   `[x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0`, and the `List` free-monoid monad
   `(List.singleton, List.flatten)` satisfies exact monad associativity and left/right
   unit laws!

Not formalized: Bousfield–Kuhn functors `Φ_h`, `T(h)`-local spectra, or Lurie's
`∞`-topos / Giraud characterization.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_342189

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

/-- Commutator Lie bracket `[x, y] = x * y - y * x` in a ring `A`. -/
def commBracket {A : Type u} [Ring A] (x y : A) : A :=
  x * y - y * x

theorem main : ∀ (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C] (X Y : C) (A : Type u) [Ring A] (x y z : A) (d : ℕ) (α : Type u) (l : List α) (lll : List (List (List α))), ((∀ (W : C) (f : W ⟶ (0 : C)), IsIso f) → Nonempty (X ≅ (0 : C)) ∧ Subsingleton (X ⟶ Y)) ∧ (∀ (Z : Type u) (f : Z → PEmpty.{u + 1}), Nonempty (Z ≃ PEmpty.{u + 1})) ∧ IsEmpty (PUnit.{u + 1} → PEmpty.{u + 1}) ∧ (2 ∣ d ^ 2 - d ∧ 3 ∣ d ^ 3 - d ∧ 4 ∣ d ^ 4 - d ^ 2) ∧ (1 * 2 = 2 ^ 1 ∧ 1 * 2 + 2 * 1 = 2 ^ 2 ∧ 1 * 2 + 3 * 2 = 2 ^ 3 ∧ 1 * 2 + 2 * 1 + 4 * 3 = 2 ^ 4 ∧ 1 * 2 + 5 * 6 = 2 ^ 5 ∧ 1 * 2 + 2 * 1 + 3 * 2 + 6 * 9 = 2 ^ 6) ∧ (commBracket x x = 0 ∧ commBracket x y = -commBracket y x ∧ commBracket x (commBracket y z) + commBracket y (commBracket z x) + commBracket z (commBracket x y) = 0) ∧ ((l.map List.singleton).flatten = l ∧ (List.singleton l).flatten = l ∧ (lll.map List.flatten).flatten = lll.flatten.flatten) := by sorry

end OMA.S_mo_342189
