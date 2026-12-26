import Mathlib

/-!
# Full Rational `n`-Level Structure Forces `n^{2g} ∣ #A(K)_tors`

Source: https://mathoverflow.net/questions/191358 (question body on uniform
boundedness of rational torsion for abelian varieties over function fields,
recalling Nadel's theorem that a non-constant p.p. `g`-dimensional abelian
variety cannot carry a full rational `n`-level structure for `n ≫_g 0`).

This statement formalizes the exact group-theoretic divisibility and growth
bounds linking full level-`n` structure to the torsion subgroup:
1. **Cardinality of full level-`n` structure:** for any `n g : ℕ` with
   `1 ≤ n`, `Nat.card (Fin (2 * g) → ZMod n) = n ^ (2 * g)`.
2. **Lagrange divisibility:** if an abelian group `T` (modeling `A(K)_tors`)
   is finite and admits an injective group homomorphism
   `(Fin (2 * g) → ZMod n) →+ T` (a full rational `n`-level structure), then
   `n ^ (2 * g) ∣ Nat.card T` and in particular `n ^ (2 * g) ≤ Nat.card T`.
3. **Converse uniform bound:** if `Nat.card T ≤ B` (`1 ≤ B`) and `1 ≤ g`, then
   any full rational `n`-level structure forces `n ≤ B` (in fact
   `n ^ (2 * g) ≤ B`, so no full `n`-level structure can exist once `B < n ^ (2 * g)`).

What is not formalized: Nadel's 1989 theorem over `k(T)`, gonality bounds on
modular curves, or uniform boundedness for traceless abelian surfaces.

Credit: @yhay81
-/

namespace OMA.S_mo_191358

theorem main : (∀ n g : ℕ, 1 ≤ n → Nat.card (Fin (2 * g) → ZMod n) = n ^ (2 * g)) ∧ (∀ (n g : ℕ) (T : Type) [AddCommGroup T] [Finite T], 1 ≤ n → ∀ ι : (Fin (2 * g) → ZMod n) →+ T, Function.Injective ι → n ^ (2 * g) ∣ Nat.card T ∧ n ^ (2 * g) ≤ Nat.card T) ∧ (∀ (n g B : ℕ), 1 ≤ n → 1 ≤ g → n ^ (2 * g) ≤ B → n ≤ B ∧ (∀ n' : ℕ, B < n' ^ (2 * g) → ¬ ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T) (_ : Nat.card T ≤ B) (ι : (Fin (2 * g) → ZMod n') →+ T), Function.Injective ι)) := by sorry

end OMA.S_mo_191358
