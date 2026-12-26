import Mathlib

/-!
# Kodaira's Canonical Bundle Formula and Multiple Fibers on Elliptic K3 Surfaces

Source: https://mathoverflow.net/q/423429 (question body).

The question recalls that an elliptic fibration `π : S → ℙ¹` on a K3 surface admits no multiple
fibers (Huybrechts, Chapter 11, Proposition 1.6), and asks about higher-dimensional Lagrangian
fibrations.

We formalize the arithmetic core of Kodaira's canonical bundle formula over `ℙ¹`
(`K_S ≡_ℚ (χ(𝒪_S) - 2 + ∑_{i=1}^k (1 - 1/m_i)) F`, with `m_i ≥ 2` the multiplicities of the
multiple fibers and `χ(𝒪_S) ∈ {2, 1, 0}` for numerically trivial canonical class `K_S ≡_ℚ 0`):
1. Canonical-degree obstruction (for any intersection number `hF > 0` of an ample divisor `H` with
   the general fiber `F`):
   `0 = (χ - 2) * hF + ∑_{i} (1 - 1 / m_i) * hF` implies `∑_i (1 - 1 / m_i) = 2 - χ`.
2. **Elliptic K3 surfaces (`χ = 2`):** for any list `ms : List ℕ` of multiplicities with
   `∀ m ∈ ms, 2 ≤ m`, the Kodaira equation `∑ (1 - 1 / m) = 0` holds **iff** `ms = []`
   (no multiple fibers exist!), and even allowing `m ≥ 1` with `0 = ∑ (m - 1) * hF_i` and
   `hF_i > 0` forces `m = 1` for every fiber.
3. **Enriques surfaces (`χ = 1`):** for any sorted list `ms : List ℕ` with `∀ m ∈ ms, 2 ≤ m`,
   `∑ (1 - 1 / m) = 1` holds **iff** `ms = [2, 2]` (uniquely two double fibers, and the order
   of `K_S` satisfies `2 * (-1 + 1/2 + 1/2) = 0` with `2` minimal since `-1 + 1/2 = -1/2 ∉ ℤ`!).
4. **Calabi-Yau / bielliptic / Kodaira type (`χ = 0`):** for any non-decreasing list
   `ms : List ℕ` with `∀ m ∈ ms, 2 ≤ m`, `∑ (1 - 1 / m) = 2` holds **iff**
   `ms ∈ {[2, 3, 6], [2, 4, 4], [3, 3, 3], [2, 2, 2, 2]}` (the exact four Euclidean/elliptic
   orbifold signatures on `ℙ¹`, with `lcm` equal to `6, 4, 3, 2` respectively).
5. **No-go for `χ ≥ 3`:** for any `χ ≥ 3` and any list `ms : List ℕ` with `∀ m ∈ ms, 1 ≤ m`,
   `(χ - 2 : ℚ) + ∑ (1 - 1 / m) > 0`, so no elliptic surface over `ℙ¹` with `χ(𝒪_S) ≥ 3` has
   numerically trivial canonical bundle `K_S ≡_ℚ 0`.

Not formalized: higher-dimensional Lagrangian fibrations or the scheme-theoretic proof of
Kodaira's canonical bundle formula.

Credit: @yhay81
-/

namespace OMA.S_mo_423429

/-- Orbifold defect sum `∑_{m ∈ ms} (1 - 1 / m)` in `ℚ`. -/
def defectSum (ms : List ℕ) : ℚ :=
  (ms.map fun m : ℕ => (1 : ℚ) - 1 / (m : ℚ)).sum

/-- Kodaira canonical `ℚ`-degree `(χ - 2) + ∑_{m ∈ ms} (1 - 1 / m)` in units of the fiber class `F`. -/
def kodairaDeg (χ : ℤ) (ms : List ℕ) : ℚ :=
  ((χ : ℚ) - 2) + defectSum ms

/-- Non-decreasing list predicate. -/
def isSorted : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≤ b ∧ isSorted (b :: t)

theorem main : (∀ (χ : ℤ) (ms : List ℕ) (hF : ℚ), 0 < hF → (kodairaDeg χ ms * hF = 0 ↔ defectSum ms = 2 - (χ : ℚ))) ∧ (∀ (ms : List ℕ), (∀ m ∈ ms, 2 ≤ m) → (kodairaDeg 2 ms = 0 ↔ ms = [])) ∧ (∀ (n : ℕ) (ms hFs : Fin n → ℕ), (∀ i, 1 ≤ ms i) → (∀ i, 0 < hFs i) → ((∑ i : Fin n, (ms i - 1) * hFs i) = 0 ↔ ∀ i, ms i = 1)) ∧ (∀ (ms : List ℕ), (∀ m ∈ ms, 2 ≤ m) → (kodairaDeg 1 ms = 0 ↔ ms = [2, 2])) ∧ (∀ (ms : List ℕ), isSorted ms → (∀ m ∈ ms, 2 ≤ m) → (kodairaDeg 0 ms = 0 ↔ ms = [2, 3, 6] ∨ ms = [2, 4, 4] ∨ ms = [3, 3, 3] ∨ ms = [2, 2, 2, 2])) ∧ (∀ (χ : ℤ) (ms : List ℕ), 3 ≤ χ → (∀ m ∈ ms, 1 ≤ m) → 0 < kodairaDeg χ ms) := by sorry

end OMA.S_mo_423429
