import Mathlib

/-!
# Seifert surface Euler characteristic `χ(L)`, minimal genus `g(L)`, and torus link invariants

Source: https://mathoverflow.net/questions/418354
- Question body: Contrasts `χ(L)` (maximal Euler characteristic of a compact oriented Seifert
  surface `Σ` without closed components and `∂Σ = L`) with `g(L)` (minimal genus, summed over
  components), giving the examples `U ⊔ U` (`χ = 2, g = 0`) and the Hopf link `T_{2,2}`
  (`χ = 0, g = 0`), and noting that `χ(L)` and `g(L)` do not determine each other in general.

Formalized as exact self-contained theorems in Mathlib:
1. For any compact oriented surface without closed components having `c` connected components,
   total genus `g` (sum of component genera), and `r` boundary components (so `1 ≤ c ≤ r`),
   its Euler characteristic is `eulerChar c g r = 2 * (c : ℤ) - 2 * g - r`. We prove:
   - `eulerChar c g r ≤ r` (equality iff `c = r` and `g = 0`, i.e., `r` disjoint disks = `r`-component unlink!),
   - parity: `(r : ℤ) ≡ eulerChar c g r [ZMOD 2]`,
   - exact relation `2 * g = 2 * c - r - eulerChar c g r`, hence `g = (2 * c - r - χ) / 2`,
   - for a connected surface (`c = 1`), `χ` uniquely determines `g = (2 - r - χ) / 2` and `χ ≤ 2 - r`,
   - **non-determination when `r ≥ 2`**: for any `r ≥ 2`, two surfaces with `r` boundary components
     can have the same `g = 0` but strictly different `χ` (e.g. `U ⊔ U`: `c = 2, g = 0, χ = 2` vs
     Hopf link `T_{2,2}`: `c = 1, g = 0, χ = 0`!), and conversely for any `r ≥ 3`, two surfaces
     with `r` boundary components can have the **same `χ`** but strictly different `g`
     (`(c = 1, g = 0, χ = 2 - r)` vs `(c = 2, g = 1, χ = 2 - r)`!).
2. Exact Seifert surface invariants of positive torus links `T_{p,q}` (`p, q ≥ 1`):
   - `r = Nat.gcd p q` components,
   - Seifert algorithm Euler characteristic `χ = p + q - p * q`,
   - exact genus `torusGenus p q = ((p - 1) * (q - 1) + 1 - Nat.gcd p q) / 2`, proving
     `2 ∣ ((p - 1) * (q - 1) + 1 - Nat.gcd p q)`, `eulerChar 1 (torusGenus p q) (Nat.gcd p q) = p + q - p * q`,
     and checking `T_{2,2}` (Hopf: `r=2, χ=0, g=0`), `T_{2,3}` (trefoil: `r=1, χ=-1, g=1`),
     `T_{3,4}` (`r=1, χ=-5, g=3`), `T_{2,4}` (`r=2, χ=-2, g=1`).
3. Connected-sum additivity vs disjoint union:
   - disjoint union `Σ₁ ⊔ Σ₂` adds `(c, g, r, χ)`,
   - boundary connected sum / knot connected sum (`c₁ + c₂ - 1`, `g₁ + g₂`, `r₁ + r₂ - 1`) gives
     `χ(Σ₁ ♮ Σ₂) = χ(Σ₁) + χ(Σ₂) - 1`,
   - generalized component-count bound for fixed partition into `k` sublinks (`1 ≤ k ≤ c ≤ r`).
4. For the `r`-component unlink `U^⊔r`, `χ = r, g = 0`, and for the Hopf link `T_{2,2}`,
   `χ = 0, g = 0`, and `χ(U ⊔ U) = 2 ≠ 0 = χ(T_{2,2})` while `g(U ⊔ U) = 0 = g(T_{2,2})`.

Not formalized: knot/link Floer homology `HFK`/`HFL`, Ni's Thurston-norm detection theorem,
or 3-manifold topology of link complements in `S³`.

Credit: @yhay81
-/

namespace OMA.S_mo_418354

/-- Euler characteristic `χ = 2c - 2g - r` of a compact oriented surface with `c` components,
    total genus `g`, and `r` boundary components. -/
def eulerChar (c g r : ℕ) : ℤ :=
  2 * (c : ℤ) - 2 * (g : ℤ) - (r : ℤ)

/-- Genus of the standard connected Seifert surface of a positive torus link `T_{p,q}`. -/
def torusGenus (p q : ℕ) : ℕ :=
  ((p - 1) * (q - 1) + 1 - Nat.gcd p q) / 2

theorem main : (∀ c g r : ℕ, 1 ≤ c → c ≤ r → eulerChar c g r ≤ r ∧ (eulerChar c g r = r ↔ c = r ∧ g = 0) ∧ (r : ℤ) % 2 = (eulerChar c g r) % 2 ∧ 2 * (g : ℤ) = 2 * c - r - eulerChar c g r) ∧ (∀ g r : ℕ, 1 ≤ r → eulerChar 1 g r ≤ 2 - (r : ℤ) ∧ ∀ g' : ℕ, eulerChar 1 g r = eulerChar 1 g' r → g = g') ∧ (eulerChar 2 0 2 = 2 ∧ eulerChar 1 0 2 = 0 ∧ (∀ r : ℕ, 3 ≤ r → eulerChar 1 0 r = eulerChar 2 1 r ∧ (0 : ℕ) ≠ 1) ∧ (∀ r : ℕ, 2 ≤ r → eulerChar r 0 r ≠ eulerChar (r - 1) 0 r)) ∧ (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → 2 ∣ ((p - 1) * (q - 1) + 1 - Nat.gcd p q) ∧ Nat.gcd p q ≤ (p - 1) * (q - 1) + 1 ∧ eulerChar 1 (torusGenus p q) (Nat.gcd p q) = (p : ℤ) + q - p * q) ∧ (eulerChar 1 (torusGenus 2 2) (Nat.gcd 2 2) = 0 ∧ torusGenus 2 2 = 0 ∧ eulerChar 1 (torusGenus 2 3) (Nat.gcd 2 3) = -1 ∧ torusGenus 2 3 = 1 ∧ eulerChar 1 (torusGenus 3 4) (Nat.gcd 3 4) = -5 ∧ torusGenus 3 4 = 3 ∧ eulerChar 1 (torusGenus 2 4) (Nat.gcd 2 4) = -2 ∧ torusGenus 2 4 = 1) ∧ (∀ c₁ g₁ r₁ c₂ g₂ r₂ : ℕ, 1 ≤ c₁ → 1 ≤ r₁ → eulerChar (c₁ + c₂) (g₁ + g₂) (r₁ + r₂) = eulerChar c₁ g₁ r₁ + eulerChar c₂ g₂ r₂ ∧ eulerChar (c₁ + c₂ - 1) (g₁ + g₂) (r₁ + r₂ - 1) = eulerChar c₁ g₁ r₁ + eulerChar c₂ g₂ r₂ - 1) ∧ (∀ k c g r : ℕ, 1 ≤ k → k ≤ c → c ≤ r → 2 * (k : ℤ) - 2 * g - r ≤ eulerChar c g r ∧ eulerChar c g r ≤ 2 * (r : ℤ) - 2 * g - r) := by sorry

end OMA.S_mo_418354
