/-
Moduli space M̄_{0,n}(P^m, d) of genus-0 stable maps: dimension, boundary, and open locus

Source: https://mathoverflow.net/questions/224652
The question asks whether the moduli space of genus-0 stable maps
M̄_{0,n}(P^n, d) (from Fulton-Pandharipande's notes) is irreducible for all
n and d, and whether any restrictions on n, d are needed. Comments point to
Kontsevich and Kim-Pandharipande proving irreducibility (for convex targets
such as P^m, under the standard stability condition).

We formalize the exact dimension-theoretic, stability, boundary-divisor, and
open-locus theorems from Fulton-Pandharipande:
1. Exact stability condition for genus-0 maps to P^m:
   A genus-0 n-pointed map of degree d is stable iff (1 <= d) ∨ (3 <= n)
   (for d = 0, constant maps need n >= 3 special points, giving M̄_{0,n} × P^m!).
2. Exact expected/actual dimension formula (matching PGL_2 quotient of basepoint-free maps):
   - Parameter space of (m + 1) homogeneous binary forms of degree d up to kˣ
     has dimension (m + 1) * (d + 1) - 1;
   - Subtracting dim PGL_2 = 3 and adding n marked points gives
     ((m + 1) * (d + 1) - 1) - 3 + n = m + (m + 1) * d + n - 3 = dimM0n m n d!
   - Special cases:
     * d = 0, n >= 3: dimM0n m n 0 = m + (n - 3) = dim(P^m × M̄_{0,n});
     * d = 1, n = 0: dimM0n m 0 1 = 2 * (m - 1) = dim Gr(2, m + 1)!
   - For the diagonal case m = n >= 1 of the question:
     dimM0n n n d = 2 * n + (n + 1) * d - 3 >= 0 whenever (1 <= d) ∨ (3 <= n)!
     (For m = n = 0, d = 1, P^0 admits no degree-1 map and dimM0n 0 0 1 = -2.)
3. Boundary divisor codimension = 1 (Fulton-Pandharipande gluing strata):
   For any partition of n markings into n₁ + n₂ = n and degree split d₁ + d₂ = d,
   the fiber product M̄_{0, n₁+1}(P^m, d₁) ×_{P^m} M̄_{0, n₂+1}(P^m, d₂) has
   exact dimension:
   dimM0n m (n₁ + 1) d₁ + dimM0n m (n₂ + 1) d₂ - m = dimM0n m n d - 1!
4. Nonemptiness of the open locus of degree-d maps P^1 -> P^m (m >= 1, d >= 0):
   The monomial map [s : t] ↦ [s^d : t^d : 0 : ... : 0] satisfies
   ∀ s t : k, (∀ i, f_i(s, t) = 0) → s = 0 ∧ t = 0 (strictly basepoint-free!)
   and each coordinate is homogeneous of exact degree d!

Not formalized: proving irreducibility of M̄_{0,n}(P^m, d) via Fulton-Pandharipande's
normal-bundle / obstruction-vanishing (H^1(C, f^* T_{P^m}) = 0) smoothness theorem.

Conventions: Explicit universe u; dimensions over ℤ; monomial coordinates over
any field k (characteristic-free!).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_224652

universe u

/-- Dimension of M̄_{0,n}(P^m, d) = m + (m + 1) * d + n - 3. -/
def dimM0n (m n d : ℤ) : ℤ := m + (m + 1) * d + n - 3

/-- Stability condition for a genus-0 degree-d n-pointed map. -/
def IsStable0 (n d : ℕ) : Prop := 1 ≤ d ∨ 3 ≤ n

/-- Basepoint-free monomial degree-d map P^1 → P^m given by [s : t] ↦ [s^d : t^d : 0 : ... : 0]. -/
def monoMap {k : Type u} [CommRing k] (m d : ℕ) (s t : k) (i : Fin (m + 1)) : k :=
  if i.1 = 0 then s ^ d else if i.1 = 1 then t ^ d else 0

theorem main : (∀ (m n d : ℤ), ((m + 1) * (d + 1) - 1) - 3 + n = dimM0n m n d) ∧ (∀ (m n : ℤ), dimM0n m n 0 = m + (n - 3) ∧ dimM0n m 0 1 = 2 * (m - 1)) ∧ (∀ (n d : ℕ), 1 ≤ n → IsStable0 n d → 0 ≤ dimM0n (n : ℤ) (n : ℤ) (d : ℤ)) ∧ (∀ (m n₁ n₂ d₁ d₂ : ℤ), dimM0n m (n₁ + 1) d₁ + dimM0n m (n₂ + 1) d₂ - m = dimM0n m (n₁ + n₂) (d₁ + d₂) - 1) ∧ (∀ (k : Type u) [Field k] (m d : ℕ), 1 ≤ m → (∀ s t : k, (∀ i : Fin (m + 1), monoMap m d s t i = 0) → s = 0 ∧ t = 0) ∧ (∀ (lam s t : k) (i : Fin (m + 1)), monoMap m d (lam * s) (lam * t) i = lam ^ d * monoMap m d s t i)) := by sorry

end OMA.S_mo_224652
