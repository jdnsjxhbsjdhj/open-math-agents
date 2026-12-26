import Mathlib

/-!
# Abel–Jacobi Basepoint Independence and Genus-`1` Binary Quartic Homogeneity

Source: https://mathoverflow.net/questions/317544 (question body on Jacobians
of genus-`g ≥ 1` curves without `K`-rational points, including genus-`1`
binary quartic models `C_f : z² = f(x, y)`).

1. Abel–Jacobi basepoint independence: for any additive abelian group `A`
   (modeling `Jac(Y)`), map `aj : Y → A`, finite divisor `∑ i ∈ S, n i • y i`
   of degree `∑ i ∈ S, n i = 0`, and any two basepoints `p₀, p₁ : Y`:
   `∑ i ∈ S, n i • (aj (y i) - aj p₀) = ∑ i ∈ S, n i • (aj (y i) - aj p₁)`
   (so the map on degree-`0` divisors is canonical, requiring no `K`-point!).
2. Weighted homogeneity of genus-`1` quartic covers `C_f : z² = f(x, y)`:
   for any commutative ring `R`, binary quartic
   `f(x, y) := a * x⁴ + b * x³ * y + c * x² * y² + d * x * y³ + e * y⁴`,
   and scalar `t : R`, `(t² * z)² = f(t * x, t * y) ↔ t⁴ * z² = t⁴ * f(x, y)`,
   so `z² = f(x, y) → (t² * z)² = f(t * x, t * y)`!

What is not formalized: constructing the Jacobian variety `Jac(C_f)` over `K`
for a pointless curve or Bhargava's density theorem for pointless hyperelliptic
curves.

Credit: @yhay81
-/

namespace OMA.S_mo_317544

theorem main : (∀ (Y A : Type) [AddCommGroup A] (aj : Y → A) (S : Finset ℕ) (n : ℕ → ℤ) (y : ℕ → Y) (p₀ p₁ : Y), ∑ i ∈ S, n i = 0 → ∑ i ∈ S, n i • (aj (y i) - aj p₀) = ∑ i ∈ S, n i • (aj (y i) - aj p₁)) ∧ (∀ (R : Type) [CommRing R] (a b c d e x y z t : R), z ^ 2 = a * x ^ 4 + b * x ^ 3 * y + c * x ^ 2 * y ^ 2 + d * x * y ^ 3 + e * y ^ 4 → (t ^ 2 * z) ^ 2 = a * (t * x) ^ 4 + b * (t * x) ^ 3 * (t * y) + c * (t * x) ^ 2 * (t * y) ^ 2 + d * (t * x) * (t * y) ^ 3 + e * (t * y) ^ 4) := by sorry

end OMA.S_mo_317544
