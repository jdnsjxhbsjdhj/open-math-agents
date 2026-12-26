import Mathlib

/-!
# Local Factors `det(I - t A)` of Artin `L`-Functions and Selberg Zeta Functions

Source: https://mathoverflow.net/questions/179583 (question body comparing
Artin `L`-functions and Selberg zeta functions as products of local factors
given by characteristic polynomials of Frobenius / monodromy operators).

For any field `K`, integers `n m : ℕ`, matrices `A : Matrix (Fin n) (Fin n) K`,
`B : Matrix (Fin m) (Fin m) K`, and scalar `t : K`, this statement formalizes:
1. **Conjugacy invariance:** if `P * Q = 1` and `Q * P = 1`, then
   `(1 - t • (P * A * Q)).det = (1 - t • A).det`.
2. **Direct-sum multiplicativity:**
   `(1 - t • Matrix.fromBlocks A 0 0 B).det = (1 - t • A).det * (1 - t • B).det`.
3. **Characteristic-polynomial relation:** for every `t ≠ 0`,
   `(1 - t • A).det = t ^ n * A.charpoly.eval t⁻¹`.
4. **Eigenvalue product and trace power sums:** for `d : Fin n → K`,
   `(1 - t • Matrix.diagonal d).det = ∏ i : Fin n, (1 - t * d i)` and
   `((Matrix.diagonal d) ^ r).trace = ∑ i : Fin n, d i ^ r`.

What is not formalized: global Artin `L`-functions, twisted Dirac operators on
hyperbolic manifolds, or the Selberg zeta function.

Credit: @yhay81
-/

namespace OMA.S_mo_179583

theorem main : (∀ (K : Type) [Field K] (n : ℕ) (A P Q : Matrix (Fin n) (Fin n) K) (t : K), P * Q = 1 → Q * P = 1 → (1 - t • (P * A * Q)).det = (1 - t • A).det) ∧ (∀ (K : Type) [Field K] (n m : ℕ) (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K) (t : K), (1 - t • Matrix.fromBlocks A 0 0 B).det = (1 - t • A).det * (1 - t • B).det) ∧ (∀ (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (t : K), t ≠ 0 → (1 - t • A).det = t ^ n * A.charpoly.eval t⁻¹) ∧ (∀ (K : Type) [Field K] (n r : ℕ) (d : Fin n → K) (t : K), (1 - t • Matrix.diagonal d).det = ∏ i : Fin n, (1 - t * d i) ∧ ((Matrix.diagonal d) ^ r).trace = ∑ i : Fin n, d i ^ r) := by sorry

end OMA.S_mo_179583
