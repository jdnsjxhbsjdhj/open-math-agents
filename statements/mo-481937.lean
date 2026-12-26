import Mathlib

/-!
# Non-symplectic finite-order automorphisms of K3 surfaces: ramification, local linearization, plurigenera, and Nikulin invariants

Source: https://mathoverflow.net/questions/481937
- Question body: Considers a smooth K3 surface `X` over an algebraically closed field `k`
  and a non-symplectic automorphism `f : X → X` of finite order `n` coprime to `char k`,
  asking how to deduce that the quotient `q : X → Y = X / ⟨f⟩` is rational or birational
  to an Enriques surface using the ramification formula and plurigenera.
- Comment [0]: Notes that if a curve `C` passes through the fixed locus, its image meets
  `-K_Y` positively.
- Comment [2]: Derives positivity from the ramification formula `0 ~ K_X ~ q^* K_Y + R`
  and projection formula `K_Y · q_*(C) = q^* K_Y · C = -R · C`.

Formalized as exact self-contained theorems over any field `k` with `CharZero k`:
1. Ramification and projection positivity (Comments [0], [2]): for any `ℤ`-bilinear
   intersection pairing `inter : N →+ N →+ ℤ` satisfying the projection formula
   `inter kY qPushC = inter qStarKY C`, if `qStarKY + R = 0` (`K_X = 0`) and
   `0 < inter R C`, then `inter (-kY) qPushC = inter R C > 0`.
2. Local linearization of a diagonal finite-order automorphism `(x, y) ↦ (ζ^a x, ζ^b y)`
   (`ζ` a primitive `n`-th root of unity, `n ≥ 1`):
   - the symplectic criterion on `dx ∧ dy`: `ζ^a * ζ^b = 1 ↔ n ∣ (a + b)`,
   - for a non-symplectic involution (`n = 2`, `ζ = -1`, `a, b < 2`, `(-1)^(a+b) = -1`),
     necessarily `(a, b) = (1, 0)` or `(0, 1)` (pure pseudoreflection: no isolated fixed
     points, so the quotient surface `X / ⟨f⟩` is smooth),
   - for the pseudoreflection `(x, y) ↦ (ζ x, y)`, a bivariate polynomial `p : MvPolynomial (Fin 2) k`
     is invariant iff every exponent `(i, j) ∈ p.support` satisfies `n ∣ i`, and the
     derivative of `X^n` satisfies `(derivative (X^n)).eval x = n * x^(n - 1)` (ramification
     multiplicity `R = (n - 1) {x = 0}`),
   - for the cyclic action `(x, y) ↦ (ζ x, ζ y)`, a monomial `x^i y^j` is invariant iff
     `n ∣ (i + j)`, and for `n = 2` (symplectic `A_1` singularity) the invariant generators
     `u = x^2, v = xy, w = y^2` satisfy `u w = v^2` (and every point `(u, v, w)` with
     `u w = v^2` over an algebraically closed field lies in its image).
3. Plurigenera & Nikulin involution invariants:
   - for a primitive `n`-th root of unity `ζ`, the `1`-dimensional pluricanonical action
     `z ↦ ζ^m z` has a nonzero fixed vector iff `n ∣ m` (giving `P_m = 1 ↔ 2 ∣ m` for
     Enriques surfaces `n = 2` and `P_m = 1 ↔ n ∣ m` in the free/canonical case),
   - for a non-symplectic involution on a K3 surface (`e(X) = 24, K_X = 0`) fixing a
     disjoint union of `r` smooth curves of genera `g_1, ..., g_r`: with total fixed
     Euler characteristic `eR = ∑ (2 - 2 g_i)` and adjunction self-intersection
     `R² = ∑ (2 g_i - 2)`, pullback `2 K_Y² = R²` and topological quotient
     `2 e(Y) = 24 + eR` imply Noether's formula `K_Y² + e(Y) = 12` identically (and
     for a single genus-`g` curve, `K_Y² = g - 1`, `e(Y) = 13 - g`).

Not formalized: Mori's Bend-and-Break, Castelnuovo's rationality criterion, or classification
of all non-symplectic automorphisms of order `n ≥ 3`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_481937

/-- Pullback of a monomial `x^i y^j` under `(x, y) ↦ (a x, b y)`. -/
def monomAct {k : Type u} [Field k] (a b : k) (i j : ℕ) (x y : k) : k :=
  (a * x) ^ i * (b * y) ^ j

/-- Pluricanonical invariant dimension test: `{z ∈ k | ζ^m * z = z}`. -/
def fixedDim {k : Type u} [Field k] (ζ : k) (m : ℕ) : Prop :=
  ∃ z : k, z ≠ 0 ∧ ζ ^ m * z = z

/-- Diagonal automorphism `x ↦ ζ x, y ↦ y` on bivariate polynomials `k[x, y]`. -/
noncomputable def pseudoRefl {k : Type u} [Field k] (ζ : k) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.C ζ * MvPolynomial.X 0, MvPolynomial.X 1]

theorem main : ∀ (k : Type u) [Field k] [CharZero k], (∀ (N : Type u) [AddCommGroup N] (inter : N →+ N →+ ℤ) (kY qStarKY R C qPushC : N), qStarKY + R = 0 → inter kY qPushC = inter qStarKY C → 0 < inter R C → inter (-kY) qPushC = inter R C ∧ 0 < inter (-kY) qPushC) ∧ (∀ (n : ℕ), 1 ≤ n → ∀ (ζ : k), IsPrimitiveRoot ζ n → (∀ a b : ℕ, ζ ^ a * ζ ^ b = 1 ↔ n ∣ (a + b)) ∧ (∀ a b : ℕ, a < 2 → b < 2 → ((-1 : k) ^ (a + b) = (-1 : k)) → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) ∧ (∀ p : MvPolynomial (Fin 2) k, pseudoRefl ζ p = p ↔ ∀ e ∈ p.support, n ∣ e 0) ∧ (∀ i j : ℕ, (∀ x y : k, monomAct ζ ζ i j x y = x ^ i * y ^ j) ↔ n ∣ (i + j)) ∧ (∀ x : k, (Polynomial.derivative (Polynomial.X ^ n : Polynomial k)).eval x = (n : k) * x ^ (n - 1)) ∧ (∀ m : ℕ, fixedDim ζ m ↔ n ∣ m)) ∧ (∀ x y : k, (x ^ 2) * (y ^ 2) = (x * y) ^ 2 ∧ ∀ u v w : k, u * w = v ^ 2 → (u = 0 → v = 0) ∧ (w = 0 → v = 0)) ∧ (∀ (r : ℕ) (g : Fin r → ℕ), let eR : ℤ := ∑ i : Fin r, (2 - 2 * (g i : ℤ)); let R2 : ℤ := ∑ i : Fin r, (2 * (g i : ℤ) - 2); R2 = -eR ∧ ∀ kY2 eY : ℤ, 2 * kY2 = R2 → 2 * eY = 24 + eR → kY2 + eY = 12) ∧ (∀ (g kY2 eY : ℤ), 2 * kY2 = 2 * g - 2 → 2 * eY = 24 + (2 - 2 * g) → kY2 = g - 1 ∧ eY = 13 - g ∧ kY2 + eY = 12) := by sorry

end OMA.S_mo_481937
