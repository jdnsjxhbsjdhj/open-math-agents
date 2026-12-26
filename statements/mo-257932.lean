import Mathlib

/-!
# Abelian Walker-Wang models and the BF plus BB theory

Source: https://mathoverflow.net/questions/257932

The post asks which continuum differential form TQFT describes the Walker-Wang lattice model,
beyond the BF term N/(2 pi) B dA, and whether the BF plus BB theory really appears. We treat the
abelian input category Z_N^(p): anyons a in Z_N with topological spin
theta(a) = exp(i pi p a^2 / N), which is well defined on Z_N exactly when N p is even, and
braiding monodromy M(a, b) = theta(a + b) / (theta(a) theta(b)) = exp(2 pi i p a b / N).
The deconfined point excitations in the bulk of the Walker-Wang model are the transparent
anyons (the Mueger centre): a with M(a, b) = 1 for every b. On the continuum side, the abelian
theory N/(2 pi) B dA + N p/(4 pi) B B has the one form gauge redundancy B to B + d lambda,
A to A - p lambda, so the Z_N holonomies of A are only defined modulo p Z_N, and the surviving
B holonomies are the b in Z_N with p b = 0.

The theorem main states: theta is well defined modulo N when N p is even; the monodromy is
the bilinear form exp(2 pi i p a b / N) and equals 1 exactly when N divides p a b; the Mueger
centre of Z_N^(p) has gcd(N, p) elements; the A holonomy classes Z_N / p Z_N and the allowed
B holonomies both number gcd(N, p), so the T^3 ground state count of the BF plus BB theory,
(gcd(N, p))^3, is the number of triples of transparent anyons, the T^3 count of the bulk
Z_gcd(N,p) gauge theory of the Walker-Wang model; and the bulk is trivial (the input is modular)
exactly when gcd(N, p) = 1.
-/

namespace OMA.S_mo_257932

/-- Topological spin of the anyon with integer label a in Z_N^(p). -/
noncomputable def theta (N p : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((p : ℂ) * (a : ℂ) ^ 2 / (N : ℂ)))

/-- Braiding monodromy of the anyons with integer labels a and b in Z_N^(p). -/
noncomputable def monodromy (N p : ℕ) (a b : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((p : ℂ) * (a : ℂ) * (b : ℂ) / (N : ℂ)))

/-- Transparent anyons (Mueger centre): the monodromy with every anyon is trivial. -/
def transparent (N p : ℕ) : Set (ZMod N) :=
  {a | ∀ b : ZMod N, (p : ZMod N) * a * b = 0}

/-- Gauge shifts A to A - p lambda of the Z_N holonomies of A. -/
def gaugeShift (N p : ℕ) : AddSubgroup (ZMod N) :=
  (AddMonoidHom.mulLeft (p : ZMod N)).range

/-- Surface holonomies of B compatible with the one form gauge redundancy. -/
def allowedB (N p : ℕ) : Set (ZMod N) :=
  {b | (p : ZMod N) * b = 0}

theorem main : ∀ N p : ℕ, 0 < N →
    (Even (N * p) → ∀ a a' : ℤ, (a : ZMod N) = (a' : ZMod N) → theta N p a = theta N p a') ∧
    (∀ a b : ℤ, theta N p (a + b) = theta N p a * theta N p b * monodromy N p a b) ∧
    (∀ a b : ℤ, monodromy N p a b = 1 ↔ (N : ℤ) ∣ (p : ℤ) * a * b) ∧
    Nat.card (transparent N p) = Nat.gcd N p ∧
    Nat.card (ZMod N ⧸ gaugeShift N p) = Nat.gcd N p ∧
    Nat.card (allowedB N p) = Nat.gcd N p ∧
    Nat.card (Fin 3 → ZMod N ⧸ gaugeShift N p) = Nat.card (Fin 3 → transparent N p) ∧
    Nat.card (Fin 3 → transparent N p) = Nat.gcd N p ^ 3 ∧
    (transparent N p = {0} ↔ Nat.gcd N p = 1) := by
  sorry

end OMA.S_mo_257932
