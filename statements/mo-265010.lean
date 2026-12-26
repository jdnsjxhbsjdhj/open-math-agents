import Mathlib

namespace OMA.S_mo_265010

/-!
# Atiyah-Schmid Dirac index density: Weyl dimension polynomiality and Chern character homogeneity

Source: https://mathoverflow.net/q/265010 (question body discusses Atiyah-Schmid 1977,
A Geometric Construction of the Discrete Series for Semisimple Lie Groups, p. 12 and p. 14:
the Dirac index density C(V) on Gamma \ G / K depends polynomially on the highest weight mu
of the K-representation V, via the Weyl character formula and relations between characters and
characteristic classes).

Formalized here are the exact Weyl-dimension, Casimir, Vandermonde-antisymmetry, and
Chern-character polynomiality identities:
(1) exact SU(2) / A_1 Weyl dimension and Casimir formulas in shifted weight lam = mu + 1:
    dim V_mu = mu + 1 = lam, C_2(mu) = mu * (mu + 2) = lam^2 - 1, and Weyl reflection
    lam |-> -lam negates dim and fixes C_2;
(2) exact SU(3) / A_2 Weyl dimension formula dim V(a, b) = (a + 1)(b + 1)(a + b + 2) / 2:
    integrality (2 divides the numerator for all a, b : N), duality symmetry, exact values at
    (0, 0), (1, 0), (1, 1), and polynomiality in (a, b) over Q;
(3) exact A_{n-1} Weyl numerator Vandermonde Delta(lam) = prod_{i < j} (lam_i - lam_j):
    antisymmetry under swapping any two indices i < j, and positivity at the Weyl vector
    rho(i) = n - 1 - i (with exact values 1, 2, 12 for n = 2, 3, 4);
(4) exact Chern character degree-m polynomial ch_m(w) = (1/m!) * sum_j (w_j)^m:
    degree-m homogeneity ch_m(t * w) = t^m * ch_m(w), constant term ch_0(w) = d, and exact
    multiplicativity identity ch(w1 ++ w2) = ch(w1) + ch(w2) (additivity on direct sums).

Not formalized: the Atiyah-Singer / Atiyah-Schmid index theorem on locally symmetric spaces
Gamma \ G / K or Harish-Chandra discrete series characters.

Credit: @yhay81
-/

universe u

def weylVandermonde {R : Type u} [CommRing R] (n : ℕ) (lam : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j : Fin n, if i.val < j.val then lam i - lam j else 1

def rhoVec (n : ℕ) (i : Fin n) : ℚ := (n : ℚ) - 1 - (i.val : ℚ)

def chDeg (d m : ℕ) (w : Fin d → ℚ) : ℚ :=
  (∑ j : Fin d, (w j) ^ m) / (Nat.factorial m : ℚ)

def a2Dim (a b : ℕ) : ℕ := (a + 1) * (b + 1) * (a + b + 2) / 2

theorem main : (∀ μ : ℤ, let lam := μ + 1; (μ * (μ + 2) = lam ^ 2 - 1 ∧ (-lam) ^ 2 - 1 = lam ^ 2 - 1 ∧ (-lam) - 1 = -(μ + 2))) ∧ (∀ a b : ℕ, 2 ∣ (a + 1) * (b + 1) * (a + b + 2) ∧ (a2Dim a b : ℚ) = ((a : ℚ) + 1) * ((b : ℚ) + 1) * ((a : ℚ) + (b : ℚ) + 2) / 2 ∧ a2Dim a b = a2Dim b a ∧ a2Dim 0 0 = 1 ∧ a2Dim 1 0 = 3 ∧ a2Dim 1 1 = 8) ∧ (∀ (n : ℕ), 0 < weylVandermonde n (rhoVec n)) ∧ (weylVandermonde 2 (rhoVec 2) = 1 ∧ weylVandermonde 3 (rhoVec 3) = 2 ∧ weylVandermonde 4 (rhoVec 4) = 12) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ) (lam : Fin n → R) (p q : Fin n), p.val < q.val → weylVandermonde n (lam ∘ Equiv.swap p q) = -weylVandermonde n lam) ∧ (∀ (d m : ℕ) (t : ℚ) (w : Fin d → ℚ), chDeg d m (fun j => t * w j) = t ^ m * chDeg d m w ∧ chDeg d 0 w = (d : ℚ)) ∧ (∀ (d₁ d₂ m : ℕ) (w₁ : Fin d₁ → ℚ) (w₂ : Fin d₂ → ℚ), chDeg (d₁ + d₂) m (Fin.append w₁ w₂) = chDeg d₁ m w₁ + chDeg d₂ m w₂) := by sorry

end OMA.S_mo_265010
