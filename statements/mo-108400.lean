import Mathlib

/- Seiberg-Witten curves for product SU(2)^N linear quiver gauge theories via the
Witten-Gaiotto transformation. Over any field K of characteristic not equal to 2, this file
states four algebraic results: (1) completing the square identifies the Witten M-theory
equation for a single U(N) or SU(2) node with equation 2.10 from the post; (2) for a
general SU(2)^N linear quiver curve A(t) v^2 + B(t) v + C(t) = 0 with A, B, C of degree
at most N + 1, completing the square in v yields the hyperelliptic Gaiotto curve
x^2 = B(t)^2 - 4 A(t) C(t) of degree at most 2N + 2 (genus N when squarefree of full
degree, matching the rank of SU(2)^N); (3) at any simple root t0 of A(t), the double-pole
coefficient of the Gaiotto quadratic differential phi2(t) = (B^2 - 4 A C) / (4 A^2) equals
(B(t0) / (2 A'(t0)))^2, the squared mass parameter at the puncture; and (4) for pure
SU(2) (N = 1, L = 0) with nonzero scale Lambda, the quartic (z^2 - u)^2 - 4 Lambda^4
factors into two quadratics and has a repeated root over K if and only if u = 2 Lambda^2
or u = -2 Lambda^2, the monopole and dyon singularities. Analytic period integrals, BPS
spectra, and the physical realization of the quiver couplings are not formalized. -/
namespace OMA.S_mo_108400

open Polynomial

theorem main :
    ∀ (K : Type*) [Field K] (_h2 : (2 : K) ≠ 0),
      (∀ (N L : ℕ) (P : Polynomial K) (Λ : K) (m : Fin L → K) (z t : K),
        t ^ 2 - P.eval z * t + Λ ^ (2 * N - L) * ∏ i, (z + m i) = 0 ↔
          (2 * t - P.eval z) ^ 2 =
            P.eval z ^ 2 - 4 * Λ ^ (2 * N - L) * ∏ i, (z + m i)) ∧
      (∀ (N : ℕ) (A B C : Polynomial K),
        A.natDegree ≤ N + 1 → B.natDegree ≤ N + 1 → C.natDegree ≤ N + 1 →
        (B ^ 2 - 4 * A * C).natDegree ≤ 2 * N + 2 ∧
        (∀ t v : K, A.eval t ≠ 0 →
          (A.eval t * v ^ 2 + B.eval t * v + C.eval t = 0 ↔
            (2 * A.eval t * v + B.eval t) ^ 2 = (B ^ 2 - 4 * A * C).eval t))) ∧
      (∀ (A A1 B D : Polynomial K) (t0 : K),
        A = (X - C t0) * A1 → A1.eval t0 ≠ 0 →
        (B.eval t0 ^ 2 - 4 * A.eval t0 * D.eval t0) / (4 * A1.eval t0 ^ 2) =
          (B.eval t0 / (2 * A.derivative.eval t0)) ^ 2) ∧
      (∀ (u Λ : K),
        let f : Polynomial K := (X ^ 2 - C u) ^ 2 - C (4 * Λ ^ 4)
        f = (X ^ 2 - C (u + 2 * Λ ^ 2)) * (X ^ 2 - C (u - 2 * Λ ^ 2)) ∧
        (Λ ≠ 0 →
          ((∃ z : K, f.eval z = 0 ∧ f.derivative.eval z = 0) ↔
            u = 2 * Λ ^ 2 ∨ u = -2 * Λ ^ 2))) := by
  sorry

end OMA.S_mo_108400
