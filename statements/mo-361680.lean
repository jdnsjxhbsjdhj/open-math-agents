import Mathlib

namespace OMA.S_mo_361680

/-!
# SL(n, C)-opers and n-th order differential operators: degree sum, companion matrix, and Wronskian

Source: https://mathoverflow.net/q/361680 (question body defines an SL(n, C)-oper on a compact
Riemann surface Sigma as a rank-n bundle E with det E = O, filtration 0 = F^0 subset ... subset
F^n = E, and Griffiths-transverse non-degenerate connection nabla, giving F^1 = K^{(n-1)/2} and
an equivalent n-th order differential operator P : Omega^{(-n+1)/2} -> Omega^{(n-1)/2}).

Formalized here are the exact bundle-degree, companion-matrix, trace, and SL(2)-oper identities:
(1) exact trivial-determinant degree sum for the oper graded pieces gr^i = K^{(n+1)/2 - i}
    (i = 1, ..., n): sum_{i=1}^n ((n + 1) / 2 - i) = 0, with first piece (n - 1) / 2 and last
    piece -(n - 1) / 2 (confirming det E = O and P : K^{-(n-1)/2} -> K^{(n-1)/2});
(2) exact n = 2 SL(2, C)-oper companion-matrix / Schrodinger ODE equivalence:
    for A(q) = [[0, 1], [-q, 0]], trace A(q) = 0 (so A(q) lies in sl_2!), A(q) * (y, y') =
    (y', -q y) (so (y, y')' = A(q) (y, y') iff y'' + q y = 0!), and for any two solutions
    y_1, y_2 of y'' + q y = 0 their Wronskian W = y_1 y_2' - y_1' y_2 is constant (W' = 0!);
(3) exact n-th order companion matrix C_P for a monic differential operator
    P = d^n + sum_{j=0}^{n-1} a_j d^j (n >= 2):
    - trace(C_P) = -a_{n-1} (hence C_P takes values in sl_n iff the subleading coefficient
      a_{n-1} vanishes — the exact SL(n)-oper normalization!);
    - C_P applied to the jet vector (y, y', ..., y^{(n-1)}) equals (y', ..., y^{(n-1)},
      -sum_{j=0}^{n-1} a_j y^{(j)}).

Not formalized: global gluing of local differential operators via D-modules (Beilinson-Drinfeld,
Wentworth) or non-vanishing principal symbol conditions on Riemann surfaces.

Credit: @yhay81
-/

def compMat2 (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![-q, 0]]

def compMatN (n : ℕ) (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0)
    else -a j

theorem main : (∀ n : ℕ, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (((n : ℚ) + 1) / 2 - (i : ℚ))) = 0 ∧ ((n : ℚ) + 1) / 2 - 1 = ((n : ℚ) - 1) / 2 ∧ ((n : ℚ) + 1) / 2 - (n : ℚ) = -(((n : ℚ) - 1) / 2)) ∧ (∀ q : ℂ, Matrix.trace (compMat2 q) = 0 ∧ ∀ y y' : ℂ, (compMat2 q).mulVec ![y, y'] = ![y', -q * y]) ∧ (∀ (q y1 y2 : ℝ → ℝ), (∀ z, DifferentiableAt ℝ y1 z ∧ DifferentiableAt ℝ y2 z ∧ DifferentiableAt ℝ (deriv y1) z ∧ DifferentiableAt ℝ (deriv y2) z) → (∀ z, deriv (deriv y1) z + q z * y1 z = 0 ∧ deriv (deriv y2) z + q z * y2 z = 0) → ∀ z, y1 z * deriv y2 z - deriv y1 z * y2 z = y1 0 * deriv y2 0 - deriv y1 0 * y2 0) ∧ (∀ (n : ℕ) (a : Fin n → ℂ) (hn : 1 ≤ n), Matrix.trace (compMatN n a) = -a ⟨n - 1, by omega⟩ ∧ (Matrix.trace (compMatN n a) = 0 ↔ a ⟨n - 1, by omega⟩ = 0)) ∧ (∀ (n : ℕ) (a v : Fin n → ℂ) (i : Fin n), (compMatN n a).mulVec v i = if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else -∑ j : Fin n, a j * v j) := by sorry

end OMA.S_mo_361680
