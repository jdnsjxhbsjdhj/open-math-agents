import Mathlib

/-!
# Trace–Determinant Rigidity for `2`-Dimensional Galois Representations

Source: https://mathoverflow.net/questions/308289 (question body on automorphy
of Galois representations attached to algebraic families of varieties over
number fields).

For any field `K` and matrices `A B : Matrix (Fin 2) (Fin 2) K`, this statement
formalizes three exact Frobenius-trace rigidity facts:
1. **Characteristic polynomial equals `X² - tr(A) X + det(A)`:** hence
   `A.charpoly = B.charpoly ↔ A.trace = B.trace ∧ A.det = B.det`.
2. **Conjugacy invariance of `(trace, det)`:** if `P * Q = 1` and `Q * P = 1`,
   then `(P * A * Q).trace = A.trace` and `(P * A * Q).det = A.det`.
3. **Determinant from traces of `A` and `A ^ 2`:**
   `2 * A.det = A.trace ^ 2 - (A ^ 2).trace` (so when `(2 : K) ≠ 0`, Frobenius
   traces `tr(ρ(Frob_p))` and `tr(ρ(Frob_p)^2)` uniquely determine `det(ρ(Frob_p))`
   and `charpoly(ρ(Frob_p))`).

What is not formalized: modularity/automorphy lifting theorems or families of
motives over moduli spaces of curves.

Credit: @yhay81
-/

namespace OMA.S_mo_308289

theorem main : (∀ (K : Type) [Field K] (A B : Matrix (Fin 2) (Fin 2) K), A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det ∧ (A.charpoly = B.charpoly ↔ A.trace = B.trace ∧ A.det = B.det)) ∧ (∀ (K : Type) [Field K] (A P Q : Matrix (Fin 2) (Fin 2) K), P * Q = 1 → Q * P = 1 → (P * A * Q).trace = A.trace ∧ (P * A * Q).det = A.det) ∧ (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K), 2 * A.det = A.trace ^ 2 - (A ^ 2).trace) := by sorry

end OMA.S_mo_308289
