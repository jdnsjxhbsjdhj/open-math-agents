import Mathlib

namespace OMA.S_mo_279678

/-!
# Pseudo-Anosov lift drift spread: deck-shift invariance, subadditivity, and Fekete growth rate

Source: https://mathoverflow.net/q/279678 (question body defines N(p) = sup{n : H^n D intersect
psi_tilde^p(D) != empty} - inf{n : H^n D intersect psi_tilde^p(D) != empty} for a lift psi_tilde
of a pseudo-Anosov map to a Z-fold cover, and comment [C1] notes that two lifts differ by a power
of the deck transformation H so N(p) is well defined).

Formalized here are the exact algebraic and asymptotic properties of N(p):
(1) exact deck-shift invariance (confirming comment [C1]): for any nonempty finite set S in Z and
    any deck shift k in Z, spread(S + k) = spread(S), where spread(S) = max(S) - min(S) >= 0;
(2) exact subadditivity under Minkowski sum composition: for any nonempty finite sets A, B, C in Z
    with C subset A + B, we have spread(C) <= spread(A) + spread(B);
(3) existence of the asymptotic growth rate lim_{p -> infty} N(p) / p via Fekete's lemma: for any
    nonnegative subadditive sequence N : N -> R (N(p + q) <= N(p) + N(q)), there exists L >= 0
    such that N(p) / p -> L and L <= N(p) / p for every p >= 1;
(4) concrete hyperbolic Anosov matrix witness M = [[2, 1], [1, 1]] in SL_2(Z): det(M) = 1,
    tr(M) = 3, and dominant eigenvalue phi^2 = (3 + sqrt(5)) / 2 > 1 with exact characteristic
    root equation lam^2 - 3 lam + 1 = 0.

Not formalized: computation of lim_{p -> infty} N(p) / p from the Thurston fibered face norm of
the mapping torus M.

Credit: @yhay81
-/

def zSpread (S : Finset ℤ) (hS : S.Nonempty) : ℤ := S.max' hS - S.min' hS

theorem main : (∀ (S : Finset ℤ) (hS : S.Nonempty) (k : ℤ), 0 ≤ zSpread S hS ∧ zSpread (S.image (fun n => n + k)) (hS.image _) = zSpread S hS) ∧ (∀ (A B C : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty), (∀ c ∈ C, ∃ a ∈ A, ∃ b ∈ B, c = a + b) → zSpread C hC ≤ zSpread A hA + zSpread B hB) ∧ (∀ (N : ℕ → ℝ), (∀ p : ℕ, 0 ≤ N p) → (∀ p q : ℕ, N (p + q) ≤ N p + N q) → ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (fun p : ℕ => N p / (p : ℝ)) Filter.atTop (nhds L) ∧ ∀ p : ℕ, 0 < p → L ≤ N p / (p : ℝ)) ∧ (let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![1, 1]]; let lam : ℝ := (3 + Real.sqrt 5) / 2; M.det = 1 ∧ M.trace = 3 ∧ 1 < lam ∧ lam ^ 2 - 3 * lam + 1 = 0) := by sorry

end OMA.S_mo_279678
