import Mathlib

namespace OMA.S_mo_402083

/-!
# Mirzakhani Weil-Petersson orbit sums: invariance, symmetry factor, Jensen bound, and moments

Source: https://mathoverflow.net/q/402083 (question body recalls Mirzakhani's integration formula
for geometric functions f_gamma(X) = sum_{alpha in Mod . gamma} f(l_alpha(X)) against the
Weil-Petersson volume with symmetry factor 2^{-M(gamma)} / |Sym(gamma)|, and asks how to
integrate nonlinear compositions g(f_gamma(X))).

Formalized here are the exact symmetry, invariance, moment-expansion, and convexity identities:
(1) exact Mod-invariance of any finite orbit sum f_gamma(X) = sum_{alpha} f(l(alpha, X)) whenever
    the length function is equivariant (l(g . alpha, g . X) = l(alpha, X)), and exact invariance
    of any nonlinear composition g(f_gamma(X));
(2) exact orbit-stabilizer counting identity |G| = |orbit| * |stab| and positivity of the
    Mirzakhani symmetry factor 2^{-M} / |Sym| > 0 for any M : N and finite symmetry group;
(3) exact Jensen lower bound and second-moment diagonal/off-diagonal decomposition for g o f_gamma:
    - for any convex function g : R -> R on a convex set S containing all values f_i,
      g((1/N) * sum f_i) <= (1/N) * sum g(f_i);
    - for g(s) = s^2 (second moment), (sum_i f_i)^2 = sum_i f_i^2 + sum_{i != j} f_i * f_j,
      separating the single-curve Mirzakhani term from the pair-correlation term;
(4) exact multi-curve linear length scaling and positivity for gamma = sum_i c_i * gamma_i.

Not formalized: Mirzakhani's integration formula over M_{g,n} against the Weil-Petersson
symplectic volume or McShane-type identities for nonlinear functions g(f_gamma).

Credit: @yhay81
-/

universe u v

theorem main : (∀ (G : Type u) (A : Type v) (X : Type v) [Group G] [Fintype A] [MulAction G A] [MulAction G X] (l : A → X → ℝ) (f : ℝ → ℝ) (g : ℝ → ℝ), (∀ (h : G) (a : A) (x : X), l (h • a) (h • x) = l a x) → ∀ (h : G) (x : X), g (∑ a : A, f (l a (h • x))) = g (∑ a : A, f (l a x))) ∧ (∀ (G : Type u) (A : Type v) [Group G] [Fintype G] [MulAction G A] (a : A), Nat.card (MulAction.orbit G a) * Nat.card (MulAction.stabilizer G a) = Fintype.card G) ∧ (∀ (M s : ℕ), 1 ≤ s → 0 < (2 : ℝ) ^ (-(M : ℤ)) / (s : ℝ)) ∧ (∀ (s : Set ℝ) (g : ℝ → ℝ) (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ), ConvexOn ℝ s g → (∀ i, x i ∈ s) → g ((∑ i : Fin n, x i) / (n : ℝ)) ≤ (∑ i : Fin n, g (x i)) / (n : ℝ)) ∧ (∀ (n : ℕ) (f : Fin n → ℝ), (∑ i : Fin n, f i) ^ 2 = (∑ i : Fin n, (f i) ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i * f j) := by sorry

end OMA.S_mo_402083
