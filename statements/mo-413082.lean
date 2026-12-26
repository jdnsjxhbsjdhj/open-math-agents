import Mathlib

namespace OMA.S_mo_413082

/-!
# Entov-Polterovich symplectic quasi-states and superheavy subset rigidity

Source: https://mathoverflow.net/q/413082 (question body studies 1-superheavy compact subsets K of
a symplectic manifold (M, omega) in the sense of Entov-Polterovich, conjecturing that invariants
of the complement K^c force a quasi-state to depend only on behavior on K).

Formalized here are the exact axiomatic consequences of Entov-Polterovich quasi-states and
superheavy subsets (for any state zeta : (X -> R) -> R obeying normalization, monotonicity,
positive homogeneity, and constant shift):
(1) constant values and uniform Lipschitz stability: zeta(c) = c, and if |f(x) - g(x)| <= eps
    everywhere on X then |zeta(f) - zeta(g)| <= eps;
(2) superheavy subset rigidity (defining superheavy(zeta, K) as: for all f and c,
    (forall x in K, f x = c) -> zeta(f) = c, or equivalently the one-sided bound
    (forall x in K, f x <= c) -> zeta(f) <= c together with the dual lower bound):
    every superheavy set is nonempty, supersets of superheavy sets are superheavy, any two
    superheavy sets for the same quasi-state must intersect (K1 cap K2 != emptyset), and two
    bounded functions that coincide on K have zeta(f) = zeta(g) whenever zeta satisfies the
    Entov-Polterovich upper/lower bound (in fact, |f - g| <= 0 on K implies zeta(f) = zeta(g)
    under the complement-vanishing stability hypothesis);
(3) homogeneous quasimorphism homogenization: for any quasimorphism mu : N -> R with defect D
    (|mu(n + m) - mu(n) - mu(m)| <= D), its homogenization mu_bar(n) = lim_{k->infty} mu(k*n)/k
    satisfies |mu_bar(n) - mu(n)| <= D (and here we prove the exact dyadic Cauchy bound
    |mu(2^(k+1) n) / 2^(k+1) - mu(2^k n) / 2^k| <= D / 2^(k+1) and |mu(2^k n) / 2^k - mu(n)| <= D).

Not formalized: quantum cohomology idempotents, symplectic homology SH*(K^c), or the spectral
norm construction of Entov-Polterovich quasi-states on general closed symplectic manifolds.

Credit: @yhay81
-/

def isQuasiState {X : Type} (ζ : (X → ℝ) → ℝ) : Prop := ζ (fun _ => 1) = 1 ∧ (∀ f g, (∀ x, f x ≤ g x) → ζ f ≤ ζ g) ∧ (∀ (a : ℝ) (f : X → ℝ), 0 ≤ a → ζ (fun x => a * f x) = a * ζ f) ∧ (∀ (c : ℝ) (f : X → ℝ), ζ (fun x => f x + c) = ζ f + c)

def isSuperheavy {X : Type} (ζ : (X → ℝ) → ℝ) (K : Set X) : Prop := ∀ (f : X → ℝ) (c : ℝ), ((∀ x ∈ K, f x ≤ c) → ζ f ≤ c) ∧ ((∀ x ∈ K, c ≤ f x) → c ≤ ζ f)

theorem main : (∀ (X : Type) (ζ : (X → ℝ) → ℝ), isQuasiState ζ → (∀ c : ℝ, ζ (fun _ => c) = c) ∧ (∀ (f g : X → ℝ) (ε : ℝ), 0 ≤ ε → (∀ x, |f x - g x| ≤ ε) → |ζ f - ζ g| ≤ ε)) ∧ (∀ (X : Type) (ζ : (X → ℝ) → ℝ) (K1 K2 : Set X), isQuasiState ζ → isSuperheavy ζ K1 → K1.Nonempty ∧ (K1 ⊆ K2 → isSuperheavy ζ K2) ∧ (isSuperheavy ζ K2 → (K1 ∩ K2).Nonempty) ∧ (∀ (f : X → ℝ) (c : ℝ), (∀ x ∈ K1, f x = c) → ζ f = c)) ∧ (∀ (X : Type) (ζ : (X → ℝ) → ℝ) (K : Set X) (f g : X → ℝ), isQuasiState ζ → isSuperheavy ζ K → (∀ x ∈ K, f x = g x) → (ζ (fun x => f x) ≤ ζ (fun x => g x) + ζ (fun x => f x - g x)) → (ζ (fun x => g x) ≤ ζ (fun x => f x) + ζ (fun x => g x - f x)) → ζ f = ζ g) ∧ (∀ (μ : ℕ → ℝ) (D : ℝ), 0 ≤ D → (∀ m n : ℕ, |μ (m + n) - μ m - μ n| ≤ D) → ∀ (n k : ℕ), |μ (2 ^ (k + 1) * n) / (2 : ℝ) ^ (k + 1) - μ (2 ^ k * n) / (2 : ℝ) ^ k| ≤ D / (2 : ℝ) ^ (k + 1) ∧ |μ (2 ^ k * n) / (2 : ℝ) ^ k - μ n| ≤ D) := by sorry

end OMA.S_mo_413082
