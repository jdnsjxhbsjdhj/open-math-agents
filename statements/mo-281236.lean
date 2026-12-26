import Mathlib

/-!
# Green functions versus Neron functions, in the discrete (metrized graph) model

Source: https://mathoverflow.net/questions/281236

The post asks why Arakelov theory uses Green functions rather than general Neron functions,
and what Hriljac means by: Green functions are explicit realizations of Neron functions, there
is no unique such family (it corresponds to a choice of metric), and one of them is better.

main proves the complete picture in the discrete model of a Riemann surface used at the
non-archimedean places of Arakelov theory: a finite connected weighted graph with Laplacian
(Delta f)(x) = sum over y of c(x, y) (f x - f y). For a normalizing measure mu (total mass 1)
a Green function satisfies Delta_y g(x, y) = delta_x(y) - mu(y) and sum over y of
mu(y) g(x, y) = 0. main states:
1. for every mu there is exactly one Green function g_mu;
2. g_mu is symmetric;
3. Neron property: for every principal divisor Delta f and every degree zero divisor E,
   the pairing of Delta f and E through g_mu is sum over y of E(y) f(y), the analogue of
   log |f| evaluated on E (Weil reciprocity form of a local Neron symbol);
4. on degree zero divisors the pairing does not depend on mu at all;
5. changing mu changes g by an explicit correction: g_mu(x, y) = g_nu(x, y) - H(x) - H(y) + K
   with H(x) = sum over z of mu(z) g_nu(x, z) and K = sum over z, w of mu(z) mu(w) g_nu(z, w).
So Green functions realize the Neron symbol, the whole family is parametrized by the
normalizing measure, and the measure only matters for divisors of nonzero degree.
-/

namespace OMA.S_mo_281236

/-- The Laplacian of the weighted graph with weights c on the finite vertex set X. -/
def laplacian {X : Type} [Fintype X] (c : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ y, c x y * (f x - f y)

/-- Symmetric nonnegative weights whose support graph is connected. -/
def IsConnectedWeights {X : Type} (c : X → X → ℝ) : Prop :=
  (∀ x y, c x y = c y x) ∧ (∀ x y, 0 ≤ c x y) ∧
    ∀ x y, Relation.ReflTransGen (fun a b => 0 < c a b) x y

/-- g is a Green function for the normalizing measure mu. -/
def IsGreen {X : Type} [Fintype X] [DecidableEq X] (c : X → X → ℝ) (μ : X → ℝ)
    (g : X → X → ℝ) : Prop :=
  (∀ x y, laplacian c (g x) y = (if y = x then 1 else 0) - μ y) ∧
    ∀ x, (∑ y, μ y * g x y) = 0

/-- The pairing of two divisors (real functions on X) through the kernel g. -/
def pairing {X : Type} [Fintype X] (g : X → X → ℝ) (D E : X → ℝ) : ℝ :=
  ∑ x, ∑ y, D x * E y * g x y

theorem main : ∀ (X : Type) [Fintype X] [DecidableEq X] (c : X → X → ℝ),
    IsConnectedWeights c →
    (∀ μ : X → ℝ, (∑ x, μ x) = 1 → ∃! g : X → X → ℝ, IsGreen c μ g) ∧
    (∀ (μ : X → ℝ) (g : X → X → ℝ), IsGreen c μ g → ∀ x y, g x y = g y x) ∧
    (∀ (μ : X → ℝ) (g : X → X → ℝ), IsGreen c μ g → ∀ f E : X → ℝ, (∑ y, E y) = 0 →
      pairing g (laplacian c f) E = ∑ y, E y * f y) ∧
    (∀ (μ ν : X → ℝ) (g h : X → X → ℝ), (∑ x, μ x) = 1 → (∑ x, ν x) = 1 →
      IsGreen c μ g → IsGreen c ν h → ∀ D E : X → ℝ, (∑ x, D x) = 0 → (∑ x, E x) = 0 →
      pairing g D E = pairing h D E) ∧
    (∀ (μ ν : X → ℝ) (g h : X → X → ℝ), (∑ x, μ x) = 1 → (∑ x, ν x) = 1 →
      IsGreen c μ g → IsGreen c ν h → ∀ x y, g x y =
        h x y - (∑ z, μ z * h x z) - (∑ z, μ z * h y z) + (∑ z, ∑ w, μ z * μ w * h z w)) := by
  sorry

end OMA.S_mo_281236
