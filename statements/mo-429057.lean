import Mathlib

namespace OMA.S_mo_429057

/-!
# Fredholm integral equation with linear factors: affine inverse singularity words and visibility

Source: https://mathoverflow.net/q/429057 (question body considers the Fredholm equation
f(x) = lambda * int prod (y - l_i(x))^{alpha_i} f(y) dy with affine maps l_i(x) = a_i x + b_i,
and states Lemma 1: singularities lie at iterated preimages l_{i_n}^{-1} o ... o l_{i_1}^{-1}(x_{ij})
where l_i(x_{ij}) = l_j(x_{ij}), and Lemma 2: finite visibility in bounded balls).

Formalized here are the exact algebraic and metric properties of the iterated inverse affine maps:
(1) exact pairwise coincidence point x_{ij} = (b_j - b_i) / (a_i - a_j) for a_i != a_j:
    l_i(x) = l_j(x) <-> x = x_{ij}, and symmetry x_{ij} = x_{ji};
(2) exact affine inverse law for l(a, b, x) = a * x + b (a != 0): two-sided inverse
    lInv(a, b, y) = (y - b) / a, and exact word-reversal pullback equivalence:
    x = invWord ws p <-> applyWord ws x = p for any word ws of invertible affine maps;
(3) exact singularity-pullback characterization (Lemma 1 mechanism): x = invWord ws (x_{ij}) iff
    l_i(applyWord ws x) = l_j(applyWord ws x);
(4) exact fixed-point distance scaling (Lemma 2 mechanism): for a != 1, a != 0, and fixed point
    x_* = b / (1 - a), |lInv^n(y) - x_*| = |y - x_*| / |a|^n, so for 0 < |a| < 1 and y != x_*
    the distance |lInv^n(y) - x_*| -> +infty as n -> +infty (hence only finitely many iterates lie
    in any ball B(x_*, R)!).

Not formalized: analytic continuation of Fredholm contour integrals or profinite Riemann surface
branching structure.

Credit: @yhay81
-/

universe u

def aff {K : Type u} [Field K] (p : K × K) (x : K) : K := p.1 * x + p.2
def affInv {K : Type u} [Field K] (p : K × K) (y : K) : K := (y - p.2) / p.1

def applyWord {K : Type u} [Field K] : List (K × K) → K → K
  | [], x => x
  | p :: ps, x => applyWord ps (aff p x)

def invWord {K : Type u} [Field K] : List (K × K) → K → K
  | [], y => y
  | p :: ps, y => affInv p (invWord ps y)

theorem main : (∀ (K : Type u) [Field K] (p q : K × K) (x : K), p.1 ≠ q.1 → ((aff p x = aff q x ↔ x = (q.2 - p.2) / (p.1 - q.1)) ∧ (q.2 - p.2) / (p.1 - q.1) = (p.2 - q.2) / (q.1 - p.1))) ∧ (∀ (K : Type u) [Field K] (ws : List (K × K)) (x y : K), (∀ p ∈ ws, p.1 ≠ 0) → (applyWord ws (invWord ws y) = y ∧ invWord ws (applyWord ws x) = x ∧ (x = invWord ws y ↔ applyWord ws x = y))) ∧ (∀ (K : Type u) [Field K] (ws : List (K × K)) (p q : K × K) (x : K), (∀ r ∈ ws, r.1 ≠ 0) → p.1 ≠ q.1 → (x = invWord ws ((q.2 - p.2) / (p.1 - q.1)) ↔ aff p (applyWord ws x) = aff q (applyWord ws x))) ∧ (∀ (a b y : ℝ), a ≠ 0 → a ≠ 1 → let xstar := b / (1 - a); (∀ n : ℕ, |(affInv (a, b))^[n] y - xstar| = |y - xstar| / |a| ^ n) ∧ (|a| < 1 → y ≠ xstar → Filter.Tendsto (fun n : ℕ => |(affInv (a, b))^[n] y - xstar|) Filter.atTop Filter.atTop)) := by sorry

end OMA.S_mo_429057
