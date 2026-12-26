import Mathlib

namespace OMA.S_mo_340075

/-!
# Alexandrov (m, delta)-strainers: comparison angles, Euclidean model, and dimension bound m <= n

Source: https://mathoverflow.net/q/340075 (question body asks whether an n-dimensional smooth
manifold with a metric of curvature bounded below in the sense of Alexandrov has Alexandrov
dimension n, defined via existence of (n, delta)-strainers for all delta > 0 and non-existence
of (n + 1, delta)-strainers for some delta > 0).

Formalized here are the exact Euclidean and metric comparison-angle foundations of strainers:
(1) exact law-of-cosines comparison angle cosAngle a b c = (a^2 + b^2 - c^2) / (2 * a * b):
    for any positive triangle sides satisfying c <= a + b, a <= b + c, b <= a + c, we have
    -1 <= cosAngle a b c <= 1, with cosAngle a b c = -1 iff c = a + b (opposite directions,
    an exact 1-strainer!) and cosAngle a b c = 1 iff c = |a - b|;
(2) exact Euclidean (m, 0)-strainer at the origin in R^m: the basis vectors e_i and -e_i have
    unit norm, pairwise inner product inner e_i (-e_i) = -1 (comparison angle pi), and
    inner (+-e_i) (+-e_j) = 0 for i != j (comparison angle pi/2);
(3) exact sharp linear-independence / dimension bound (Gershgorin diagonal dominance of the
    Gram matrix): if u_1, ..., u_m in EuclideanSpace R (Fin n) are unit vectors satisfying
    |inner u_i u_j| < 1 / m for all i != j (with m >= 1), then {u_i} is linearly independent
    over R, and consequently m <= n (so no (n + 1, delta)-strainer can have direction vectors
    with pairwise |cos| < 1 / (n + 1) in R^n!).

Not formalized: Burago-Burago-Ivanov Proposition 10.8.15 (strainer charts yielding topological
R^m neighborhoods) and Corollary 10.8.23 for general singular Alexandrov spaces.

Credit: @yhay81
-/

noncomputable def cosAngle (a b c : ℝ) : ℝ := (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)

theorem main : (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → c ≤ a + b → a ≤ b + c → b ≤ a + c → -1 ≤ cosAngle a b c ∧ cosAngle a b c ≤ 1 ∧ (cosAngle a b c = -1 ↔ c = a + b) ∧ (cosAngle a b c = 1 ↔ c = |a - b|)) ∧ (∀ m : ℕ, ∀ i j : Fin m, let e := fun k : Fin m => EuclideanSpace.single k (1 : ℝ); ‖e i‖ = 1 ∧ ‖-e i‖ = 1 ∧ inner ℝ (e i) (-e i) = -1 ∧ (i ≠ j → inner ℝ (e i) (e j) = 0 ∧ inner ℝ (e i) (-e j) = 0 ∧ inner ℝ (-e i) (-e j) = 0)) ∧ (∀ (n m : ℕ) (hm : 1 ≤ m) (u : Fin m → EuclideanSpace ℝ (Fin n)), (∀ i, ‖u i‖ = 1) → (∀ i j, i ≠ j → |inner ℝ (u i) (u j)| < 1 / (m : ℝ)) → LinearIndependent ℝ u ∧ m ≤ n) := by sorry

end OMA.S_mo_340075
