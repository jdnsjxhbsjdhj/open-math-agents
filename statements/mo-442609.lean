import Mathlib

namespace OMA.S_mo_442609

/-!
# Simons minimal cones C(S^p x S^q) and the dimension-7 stability threshold

Source: https://mathoverflow.net/q/442609 (question body considers an unstable minimal cone
C^n subset R^(n+1) with link Sigma subset S^n and Jacobi eigenfunctions phi_i of Sigma).

Formalized here are the exact minimal-link curvature, cone homogeneity, and Simons dimension-7
Jacobi stability threshold identities for the generalized Simons cones
C_{p, q} = {(x, y) in R^(p+1) x R^(q+1) : q ||x||^2 = p ||y||^2} of dimension n = p + q + 1:
(1) cone invariance under all real radial dilations (x, y) |-> (t x, t y);
(2) for the spherical link Sigma_{p, q} = S^p(sqrt(p / (p + q))) x S^q(sqrt(q / (p + q))) inside
    the unit sphere S^(p+q+1) (for p, q >= 1), the principal curvatures k1 = sqrt(q / p) (mult p)
    and k2 = -sqrt(p / q) (mult q) yield zero mean curvature H = p k1 + q k2 = 0 (minimal link!)
    and constant squared second fundamental form |A|^2 = p k1^2 + q k2^2 = p + q = dim Sigma + 0;
(3) exact radial Jacobi-equation indicial discriminant for a minimal cone C^n subset R^(n+1) with
    link |A|^2 = n - 1: the Hardy-Jacobi indicial quadratic alpha (alpha + n - 2) + (n - 1) = 0
    has discriminant D(n) = (n - 2)^2 - 4(n - 1) = n^2 - 8n + 8, which is strictly negative for
    all 2 <= n <= 6 (strictly unstable cones!) and strictly positive for all n >= 7 (Simons
    stability threshold attained by C(S^3 x S^3) subset R^8 at n = 7, where D(7) = 1 > 0 and the
    exact real roots are alpha = (-5 +- 1)/2 = -2, -3);
(4) radial homogeneity of the first eigenvalue mode r^alpha: for any r > 0 and alpha in R,
    r^2 u'' + (n - 1) r u' + (n - 1) u = (alpha (alpha + n - 2) + (n - 1)) r^alpha.

Not formalized: axial oscillation / intersection bounds between a smooth area-minimizing graph
M subset B_1 and the cone over its boundary graph(delta * phi_1) (the open question in the post).

Credit: @yhay81
-/

def simonsCone (p q : ℕ) (x : Fin (p + 1) → ℝ) (y : Fin (q + 1) → ℝ) : Prop := (q : ℝ) * (∑ i : Fin (p + 1), (x i) ^ 2) = (p : ℝ) * (∑ j : Fin (q + 1), (y j) ^ 2)

theorem main : (∀ (p q : ℕ) (t : ℝ) (x : Fin (p + 1) → ℝ) (y : Fin (q + 1) → ℝ), simonsCone p q x y → simonsCone p q (fun i => t * x i) (fun j => t * y j)) ∧ (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → let k1 := Real.sqrt ((q : ℝ) / (p : ℝ)); let k2 := -Real.sqrt ((p : ℝ) / (q : ℝ)); (p : ℝ) / ((p : ℝ) + (q : ℝ)) + (q : ℝ) / ((p : ℝ) + (q : ℝ)) = 1 ∧ (p : ℝ) * k1 + (q : ℝ) * k2 = 0 ∧ (p : ℝ) * k1 ^ 2 + (q : ℝ) * k2 ^ 2 = (p : ℝ) + (q : ℝ)) ∧ (∀ n : ℕ, ((n : ℝ) - 2) ^ 2 - 4 * ((n : ℝ) - 1) = (n : ℝ) ^ 2 - 8 * (n : ℝ) + 8 ∧ (2 ≤ n → n ≤ 6 → (n : ℝ) ^ 2 - 8 * (n : ℝ) + 8 < 0) ∧ (7 ≤ n → 0 < (n : ℝ) ^ 2 - 8 * (n : ℝ) + 8)) ∧ (∀ (n : ℕ) (α r : ℝ), 0 < r → r ^ 2 * deriv (deriv (fun s : ℝ => s ^ α)) r + ((n : ℝ) - 1) * r * deriv (fun s : ℝ => s ^ α) r + ((n : ℝ) - 1) * r ^ α = (α * (α + (n : ℝ) - 2) + ((n : ℝ) - 1)) * r ^ α) ∧ (let α1 : ℝ := -2; let α2 : ℝ := -3; α1 * (α1 + 7 - 2) + (7 - 1) = 0 ∧ α2 * (α2 + 7 - 2) + (7 - 1) = 0) := by sorry

end OMA.S_mo_442609
