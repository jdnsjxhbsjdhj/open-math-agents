import Mathlib

namespace OMA.S_mo_263934

/-!
# Symplectic surface fibrations: Thurston coupling, Riemann-Hurwitz bound, and J-tameness

Source: https://mathoverflow.net/q/263934 (question body considers a surface fibration pi : E -> B
with closed surfaces of genus g(B), g(F) >= 2, defines the Thurston symplectic form
Omega_K = omega + K pi^* vol_B for large K, considers Omega-tame J with pi_* o J = j o pi_*, and
notes that any embedded J-holomorphic curve C not contained in a fiber gives a branched cover
pi|_C : C -> B of genus g(C) >= 2 by Riemann-Hurwitz).

Formalized here are the exact algebraic, topological, and positivity identities of Thurston's
coupling construction:
(1) exact 4x4 skew-symmetric Thurston determinant formula: for every real matrix
    Omega_K = [[K + a, b, c], ...] given by a 4x4 skew matrix with horizontal entry a + K and
    vertical entry f, Pfaffian(Omega_K) = (K + a) * f - b * e + c * d and
    det(Omega_K) = ((K + a) * f - b * e + c * d)^2; hence whenever f != 0, Omega_K is nondegenerate
    for all K > |b * e - c * d| / |f| - a (and strictly positive Pfaffian for large K when f > 0);
(2) exact Riemann-Hurwitz genus lower bound: for any degree d >= 1 branched cover C -> B with
    g(B) >= 2 and total ramification R >= 0 satisfying 2 g(C) - 2 = d (2 g(B) - 2) + R, we have
    g(C) >= g(B) >= 2;
(3) exact Thurston tameness inequality (completing the square): given fiberwise positivity
    omega(v, J v) >= alpha * |v|^2 (alpha > 0), base positivity vol_B(h, j h) >= beta * |h|^2
    (beta > 0), and cross-term bound |omega_mix(h, v)| <= M * |h| * |v|, the coupled form
    Omega_K = omega + K pi^* vol_B satisfies Omega_K((h, v), J(h, v)) > 0 for every nonzero (h, v)
    whenever K > M^2 / (4 * alpha * beta) (with exact threshold positivity!).

Not formalized: global closedness d(Omega_K) = 0 from Thurston's patching argument,
Gromov compactness of J-holomorphic curves, or openness/genericity of U_L in J_{comp}.

Credit: @yhay81
-/

def skew4 (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, a, b, c], ![-a, 0, d, e], ![-b, -d, 0, f], ![-c, -e, -f, 0]]

theorem main : (∀ (a b c d e f K : ℝ), (skew4 (a + K) b c d e f).det = ((a + K) * f - b * e + c * d) ^ 2) ∧ (∀ (a b c d e f : ℝ), f ≠ 0 → ∃ K0 : ℝ, ∀ K : ℝ, K0 < K → (skew4 (a + K) b c d e f).det ≠ 0) ∧ (∀ (gC gB d R : ℕ), 2 ≤ gB → 1 ≤ d → 2 * gC - 2 = d * (2 * gB - 2) + R → 2 ≤ gC ∧ gB ≤ gC) ∧ (∀ (α β M K : ℝ), 0 < α → 0 < β → M ^ 2 < 4 * α * β * K → ∀ (h v : ℝ), (h ≠ 0 ∨ v ≠ 0) → 0 < α * v ^ 2 - M * |h| * |v| + K * β * h ^ 2) ∧ (∀ (α β M : ℝ), 0 < α → 0 < β → ∃ K0 : ℝ, ∀ K : ℝ, K0 < K → ∀ (h v : ℝ), (h ≠ 0 ∨ v ≠ 0) → 0 < α * v ^ 2 - M * |h| * |v| + K * β * h ^ 2) := by sorry

end OMA.S_mo_263934
