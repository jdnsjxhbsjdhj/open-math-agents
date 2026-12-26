/-
Degree 2 curves on a degree d hypersurface in P^{(2d+2)/3} and Aspinwall-Morrison 1/8

Source: https://mathoverflow.net/questions/198305
Using Kontsevich localization for degree-2 stable maps on a quintic threefold
(d = 5 in P^4) yields 609250 + 2875 / 8, where 2875 is the number of lines and
1/8 = 1/2^3 is the Aspinwall-Morrison double-cover contribution. The question
applies the same localization to a generic degree-d hypersurface in P^{(2d+2)/3},
such as an octic 5-fold (d = 8 in P^6), which expects a 1-dimensional family
of lines.

We formalize the exact virtual-dimension arithmetic for rational curves on
hypersurfaces X_d subset P^n and the Aspinwall-Morrison multiple-cover formula:
1. Virtual dimension of Mbar_{0,0}(X_d, k) for a degree-d hypersurface X_d in P^n:
     vdim(n, d, k) = (n - 4) + (n + 1 - d) * k.
   - Calabi-Yau condition (d = n + 1): vdim(n, n + 1, k) = n - 4 is independent
     of the curve degree k (and equals 0 precisely for CY 3-folds n = 4, d = 5!).
   - Degree-2 virtual-dimension-0 condition (vdim(n, d, 2) = 0):
       vdim(n, d, 2) = 0  <->  3 * n = 2 * d + 2
     (explaining the exact ambient projective space P^{(2d+2)/3}!).
   - Congruence and parametrization: 3 * n = 2 * d + 2 implies d % 3 = 2, and
     writing d = 3 * m + 5, n = 2 * m + 4 gives:
       vdim(lines, k = 1) = m
     (m = 0: quintic 3-fold in P^4 has 0-dim lines [2875 points!];
      m = 1: octic 5-fold in P^6 has 1-dim family of lines, matching the post!).
2. Aspinwall-Morrison multiple-cover formula and quintic degree-2 invariant:
   - Double-cover factor 1 / (2 : Q)^3 = 1 / 8;
   - Quintic degree-2 Gromov-Witten invariant:
       609250 + 2875 / 2^3 = 4876875 / 8;
   - General degree-2 Lambert/BPS relation: N_2 = n_2 + n_1 / 2^3 -> n_2 = N_2 - n_1 / 8.

Not formalized: Kontsevich torus-localization integral evaluating N_2 =
21553860841856 on a generic octic 5-fold in P^6 and excess intersection on
the 1-dimensional family of lines.

Conventions: dimensions and degrees live in Z and N; GW invariants live in Q.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_198305

/-- Virtual dimension of Mbar_{0,0}(X_d, k) for a degree-d hypersurface X_d in P^n. -/
def vdimHyp (n d k : ℤ) : ℤ :=
  (n - 4) + (n + 1 - d) * k

theorem main : (∀ (n k : ℤ), vdimHyp n (n + 1) k = n - 4 ∧ (vdimHyp n (n + 1) k = 0 ↔ n = 4)) ∧ (∀ (n d : ℤ), vdimHyp n d 2 = 0 ↔ 3 * n = 2 * d + 2) ∧ (∀ (n d : ℤ), 3 * n = 2 * d + 2 → d % 3 = 2 ∧ vdimHyp n d 1 = (d - 5) / 3) ∧ (vdimHyp 4 5 1 = 0 ∧ vdimHyp 6 8 1 = 1 ∧ vdimHyp 4 5 2 = 0 ∧ vdimHyp 6 8 2 = 0) ∧ ((1 : ℚ) / (2 : ℚ) ^ 3 = 1 / 8 ∧ (609250 : ℚ) + 2875 / (2 : ℚ) ^ 3 = 4876875 / 8 ∧ ∀ (N2 n2 n1 : ℚ), N2 = n2 + n1 / (2 : ℚ) ^ 3 → n2 = N2 - n1 / 8) := by sorry

end OMA.S_mo_198305
