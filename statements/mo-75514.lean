import Mathlib

/-!
# Tamagawa local volume factor and L-function normalization over a function field

Source: https://mathoverflow.net/questions/75514
Credit: @Kay0k1

For a reductive group G over a global function field K with constant field F_q and an unramified
prime p of degree n = [k : F_q] (so |k| = q^n), the local Tamagawa volume factor for a d-dimensional
torus T with Frobenius matrix F on X^*(T) is:
  |k|^{-d} * |T(k)| = q^{-n * d} * det(q^n * I_d - F) = det(I_d - q^{-n} * F) = L_p(1, chi_T)^{-1}.

The post asks why Oesterle appears to write q^{-n-d} * |G(k)| instead of |k|^{-d} * |G(k)|.
In fact, the correct normalization uses the product exponent q^{-n * d} = (q^n)^{-d} = |k|^{-d}
(with n = deg p and d = dim G, matching the number field formula identically).

We prove:
1. Exact determinant scaling identity: for any field K, any natural number d, any matrix
   F : Matrix (Fin d) (Fin d) K, and any nonzero r : K (standing for |k| = q^n),
     (r ^ d)⁻¹ * (r • 1 - F).det = (1 - r⁻¹ • F).det.
2. Split torus special case over Q: for q >= 2, n >= 1, and d : N,
     ((q : Q) ^ (n * d))⁻¹ * ((q : Q) ^ n - 1) ^ d = (1 - ((q : Q) ^ n)⁻¹) ^ d,
   and this local volume factor is strictly between 0 and 1 (for d >= 1).
3. Exact comparison between the true factor q^{-n * d} * (q^n - 1)^d and the misread factor
   q^{-n - d} * (q^n - 1)^d: for q >= 2, n >= 1, d >= 1, the two coincide if and only if
   n = 2 ∧ d = 2 (the unique positive solution to n * d = n + d).

Scope: exact determinant scaling identity, split torus Tamagawa factor identity, and exact
disagreement locus of q^{-n-d} vs q^{-n*d}. Does not define the Tamagawa measure on adelic groups
or the Langlands/Artin L-function Euler product globally.
-/

namespace OMA.S_mo_75514

open Matrix

theorem main :
    -- (1) Exact determinant scaling: |k|^{-d} * det(|k| * I_d - F) = det(I_d - |k|^{-1} * F)
    (∀ (K : Type) [Field K] (d : ℕ) (F : Matrix (Fin d) (Fin d) K) (r : K),
      r ≠ 0 →
      (r ^ d)⁻¹ * (r • (1 : Matrix (Fin d) (Fin d) K) - F).det =
        (1 - r⁻¹ • F).det) ∧
    -- (2) Split torus local Tamagawa factor over Q
    (∀ (q n d : ℕ), 2 ≤ q → 1 ≤ n →
      ((q : ℚ) ^ (n * d))⁻¹ * ((q : ℚ) ^ n - 1) ^ d = (1 - ((q : ℚ) ^ n)⁻¹) ^ d ∧
      (1 ≤ d → 0 < (1 - ((q : ℚ) ^ n)⁻¹) ^ d ∧ (1 - ((q : ℚ) ^ n)⁻¹) ^ d < 1)) ∧
    -- (3) Exact locus where q^{-n-d} * |T(k)| agrees with q^{-n*d} * |T(k)|
    (∀ (q n d : ℕ), 2 ≤ q → 1 ≤ n → 1 ≤ d →
      ((((q : ℚ) ^ (n + d))⁻¹ * ((q : ℚ) ^ n - 1) ^ d =
        ((q : ℚ) ^ (n * d))⁻¹ * ((q : ℚ) ^ n - 1) ^ d) ↔
      (n = 2 ∧ d = 2))) := by
  sorry

end OMA.S_mo_75514
