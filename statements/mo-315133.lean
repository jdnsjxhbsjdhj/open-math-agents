import Mathlib

namespace OMA.S_mo_315133

/-!
# Barden's simply-connected 5-manifolds: invariant-factor uniqueness, boundary connect sum, and duality

Source: https://mathoverflow.net/q/315133 (question body recalls Barden's 1965 classification of
simply-connected 5-manifolds X_{j, k_1, ..., k_n} = X_j # M_{k_1} # ... # M_{k_n} with 1 < k_i and
k_i | k_{i+1}, together with the boundary connected sum A + B satisfying d(A + B) = dA # dB).

Formalized here are the exact algebraic and Euler-characteristic identities:
(1) divisibility-chain bounds and uniqueness: for any list ks : List N satisfying isDivChain
    (all entries > 1 and consecutive divisibility k_i | k_{i+1}), total torsion order satisfies
    2^{ks.length} <= ks.prod, every common divisor p of all entries satisfies p^{ks.length} | ks.prod,
    and the prefix-product list prefProd ks uniquely determines ks;
(2) exact boundary connected sum Euler characteristic: gluing two n-manifolds with boundary along
    D^{n-1} (chi(D^{n-1}) = 1) gives chi(A + B) = chi(A) + chi(B) - 1, and on the closed
    (n-1)-dimensional boundary d(A + B) = dA # dB gives
    chi(d(A + B)) = chi(dA) + chi(dB) - (1 + (-1)^{n-1}) (so -2 for n = 5 and 0 for n = 4!);
(3) exact closed 5-manifold Poincaré duality vanishing: for any Betti numbers b_0, b_1, b_2 : Z
    with b_{5-i} = b_i, chi(M^5) = b_0 - b_1 + b_2 - b_2 + b_1 - b_0 = 0!
(4) exact Barden summand count for X_j # M_{k_1} # ... # M_{k_n}: H_2 has rank 0 (for j = 0)
    and torsion Z/k_1 oplus Z/k_1 oplus ... oplus Z/k_n oplus Z/k_n, whose cardinality is
    (prod k_i)^2 = (ks.prod)^2, and if a prime p divides k_1 then p^2 divides |Tors H_2| for
    every summand (hence p^{2*n} | (ks.prod)^2).

Not formalized: Barden's diffeomorphism classification theorem for simply-connected 5-manifolds.

Credit: @yhay81
-/

def isDivChain : List ℕ → Prop
  | [] => True
  | [k] => 1 < k
  | k1 :: k2 :: rest => 1 < k1 ∧ k1 ∣ k2 ∧ isDivChain (k2 :: rest)

def prefProd : List ℕ → List ℕ
  | [] => []
  | k :: rest => k :: (prefProd rest).map (k * ·)

def bdConnSumChi (cA cB : ℤ) : ℤ := cA + cB - 1

def connSumChi (n : ℕ) (cA cB : ℤ) : ℤ := cA + cB - (1 + (-1 : ℤ) ^ (n - 1))

theorem main : (∀ ks : List ℕ, isDivChain ks → 2 ^ ks.length ≤ ks.prod ∧ (∀ x ∈ ks, 1 < x) ∧ (∀ (p : ℕ), (∀ x ∈ ks, p ∣ x) → p ^ ks.length ∣ ks.prod)) ∧ (∀ (ks1 ks2 : List ℕ), isDivChain ks1 → isDivChain ks2 → prefProd ks1 = prefProd ks2 → ks1 = ks2) ∧ (∀ (cA cB : ℤ), bdConnSumChi cA cB = cA + cB - 1 ∧ connSumChi 5 cA cB = cA + cB - 2 ∧ connSumChi 4 cA cB = cA + cB) ∧ (∀ (b0 b1 b2 : ℤ), b0 - b1 + b2 - b2 + b1 - b0 = 0) ∧ (∀ (ks : List ℕ) (p : ℕ), isDivChain ks → (∀ h : ks ≠ [], p ∣ ks.head h) → p ^ (2 * ks.length) ∣ ks.prod ^ 2) := by sorry

end OMA.S_mo_315133
