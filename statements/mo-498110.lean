import Mathlib

/-
MathOverflow 498110: w_n^0 = iota_n and w_n^k = P_*(w_(2n+1)^(k-1)), where P is the Whitehead map of
the EHP sequence.  Is this a known family, and is w_n^k = 0 for k > 0 only when n = 1, 3, 7?

The statement computes the family on the E1 level of the unstable Adams (algebraic EHP) spectral
sequence, where the sphere S^n is modelled by the subcomplex L(n) of the mod 2 lambda algebra and
P is x to d(lam_n x) for x a cycle of L(2n+1).
(1) Degrees.  w_n^k lies in pi_q(S^n) with q = deg k n, where deg 0 n = n and
    deg (k+1) n = deg k (2n+1) - 2.  In closed form deg k n + 2k + 1 = 2^k (n+1).  For n >= 2 and
    k >= 2 this is neither n nor 2n - 1, so by Serre's theorem w_n^k is a torsion class; only
    w_n^1 = [iota_n, iota_n] with n even can have infinite order.
(2) Let L be any ring of characteristic 2 with elements lam_i and an additive d with the Leibniz rule,
    d d = 0 and the differential of the lambda algebra
    d(lam_n) = sum over j >= 1 of C(n-j, j) lam_(n-j) lam_(j-1).
    Then the algebraic family is a product of Whitehead squares:
    W k n = d(lam_n) d(lam_(2n+1)) ... d(lam_(2^(k-1)(n+1)-1)), and all W k n are cycles.
(3) If n + 1 is a power of 2 then W k n = 0 for every k >= 1.  So for n = 15, 31, ... the mod 2
    lambda algebra does not see w_n^k in filtration 2k.
(4) If the admissible products lam_a lam_b, b <= 2a, are linearly independent (true in the lambda
    algebra) then W 1 n = 0 if and only if n + 1 is a power of 2; otherwise every factor of the
    product W k n is nonzero.
(5) With the lambda relation lam_0 lam_3 = lam_2 lam_1 one gets W 2 2 = lam_1 lam_2 lam_1 lam_1.
(6) Vanishing passes down the recursion, but the zeros at 1, 3, 7 force no others:
    if n >= 1 and 2^i (n+1) - 1 is in {1, 3, 7} for some i then n is in {1, 3, 7}.

Caveats: the lambda algebra model of the EHP sequence and Serre's theorem are quoted.  The products
are computed on the chain level; nonvanishing of W k n in the homology of L(n) for k >= 2 and the
refined question on homotopy classes are not settled.  Odd primes are not treated.
-/

namespace OMA.S_mo_498110

/-- Dimension of the homotopy group containing w_n^k, as an integer. -/
def deg : ℕ → ℕ → ℤ
  | 0, n => n
  | k + 1, n => deg k (2 * n + 1) - 2

/-- The algebraic Whitehead family: start with 1 and iterate x to d(lam_n x). -/
def W {L : Type} [Ring L] (lam : ℕ → L) (d : L →+ L) : ℕ → ℕ → L
  | 0, _ => 1
  | k + 1, n => d (lam n * W lam d k (2 * n + 1))

/-- The differential of the lambda algebra on a generator. -/
def dgen {L : Type} [Ring L] (lam : ℕ → L) (n : ℕ) : L :=
  ∑ j ∈ Finset.Icc 1 n, ((n - j).choose j : L) * (lam (n - j) * lam (j - 1))

theorem main :
    (∀ k n : ℕ, deg k n + 2 * k + 1 = 2 ^ k * (n + 1) ∧
      (2 ≤ n → 2 ≤ k → deg k n ≠ n ∧ deg k n ≠ 2 * n - 1)) ∧
    (∀ (L : Type) [Ring L] [Algebra (ZMod 2) L] (lam : ℕ → L) (d : L →+ L),
      (∀ x y, d (x * y) = d x * y + x * d y) → (∀ x, d (d x) = 0) →
      (∀ n, d (lam n) = dgen lam n) →
      (∀ k n, d (W lam d k n) = 0 ∧ W lam d k n =
        ((List.range k).map fun i => dgen lam (2 ^ i * (n + 1) - 1)).prod) ∧
      (∀ m k n, n + 1 = 2 ^ m → 1 ≤ k → W lam d k n = 0) ∧
      (LinearIndependent (ZMod 2)
          (fun p : {p : ℕ × ℕ // p.2 ≤ 2 * p.1} => lam p.1.1 * lam p.1.2) →
        ∀ n, (W lam d 1 n = 0 ↔ ∃ m, n + 1 = 2 ^ m) ∧
          ((¬ ∃ m, n + 1 = 2 ^ m) → ∀ i, dgen lam (2 ^ i * (n + 1) - 1) ≠ 0)) ∧
      (lam 0 * lam 3 = lam 2 * lam 1 → W lam d 2 2 = lam 1 * lam 2 * lam 1 * lam 1)) ∧
    (∀ n i : ℕ, 1 ≤ n → 2 ^ i * (n + 1) - 1 ∈ ({1, 3, 7} : Set ℕ) → n ∈ ({1, 3, 7} : Set ℕ)) := by
  sorry

end OMA.S_mo_498110
