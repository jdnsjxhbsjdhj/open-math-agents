/-
Hodge numbers of non-commutative varieties: HKR Hochschild sums and Clifford C_0 rank

Source: https://mathoverflow.net/questions/203506
Given a non-commutative variety (X, A) (such as a quadric fibration with the
even part C_0 of the Clifford algebra), the question asks how to define Hodge
numbers. A comment points out that one can define Hochschild (co)homology
HH_k of the derived category and interpret its ranks as sums of Hodge numbers
(via the Hochschild-Kostant-Rosenberg decomposition HH_k ≅ ⨁_{q - p = k} H^{p,q}).

We formalize the exact algebraic and combinatorial theorems behind both HKR
and the even Clifford algebra rank:
1. HKR Hochschild-rank functional hhRank h k = ∑_{0 ≤ p, q ≤ n, q - p = k} h p q:
   - Hodge symmetry h p q = h q p implies HKR symmetry hhRank h (-k) = hhRank h k.
   - Total dimension conservation: ∑_{k = -n}^n hhRank h k = ∑_{0 ≤ p, q ≤ n} h p q
     (so total HH_* rank equals total Betti cohomology rank!).
   - Topological Euler characteristic conservation:
     ∑_{k = -n}^n (-1)^k hhRank h k = ∑_{0 ≤ p, q ≤ n} (-1)^{p + q} h p q
     (since (q : ℤ) - p ≡ q + p (mod 2)!).
2. Explicit projective-space and curve checks:
   - For P^n (h p q = δ_{p,q}), hhRank h 0 = n + 1 and hhRank h k = 0 for k ≠ 0,
     with Euler characteristic n + 1.
   - For a smooth genus-g curve (h 0 0 = h 1 1 = 1, h 1 0 = h 0 1 = g),
     hhRank = (g, 2, g) for k = (-1, 0, 1), total rank 2g + 2, Euler 2 - 2g.
3. Even Clifford algebra C_0(Q) rank identity (Kuznetsov's quadric fibration):
   For any rank r >= 1, the binomial splitting of the exterior/Clifford basis
   gives ∑_{even j ≤ r} C(r, j) = ∑_{odd j ≤ r} C(r, j) = 2^{r - 1}, summing to 2^r!

Not formalized: proving the HKR quasi-isomorphism for smooth schemes or
Kuznetsov's semiorthogonal decomposition for quadric fibrations.

Conventions: Hodge numbers h : ℕ → ℕ → ℤ; Hochschild index k : ℤ; parity
weights via (-1 : ℤ) ^ (k.natAbs) and (-1 : ℤ) ^ (p + q).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_203506

/-- HKR Hochschild homology rank HH_k = ∑_{0 ≤ p, q ≤ n, q - p = k} h(p, q). -/
def hhRank (n : ℕ) (h : ℕ → ℕ → ℤ) (k : ℤ) : ℤ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun pq => (pq.2 : ℤ) - (pq.1 : ℤ) = k)).sum (fun pq => h pq.1 pq.2)

/-- Hodge diamond of P^n: h^{p,q} = 1 if p = q ≤ n else 0. -/
def hPn (n p q : ℕ) : ℤ := if p = q ∧ p ≤ n then 1 else 0

/-- Hodge diamond of a smooth projective curve of genus g. -/
def hCurve (g : ℤ) (p q : ℕ) : ℤ :=
  match p, q with
  | 0, 0 => 1
  | 1, 1 => 1
  | 1, 0 => g
  | 0, 1 => g
  | _, _ => 0

theorem main : (∀ (n : ℕ) (h : ℕ → ℕ → ℤ), (∀ p q, h p q = h q p) → ∀ k : ℤ, hhRank n h (-k) = hhRank n h k) ∧ (∀ (n : ℕ) (h : ℕ → ℕ → ℤ), ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), hhRank n h k = ∑ pq ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), h pq.1 pq.2) ∧ (∀ (n : ℕ) (h : ℕ → ℕ → ℤ), ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℤ) ^ k.natAbs * hhRank n h k = ∑ pq ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), (-1 : ℤ) ^ (pq.1 + pq.2) * h pq.1 pq.2) ∧ (∀ (n : ℕ), hhRank n (hPn n) 0 = (n : ℤ) + 1 ∧ ∀ k : ℤ, k ≠ 0 → hhRank n (hPn n) k = 0) ∧ (∀ g : ℤ, hhRank 1 (hCurve g) (-1) = g ∧ hhRank 1 (hCurve g) 0 = 2 ∧ hhRank 1 (hCurve g) 1 = g ∧ ∑ k ∈ Finset.Icc (-1 : ℤ) 1, (-1 : ℤ) ^ k.natAbs * hhRank 1 (hCurve g) k = 2 - 2 * g) ∧ (∀ r : ℕ, 1 ≤ r → ∑ j ∈ (Finset.range (r + 1)).filter Even, r.choose j = 2 ^ (r - 1) ∧ ∑ j ∈ (Finset.range (r + 1)).filter Odd, r.choose j = 2 ^ (r - 1)) := by sorry

end OMA.S_mo_203506
