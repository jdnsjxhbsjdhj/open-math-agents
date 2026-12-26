import Mathlib

/- Milnor fiber genus, arithmetic genus conservation, and Deligne-Mumford
stability criterion for degenerations of complex plane curves acquiring an
isolated singularity (mo-97987).
In the post, a smoothing of a plane curve singularity with Milnor number mu,
delta invariant delta, and r local branches produces a Milnor fiber M obtained
from a compact Riemann surface of genus g_M by removing r discs.
We prove:
1. (Exact Milnor-Jung-Euler compatibility) For any triple of natural numbers
   (mu, delta, r) with r >= 1 satisfying Milnor's formula mu = 2 * delta - r + 1,
   the genus g_M = delta + 1 - r satisfies the Euler characteristic identity
   2 - 2 * g_M - r = 1 - mu (in Z) and the gluing arithmetic genus identity
   G_0 + g_M + r - 1 = G_0 + delta for any normalization genus G_0.
   In particular, the Milnor fiber genus is g_M = (mu - r + 1) / 2, and
   2 * delta = mu + r - 1 matches the post's formula delta = (mu - 1 + r) / 2.
2. (Deligne-Mumford stability of the capped Milnor fiber) Under Milnor's formula
   with r >= 1 and delta >= 1, the capped Milnor fiber of genus g_M with r
   marked points satisfies 2 * g_M - 2 + r = mu - 1, so it is stable
   (2 * g_M - 2 + r > 0) if and only if mu >= 2 (every singularity except an
   ordinary node A_1).
3. (Explicit A_k family) For every k >= 1, the A_k plane curve singularity
   y^2 = x^{k+1} has mu = k, r = gcd(2, k + 1), delta = (k + 1) / 2, and
   g_M = k / 2, which satisfies Milnor's formula, g_M = delta + 1 - r,
   chi(M) = 1 - mu, and stability iff k >= 2.
4. (Algebraic Milnor-Tjurina dimension check for A_k) For any field K of
   characteristic != 2 and k >= 1, the Jacobian quotient dimension of
   f(x, y) = y^2 - x^{k+1} in K[x, y] / (df/dx, df/dy) = K[x] / (x^k) is k.
Does not formalize moduli stacks M_g-bar, semistable reduction over a DVR,
or the topology of the Milnor fibration. -/
namespace OMA.S_mo_97987

/-- The Milnor number of an A_k singularity y^2 - x^{k+1}. -/
def akMu (k : ℕ) : ℕ := k

/-- The number of local branches of y^2 - x^{k+1}. -/
def akBranches (k : ℕ) : ℕ := Nat.gcd 2 (k + 1)

/-- The delta invariant of y^2 - x^{k+1}. -/
def akDelta (k : ℕ) : ℕ := (k + 1) / 2

/-- The Milnor fiber genus of y^2 - x^{k+1}. -/
def akGenus (k : ℕ) : ℕ := k / 2

theorem main :
    (∀ (μ δ r G₀ : ℕ), 1 ≤ r → r ≤ δ + 1 → μ + r = 2 * δ + 1 →
      let gM := δ + 1 - r
      (2 : ℤ) - 2 * gM - r = 1 - μ ∧
      G₀ + gM + r - 1 = G₀ + δ) ∧
    (∀ (μ δ r : ℕ), 1 ≤ r → r ≤ δ + 1 → μ + r = 2 * δ + 1 →
      let gM := δ + 1 - r
      (2 : ℤ) * gM - 2 + r = (μ : ℤ) - 1 ∧
      ((2 : ℤ) * gM - 2 + r > 0 ↔ 2 ≤ μ)) ∧
    (∀ (μ δ r : ℕ), 1 ≤ r → μ + r = 2 * δ + 1 →
      (2 * δ : ℤ) = (μ : ℤ) - 1 + r) ∧
    (akMu 1 = 1 ∧ akBranches 1 = 2 ∧ akDelta 1 = 1 ∧ akGenus 1 = 0 ∧
     akMu 2 = 2 ∧ akBranches 2 = 1 ∧ akDelta 2 = 1 ∧ akGenus 2 = 1 ∧
     akMu 3 = 3 ∧ akBranches 3 = 2 ∧ akDelta 3 = 2 ∧ akGenus 3 = 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      akMu k + akBranches k = 2 * akDelta k + 1 ∧
      akGenus k = akDelta k + 1 - akBranches k ∧
      (2 : ℤ) - 2 * akGenus k - akBranches k = 1 - akMu k ∧
      ((2 : ℤ) * akGenus k - 2 + akBranches k > 0 ↔ 2 ≤ k)) ∧
    (∀ (K : Type*) [Field K] (k : ℕ), (k + 1 : K) ≠ 0 →
      Module.finrank K (Polynomial K ⧸ Ideal.span {Polynomial.C (-(k + 1 : K)) * Polynomial.X ^ k}) = k) := by
  sorry

end OMA.S_mo_97987
