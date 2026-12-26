import Mathlib

/- Deuring's Hasse invariant formula for Legendre elliptic curves E_λ : y² = x(x-1)(x-λ) over 𝔽_p
(p odd prime), directly characterizing supersingular primes as roots of the Hasse polynomial
H_p(λ) = ∑_{i=0}^{m} C(m,i)² λ^i where m = (p-1)/2.
Proves that in ZMod p, the affine point count N_p(λ) satisfies N_p(λ) ≡ -(-1)^m H_p(λ) (mod p),
so the Frobenius trace a_p(λ) = p - N_p(λ) satisfies a_p(λ) ≡ (-1)^m H_p(λ) (mod p), and hence
a_p(λ) ≡ 0 (mod p) if and only if H_p(λ) = 0 in ZMod p.
Caveat: characterizes supersingularity for Legendre elliptic curves (dimension 1), addressing
the Elkies/Deuring background of MathOverflow 513004 rather than the open infinitude conjecture
for generic non-CM abelian varieties of dimension > 1. -/
namespace OMA.S_mo_513004

def legendreCount (p : ℕ) [NeZero p] (lam : ZMod p) : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun q => q.2 ^ 2 = q.1 * (q.1 - 1) * (q.1 - lam))).card

def hassePoly (p : ℕ) (lam : ZMod p) : ZMod p :=
  let m := (p - 1) / 2
  ∑ i ∈ Finset.range (m + 1), (((m.choose i : ZMod p) ^ 2) * lam ^ i)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (lam : ZMod p),
      let m := (p - 1) / 2
      (legendreCount p lam : ZMod p) = -((-1 : ZMod p) ^ m) * hassePoly p lam ∧
      (((p : ℤ) - (legendreCount p lam : ℤ) : ℤ) : ZMod p) =
        (-1 : ZMod p) ^ m * hassePoly p lam ∧
      ((((p : ℤ) - (legendreCount p lam : ℤ) : ℤ) : ZMod p) = 0 ↔
        hassePoly p lam = 0) := by
  sorry

end OMA.S_mo_513004
