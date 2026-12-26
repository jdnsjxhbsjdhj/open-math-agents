/-
Hilbert scheme of smooth curves in ℙ³: Hilbert polynomial, Brill-Noether number, and examples

Source: https://mathoverflow.net/questions/292178
Let H_{d,g,3} denote the open subscheme of non-singular irreducible curves in
Hilb^{dn+1-g}_{ℙ³}. Recalling Mumford's (d=14, g=24) example of a generically
non-reduced irreducible component, the question asks for the smallest genus g
with such a component (a comment cites Gruson–Peskine's example d=13, g=18).

We formalize the exact numerical, Hilbert-polynomial, and Brill–Noether
identities underlying H_{d,g,3} and both classical examples:
1. Uniqueness of (d, g) from the curve Hilbert polynomial P_{d,g}(n) = d n + 1 - g:
   For ALL d₁, d₂, g₁, g₂ : ℕ, agreeing at just n = 0 and n = 1 forces d₁ = d₂ ∧ g₁ = g₂!
2. Brill–Noether number ρ(g, r, d) = g - (r + 1)(g - d + r):
   - In ℙ³ (r = 3): ρ(g, 3, d) = 4 d - 3 g - 12, so ρ(g, 3, d) ≥ 0 ↔ 3 g + 12 ≤ 4 d;
   - Monotonicity: ρ increases with d and decreases with g (for r ≥ 0).
3. Classical smooth-curve examples in ℙ³:
   - Mumford (d = 14, g = 24): ρ(24, 3, 14) = -28 < 0 and expected dim χ(N) = 4 d = 56;
   - Gruson–Peskine (d = 13, g = 18): ρ(18, 3, 13) = -14 < 0, χ(N) = 52, strictly
     smaller genus (18 < 24) and degree (13 < 14);
   - Bidegree-(a, b) curves on a smooth quadric Q ≃ ℙ¹ × ℙ¹ ⊂ ℙ³:
     degree d = a + b and arithmetic genus g = (a - 1)(b - 1) satisfy
     (a + b) n + 1 - (a - 1)(b - 1) = (a + b) n + a + b - a b = (n + 1)(a + b) - a b
     (exact Euler characteristic χ(O_Q(a, b)) - χ(O_Q) = (a+1)(b+1) - 1 = ab + a + b,
     giving χ(O_C(n)) = (n+1)(n+1) - (n+1-a)(n+1-b) = (a+b)(n+1) - ab!).

Not formalized: determining the exact minimal genus g for a generically
non-reduced irreducible component of H_{d,g,3} (or constructing Mumford's /
Gruson–Peskine's components scheme-theoretically).

Conventions: Hilbert polynomials and Brill–Noether numbers over ℤ; degrees and
genera over ℕ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_292178

/-- Hilbert polynomial P_{d,g}(n) = d n + 1 - g of a degree-d, genus-g curve. -/
def hilbPoly (d g : ℕ) (n : ℤ) : ℤ := (d : ℤ) * n + 1 - (g : ℤ)

/-- Brill-Noether number ρ(g, r, d) = g - (r + 1)(g - d + r). -/
def bnNum (g r d : ℤ) : ℤ := g - (r + 1) * (g - d + r)

/-- Expected dimension χ(N_{C/ℙ³}) = 4 d of the Hilbert scheme H_{d,g,3}. -/
def expDimH3 (d : ℕ) : ℤ := 4 * (d : ℤ)

theorem main : (∀ d₁ d₂ g₁ g₂ : ℕ, hilbPoly d₁ g₁ 0 = hilbPoly d₂ g₂ 0 → hilbPoly d₁ g₁ 1 = hilbPoly d₂ g₂ 1 → d₁ = d₂ ∧ g₁ = g₂) ∧ (∀ g d : ℤ, bnNum g 3 d = 4 * d - 3 * g - 12 ∧ (0 ≤ bnNum g 3 d ↔ 3 * g + 12 ≤ 4 * d)) ∧ (∀ g₁ g₂ r d₁ d₂ : ℤ, 0 ≤ r → g₁ ≤ g₂ → d₁ ≤ d₂ → bnNum g₂ r d₁ ≤ bnNum g₁ r d₂) ∧ (bnNum 24 3 14 = -28 ∧ expDimH3 14 = 56 ∧ bnNum 18 3 13 = -14 ∧ expDimH3 13 = 52 ∧ (18 : ℕ) < 24 ∧ (13 : ℕ) < 14) ∧ (∀ a b : ℤ, ∀ n : ℤ, (n + 1) ^ 2 - (n + 1 - a) * (n + 1 - b) = (a + b) * n + 1 - (a - 1) * (b - 1)) := by sorry

end OMA.S_mo_292178
