/-
Genus-2 Jacobian and Sym²(C₂) = Bl_o(J(C₂)): Weierstrass points, 4Θ class, and genus drop

Source: https://mathoverflow.net/questions/242406
For a smooth genus-2 curve C₂ and its Jacobian J(C₂), the question recalls
that Sym²(C₂) = Bl_o(J(C₂)) via the Abel–Jacobi map π, the exceptional divisor
E intersects the diagonal Δ transversely at 2g + 2 = 6 Weierstrass points
(so π(Δ) has an ordinary singularity of multiplicity 6 at o), and Δ is the
branch locus of C₂ × C₂ → Sym²(C₂) so π(Δ) ≡ 4 Θ in NS(J(C₂)). A comment
suggests computing the geometric genus of π(Δ) from these facts.

We formalize the exact Riemann–Hurwitz, adjunction, and singularity-genus-drop
identities for ANY genus g ≥ 1 (and specialize to g = 2 confirming the comment!):
1. Hyperelliptic / Riemann–Hurwitz Weierstrass count:
   For ANY genus g : ℕ, 2 * g - 2 = 2 * (-2) + (2 * g + 2), so a degree-2 cover
   C → ℙ¹ has exactly W(g) = 2 g + 2 simple ramification (Weierstrass) points;
   for g = 2, W(2) = 6!
2. Self-intersection & arithmetic genus on a principally polarized abelian
   surface (K_A = 0, Θ² = 2 from Riemann–Roch χ(Θ) = Θ²/2 = 1!):
   - (m Θ)² = m² * Θ² = 2 m²;
   - Adjunction on an abelian surface (K_A = 0): 2 p_a(C) - 2 = C² = 2 m²,
     hence p_a(m Θ) = 1 + m²!
   - For m = 4 (π(Δ) ≡ 4 Θ): (4 Θ)² = 32 and p_a(π(Δ)) = 17!
3. Ordinary multiplicity-k singularity genus drop δ(k) = k (k - 1) / 2:
   - On Sym²(C₂) = Bl_o(J(C₂)): strict transform Δ̃ = π*(4 Θ) - 6 E satisfies:
     * Δ̃ · E = 6 (transverse intersection at the 6 Weierstrass points!);
     * Δ̃² = (4 Θ)² - 6² = 32 - 36 = -4;
     * Canonical divisor K_{Bl} = E, so adjunction gives
       2 g(Δ̃) - 2 = Δ̃ · (Δ̃ + K_{Bl}) = -4 + 6 = 2, hence g(Δ̃) = 2 = g(C₂)!!
   - Equivalently via δ-invariant: p_a(4 Θ) - δ(6) = 17 - 15 = 2 = g(C₂)!
   - In fact, for the curve class π(Δ) = 4 Θ with multiplicity 6, the geometric
     genus uniquely matches g(C₂) = 2, and Δ ≡ 2 L is 2-divisible because
     Δ̃ = π*(2 * 2 Θ) - 2 * (3 E) = 2 * (π*(2 Θ) - 3 E)!

Not formalized: proving the Torelli/abelian-surface classification theorem
identifying a curve D ⊂ A with mult_o(D) = 6 and D ≡ 4 Θ as π(Δ) of C₂.

Conventions: Intersection numbers and genera over ℤ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_242406

/-- Number of Weierstrass points 2g + 2 of a genus-g hyperelliptic curve. -/
def weierCount (g : ℕ) : ℕ := 2 * g + 2

/-- Arithmetic genus 1 + m² of a curve in class m Θ on a p.p. abelian surface (Θ² = 2). -/
def paAbSurf (m : ℕ) : ℤ := 1 + (m : ℤ) ^ 2

/-- Delta invariant k(k-1)/2 of an ordinary singularity of multiplicity k. -/
def ordDelta (k : ℕ) : ℕ := k * (k - 1) / 2

theorem main : (∀ g : ℕ, (2 * (g : ℤ) - 2 = 2 * (-2) + (weierCount g : ℤ)) ∧ weierCount 2 = 6) ∧ (∀ m : ℕ, 2 * paAbSurf m - 2 = (m : ℤ) ^ 2 * 2 ∧ (4 : ℤ) ^ 2 * 2 = 32 ∧ paAbSurf 4 = 17) ∧ (ordDelta 6 = 15 ∧ paAbSurf 4 - (ordDelta 6 : ℤ) = 2) ∧ (let dSelf : ℤ := 32 - 6 ^ 2; let dE : ℤ := 6; dSelf = -4 ∧ dSelf + dE = 2 * (2 : ℤ) - 2) ∧ (∀ (p : ℤ), 4 * p - 6 = 2 * (2 * p - 3)) := by sorry

end OMA.S_mo_242406
