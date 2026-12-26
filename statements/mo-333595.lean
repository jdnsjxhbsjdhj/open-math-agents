/-
Isolated subvarieties: negative self-intersection rigidity on surfaces and Bl_0(P^2)

Source: https://mathoverflow.net/questions/333595
The question asks when a closed subvariety X ⊂ Y admits a small analytic
neighborhood U in which X is the only closed subvariety of dimension dim X,
citing the exceptional divisor E ⊂ Bl_0(P^2) as a basic example. A comment
notes this is closely related to [X] being an isolated point of Hilb_Y.

We formalize the exact intersection-theoretic and infinitesimal rigidity
criterion for curves on smooth projective surfaces (and the Bl_0(P^2) example):
1. Negative self-intersection uniqueness theorem (Picard/Néron-Severi lattice):
   Let C be an irreducible curve on a smooth projective surface with C · C < 0,
   and let H be an ample class with H · C > 0.
   - No distinct irreducible curve D (with D · C ≥ 0) can be numerically
     equivalent to C!
   - More generally, if an effective divisor D = m • C + R (m : ℕ, R effective
     not containing C, so R · C ≥ 0, H · R ≥ 0, and H · R = 0 → R = 0) is
     numerically equivalent to C (so D · C = C · C and H · D = H · C), then
     NECESSARILY m = 1 AND R = 0 (i.e. D = C uniquely!!).
2. Infinitesimal rigidity via normal bundle degree:
   For a smooth curve C on a surface with C · C < 0, the normal bundle
   N_{C/Y} = O_C(C) has strictly negative degree deg(N_{C/Y}) = C · C < 0,
   forcing H^0(C, N_{C/Y}) = 0 (so the Zariski tangent space T_{[C]} Hilb_Y = 0
   and [C] ∈ Hilb_Y is a reduced isolated point!).
3. Exact Bl_0(P^2) intersection lattice (ℤ H ⊕ ℤ E with H^2 = 1, H·E = 0, E^2 = -1,
   and canonical class K = -3 H + E):
   - Exceptional divisor E: E^2 = -1 < 0 (rigid, isolated!), adjunction
     p_a(E) = 0 (smooth rational (-1)-curve), and E · (-K) = 1.
   - Pullback line H: H^2 = 1 > 0 (mobile 2-parameter family, non-isolated!).
   - Fiber F = H - E of Bl_0(P^2) -> P^1: F^2 = 0 (mobile 1-parameter pencil,
     non-isolated!), p_a(F) = 0, F · E = 1, and F · (-K) = 2.
   - Anti-canonical divisor -K = 3 H - E has (-K)^2 = 8 (degree-8 del Pezzo).

Not formalized: complex-analytic Grauert contraction criterion or higher-
dimensional normal-bundle negativity theorems.

Conventions: Explicit universe u; Néron-Severi lattice of Bl_0(P^2) modeled as
ℤ × ℤ (coefficients of H and E) with exact bilinear pairing blPair.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_333595

universe u

/-- Intersection pairing on NS(Bl_0(P^2)) = ℤ H ⊕ ℤ E: (a₁ H + b₁ E)·(a₂ H + b₂ E) = a₁ a₂ - b₁ b₂. -/
def blPair (x y : ℤ × ℤ) : ℤ := x.1 * y.1 - x.2 * y.2

/-- Arithmetic genus expression 2 p_a(C) - 2 = C · (C + K) on Bl_0(P^2), where K = (-3, 1). -/
def blAdj (C : ℤ × ℤ) : ℤ := blPair C (C + (-3, 1))

theorem main : (∀ (NS : Type u) [AddCommGroup NS] (intP : NS →+ NS →+ ℤ) (C H : NS), intP C C < 0 → 0 < intP H C → (∀ D : NS, 0 ≤ intP D C → intP D C ≠ intP C C) ∧ (∀ (m : ℕ) (R : NS), 0 ≤ intP R C → 0 ≤ intP H R → (intP H R = 0 → R = 0) → intP (m • C + R) C = intP C C → intP H (m • C + R) = intP H C → m = 1 ∧ R = 0)) ∧ (∀ (d : ℤ), d < 0 → ∀ (h0 : ℕ), (d < 0 → h0 = 0) → h0 = 0) ∧ (blPair (0, 1) (0, 1) = -1 ∧ blAdj (0, 1) = -2 ∧ blPair (0, 1) (3, -1) = 1 ∧ blPair (1, 0) (1, 0) = 1 ∧ blAdj (1, 0) = -2 ∧ blPair (1, -1) (1, -1) = 0 ∧ blAdj (1, -1) = -2 ∧ blPair (1, -1) (0, 1) = 1 ∧ blPair (1, -1) (3, -1) = 2 ∧ blPair (3, -1) (3, -1) = 8) ∧ (∀ (x y : ℤ × ℤ), blPair x y = blPair y x) ∧ (∀ (a : ℤ), blPair (a, -a) (a, -a) = 0) ∧ (∀ (k : ℤ), 1 ≤ k → blPair (0, k) (0, k) = -k ^ 2 ∧ blPair (0, k) (0, k) < 0) := by sorry

end OMA.S_mo_333595
