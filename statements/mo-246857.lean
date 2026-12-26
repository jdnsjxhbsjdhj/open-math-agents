/-
Reading slope stability from the Chow ring of P(F) and Gieseker vs slope hierarchy

Source: https://mathoverflow.net/questions/246857
The question asks whether one can read the relation between slopes mu(F) and
mu(E) for a sub-bundle E ⊆ F directly from the geometry of the projective
bundles P(F) and P(E) (and relate this to Gieseker stability). A comment cites
Fulger's characterization using complementary effective cycles on P(F).

We formalize BOTH the exact Chow-ring intersection criterion on P(F) over a
smooth curve AND the exact Gieseker vs slope-stability hierarchy:
1. Exact Chow-ring formula for P(F) (for rank r >= 2, sub-bundle rank 1 <= s < r,
   degrees dF, dE, dQ = dF - dE):
   In Q[ξ, f] / (f^2, ξ^r - dF * ξ^{r-1} * f), define the slope-normalized
   divisor λ(F) = ξ - (dF / r) * f and the sub-bundle class
   [P(E)] = ξ^{r-s} - dQ * ξ^{r-s-1} * f.
   Then in the top-degree functional topDeg (sending ξ^{r-1} f ↦ 1 and ξ^r ↦ dF):
   - λ(F)^r = 0 (topDeg of λ(F)^r vanishes);
   - [P(E)] * ξ^s = dE (recovers deg(E));
   - [P(E)] * λ(F)^s = s * (μ(E) - μ(F)) (exact slope comparison!).
   In particular, μ(E) < μ(F) <-> topDeg ([P(E)] * λ(F)^s) < 0, and
   μ(E) <= μ(F) <-> topDeg ([P(E)] * λ(F)^s) <= 0!
   (For r = 2, s = 1, the curve self-intersection is [P(E)]^2 = dE - dQ = 2*dE - dF.)
2. Exact Gieseker vs slope-stability hierarchy for polynomials in Q[X]:
   For any d >= 1, any c : Q, any muE muF : Q, and any lower-degree polynomials
   LE LF : Polynomial Q with natDegree <= d - 2 (when d >= 2; or LE = LF = 0 when d = 1),
   setting pE = (1 / d!) * X^d + ((muE + c) / (d-1)!) * X^{d-1} + LE (and pF analogously):
   - muE < muF -> eventually (fun m : Nat => pE.eval (m : Q) < pF.eval (m : Q));
   - eventually (fun m : Nat => pE.eval (m : Q) <= pF.eval (m : Q)) -> muE <= muF;
   - strict separation on surfaces (d = 2): when muE = muF and chiE < chiF,
     eventually pE(m) < pF(m) (Gieseker-stable without being slope-stable).

Not formalized: Fulger's theorem identifying the pseudoeffective cone of P(F)
with slope-destabilizing subbundles.

Conventions: Explicit top-degree pairing modeled cleanly in Polynomial Q modulo
(X^r - dF * X^{r-1} * f) with f^2 = 0 (represented as pairs (a, b) = a + b*f).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_246857

/-- Elements a + b * f of the Chow-ring model Q[ξ, f] / (f^2). -/
abbrev ChowBase : Type := Polynomial ℚ × Polynomial ℚ

/-- Multiplication in Q[ξ, f] / (f^2): (a + b f)(c + d f) = a*c + (a*d + b*c) f. -/
noncomputable def chowMul (x y : ChowBase) : ChowBase :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- Power in Q[ξ, f] / (f^2). -/
noncomputable def chowPow (x : ChowBase) : ℕ → ChowBase
  | 0 => (1, 0)
  | n + 1 => chowMul (chowPow x n) x

/-- Top-degree integral ∫_{P(F)} (a(ξ) + b(ξ)*f) using ξ^r = dF * ξ^{r-1}*f, ξ^{r-1}*f = 1. -/
noncomputable def topDeg (r : ℕ) (dF : ℚ) (x : ChowBase) : ℚ :=
  dF * x.1.coeff r + x.2.coeff (r - 1)

/-- Slope-normalized class λ(F) = ξ - (dF / r) * f. -/
noncomputable def lambdaF (r : ℕ) (dF : ℚ) : ChowBase :=
  (Polynomial.X, Polynomial.C (-(dF / (r : ℚ))))

/-- Sub-bundle cycle class [P(E)] = ξ^{r-s} - dQ * ξ^{r-s-1} * f. -/
noncomputable def subClass (r s : ℕ) (dQ : ℚ) : ChowBase :=
  (Polynomial.X ^ (r - s), Polynomial.C (-dQ) * Polynomial.X ^ (r - s - 1))

/-- Reduced Hilbert polynomial of degree d with slope mu, curve-constant c, and tail L. -/
noncomputable def redHilb (d : ℕ) (mu c : ℚ) (L : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.C (1 / (Nat.factorial d : ℚ)) * Polynomial.X ^ d +
  Polynomial.C ((mu + c) / (Nat.factorial (d - 1) : ℚ)) * Polynomial.X ^ (d - 1) + L

theorem main : (∀ (r s : ℕ) (dF dE : ℚ), 2 ≤ r → 1 ≤ s → s < r → let dQ := dF - dE; let μE := dE / (s : ℚ); let μF := dF / (r : ℚ); topDeg r dF (chowPow (lambdaF r dF) r) = 0 ∧ topDeg r dF (chowMul (subClass r s dQ) (Polynomial.X ^ s, 0)) = dE ∧ topDeg r dF (chowMul (subClass r s dQ) (chowPow (lambdaF r dF) s)) = (s : ℚ) * (μE - μF) ∧ (μE < μF ↔ topDeg r dF (chowMul (subClass r s dQ) (chowPow (lambdaF r dF) s)) < 0) ∧ (μE ≤ μF ↔ topDeg r dF (chowMul (subClass r s dQ) (chowPow (lambdaF r dF) s)) ≤ 0)) ∧ (∀ dF dE : ℚ, topDeg 2 dF (chowMul (subClass 2 1 (dF - dE)) (subClass 2 1 (dF - dE))) = 2 * dE - dF) ∧ (∀ (d : ℕ) (muE muF c : ℚ) (LE LF : Polynomial ℚ), 1 ≤ d → (d = 1 → LE = 0 ∧ LF = 0) → (2 ≤ d → LE.natDegree ≤ d - 2 ∧ LF.natDegree ≤ d - 2) → (muE < muF → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (redHilb d muE c LE).eval (m : ℚ) < (redHilb d muF c LF).eval (m : ℚ)) ∧ ((∃ N : ℕ, ∀ m : ℕ, N ≤ m → (redHilb d muE c LE).eval (m : ℚ) ≤ (redHilb d muF c LF).eval (m : ℚ)) → muE ≤ muF)) ∧ (∀ (mu c chiE chiF : ℚ), chiE < chiF → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (redHilb 2 mu c (Polynomial.C chiE)).eval (m : ℚ) < (redHilb 2 mu c (Polynomial.C chiF)).eval (m : ℚ)) := by sorry

end OMA.S_mo_246857
