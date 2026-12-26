/-
Parabolic vector bundles: degree additivity, slope seesaw, determinant-shift invariance, and moduli dimension

Source: https://mathoverflow.net/questions/445836
The question asks about the fundamental group (and higher homotopy groups) of
the moduli space of parabolic bundles with fixed determinant over a smooth
projective curve. A comment notes that the moduli space is rational (hence
simply connected).

We formalize the exact foundational invariants of parabolic vector bundles
(Mehta-Seshadri):
1. A parabolic bundle datum ParBundle m consists of rank r >= 1, algebraic
   degree deg : Z, and m parabolic weights alpha : Fin m -> Q (with 0 <= alpha i < 1)
   with multiplicities mult : Fin m -> Nat.
   Its parabolic degree is parDeg E = deg + sum_i mult_i * alpha_i, and its
   parabolic slope is parSlope E = parDeg E / r.
2. Exactness in short exact sequences (r = r1 + r2, deg = deg1 + deg2, shared
   weights alpha, mult = mult1 + mult2):
   - parDeg E = parDeg E1 + parDeg E2;
   - parabolic slope seesaw: parSlope E1 < parSlope E <-> parSlope E < parSlope E2,
     parSlope E1 <= parSlope E <-> parSlope E <= parSlope E2, and
     parSlope E1 = parSlope E <-> parSlope E = parSlope E2.
3. Line-bundle twist invariance (justifying fixed determinant): tensoring by a
   line bundle of degree d (adding r * d to deg, keeping weights and mults fixed)
   shifts parSlope by +d, preserving all strict and weak slope inequalities.
4. Uniform weight shift: if sum_i mult_i = p * r (p marked points with complete
   flag partition sum r at each point), shifting every weight alpha_i by c : Q
   shifts parSlope by p * c, preserving all slope comparisons.
5. Moduli dimension with fixed determinant and full flags (g >= 0, r >= 2, m >= 0):
   dim = (r^2 - 1) * (g - 1) + m * (r * (r - 1) / 2); for g = 0, r = 2, this
   equals m - 3 (positive for m >= 4, e.g. 1 for P^1 with 4 marked points).

Not formalized: rationality and pi_1 = 1 of the moduli space of parabolic bundles.

Conventions: Rational parabolic weights in Fin m -> Q.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_445836

/-- Combinatorial datum of a parabolic vector bundle with m weighted steps. -/
structure ParBundle (m : ℕ) where
  rank : ℕ
  rank_pos : 1 ≤ rank
  deg : ℤ
  alpha : Fin m → ℚ
  mult : Fin m → ℕ

/-- Parabolic degree deg + sum_i mult_i * alpha_i. -/
def parDeg {m : ℕ} (E : ParBundle m) : ℚ :=
  (E.deg : ℚ) + ∑ i : Fin m, (E.mult i : ℚ) * E.alpha i

/-- Parabolic slope parDeg / rank. -/
def parSlope {m : ℕ} (E : ParBundle m) : ℚ :=
  parDeg E / (E.rank : ℚ)

/-- Twist a parabolic bundle by a line bundle of degree d. -/
def twist {m : ℕ} (E : ParBundle m) (d : ℤ) : ParBundle m :=
  ⟨E.rank, E.rank_pos, E.deg + (E.rank : ℤ) * d, E.alpha, E.mult⟩

/-- Uniformly shift all parabolic weights by c : Q. -/
def shiftWt {m : ℕ} (E : ParBundle m) (c : ℚ) : ParBundle m :=
  ⟨E.rank, E.rank_pos, E.deg, fun i => E.alpha i + c, E.mult⟩

/-- Expected dimension of fixed-determinant full-flag parabolic bundle moduli. -/
def moduliDim (g r m : ℕ) : ℤ :=
  ((r : ℤ) ^ 2 - 1) * ((g : ℤ) - 1) + (m : ℤ) * ((r : ℤ) * ((r : ℤ) - 1) / 2)

theorem main : (∀ (m : ℕ) (E1 E2 E : ParBundle m), E.rank = E1.rank + E2.rank → E.deg = E1.deg + E2.deg → E.alpha = E1.alpha → E.alpha = E2.alpha → (∀ i : Fin m, E.mult i = E1.mult i + E2.mult i) → parDeg E = parDeg E1 + parDeg E2 ∧ (parSlope E1 < parSlope E ↔ parSlope E < parSlope E2) ∧ (parSlope E1 ≤ parSlope E ↔ parSlope E ≤ parSlope E2) ∧ (parSlope E1 = parSlope E ↔ parSlope E = parSlope E2)) ∧ (∀ (m : ℕ) (E : ParBundle m) (d : ℤ), parSlope (twist E d) = parSlope E + (d : ℚ)) ∧ (∀ (m p : ℕ) (E : ParBundle m) (c : ℚ), (∑ i : Fin m, E.mult i) = p * E.rank → parSlope (shiftWt E c) = parSlope E + (p : ℚ) * c) ∧ (∀ (m : ℕ), moduliDim 0 2 m = (m : ℤ) - 3 ∧ (4 ≤ m → 1 ≤ moduliDim 0 2 m)) ∧ (∀ (g r m : ℕ), 2 ≤ r → 1 ≤ m → moduliDim g r 0 < moduliDim g r m) := by sorry

end OMA.S_mo_445836
