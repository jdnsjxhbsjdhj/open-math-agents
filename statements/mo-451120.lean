/-
Slope stability seesaw lemma and cotangent bundle slopes of hypersurfaces

Source: https://mathoverflow.net/questions/451120
For a smooth hypersurface X of degree d > 1 in P^{n+1}, the question asks
about slope/Gieseker stability of the cotangent bundle Omega_X.

We formalize the exact slope-arithmetic foundations and conormal-sequence
slope inequalities for smooth hypersurfaces X_d subset P^{n+1}:
1. Slope seesaw lemma: for any vector-bundle invariants (r, d) in Q with
   r > 0, define slope r d = d / r. Given a short exact sequence
   0 -> F -> E -> Q -> 0 with rF, rQ > 0, rE = rF + rQ, and dE = dF + dQ:
     slope rF dF < slope rE dE  <->  slope rE dE < slope rQ dQ,
     slope rF dF = slope rE dE  <->  slope rE dE = slope rQ dQ.
   Also tensoring with a line bundle shifts slope by deg L, and dualizing
   negates slope (slope r (-d) = -slope r d).
2. Cotangent bundle of a smooth hypersurface X_d subset P^{n+1} (n >= 1, d >= 2):
   By adjunction K_X = (d - n - 2) H and H^n = d, Omega_X has rank n and degree
   (d - n - 2) * d, so mu(Omega_X) = (d - n - 2) * d / n:
   - Fano (d < n + 2) iff mu(Omega_X) < 0;
   - Calabi-Yau (d = n + 2) iff mu(Omega_X) = 0;
   - general type (d > n + 2) iff mu(Omega_X) > 0.
3. Conormal exact sequence 0 -> O_X(-d) -> Omega_{P^{n+1}}|_X -> Omega_X -> 0:
   With deg(O_X(-d)) = -d^2 (rank 1), deg(Omega_{P^{n+1}}|_X) = -(n + 2) * d
   (rank n + 1), and deg(Omega_X) = (d - n - 2) * d (rank n), degrees and
   ranks add exactly, and for ALL n >= 1 and d >= 2 we have strict slope
   ordering:
     mu(O_X(-d)) < mu(Omega_{P^{n+1}}|_X) < mu(Omega_X)
   (showing the conormal subbundle never destabilizes Omega_{P^{n+1}}|_X!).

Not formalized: slope stability of Omega_X against arbitrary coherent
subsheaves (Benoist / Tian / Biswas-Chaput-Mourougane).

Conventions: Ranks and degrees are embedded in Q.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_451120

/-- Slope mu(E) = deg(E) / rank(E). -/
def slope (r d : ℚ) : ℚ := d / r

theorem main : (∀ rF dF rQ dQ : ℚ, 0 < rF → 0 < rQ → (slope rF dF < slope (rF + rQ) (dF + dQ) ↔ slope (rF + rQ) (dF + dQ) < slope rQ dQ) ∧ (slope rF dF = slope (rF + rQ) (dF + dQ) ↔ slope (rF + rQ) (dF + dQ) = slope rQ dQ)) ∧ (∀ r d l : ℚ, r ≠ 0 → slope r (d + r * l) = slope r d + l ∧ slope r (-d) = -slope r d) ∧ (∀ (n d : ℕ), 1 ≤ n → 2 ≤ d → let muK := slope (n : ℚ) (((d : ℤ) - (n : ℤ) - 2 : ℤ) * (d : ℤ)); let muC := slope 1 (-((d : ℤ) ^ 2 : ℚ)); let muP := slope ((n : ℚ) + 1) (-((n : ℚ) + 2) * (d : ℚ)); (d < n + 2 ↔ muK < 0) ∧ (d = n + 2 ↔ muK = 0) ∧ (n + 2 < d ↔ 0 < muK) ∧ (1 + (n : ℚ) = (n : ℚ) + 1) ∧ (-((d : ℚ) ^ 2) + (((d : ℤ) - (n : ℤ) - 2 : ℤ) * (d : ℤ)) = -((n : ℚ) + 2) * (d : ℚ)) ∧ muC < muP ∧ muP < muK) := by sorry

end OMA.S_mo_451120
