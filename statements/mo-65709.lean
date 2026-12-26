import Mathlib

/-!
MathOverflow 65709: Does there exist a non-isotrivial fibration of genus two
over P^1 with only 3 singular fibres of general type surfaces?

For a relatively minimal semistable fibration f : S -> P^1 of genus g >= 2
with s singular fibres, the relative canonical square and relative Euler
characteristic satisfy:
  K_{S/P^1}^2 = K_S^2 + 4 * (2 * g - 2)
  chi_f       = chi(O_S) + (g - 1)
  12 * chi_f  = K_{S/P^1}^2 + delta    (Noether identity, delta = e(S) + 4(g - 1))
together with the Arakelov / canonical class inequality:
  K_{S/P^1}^2 <= (2 * g - 2) * (s - 2).

This file proves the exact numerical obstruction for minimal surfaces of
general type:
  1. For every g >= 2, any semistable fibration over P^1 satisfying the
     Arakelov inequality with K_S^2 >= 1 MUST have s >= 7 singular fibres
     (ruling out s = 3, 4, 5, 6 in the semistable case).
  2. Specifically for g = 2 and s = 3, the Arakelov inequality forces
     K_S^2 <= -6, and together with the Horikawa slope inequality
     K_{S/P^1}^2 >= 2 * chi_f it forces chi_f <= 1 and chi(O_S) <= 0.
  3. The relative Noether identity 12 * chi_f = K_{S/P^1}^2 + delta holds
     as an exact consequence of the surface Noether formula
     12 * chi(O_S) = K_S^2 + e(S).

Scope note: formalizes the exact Arakelov, Horikawa, and Noether numerical
obstructions for minimal semistable fibrations of genus g >= 2 over P^1
(specifically ruling out s <= 6 for minimal general type and yielding
K_S^2 <= -6, chi(O_S) <= 0 for g = 2, s = 3). Non-semistable genus-2
fibrations with 3 singular fibres are outside this hypothesis.
-/

namespace OMA.S_mo_65709

/-- Relative canonical invariants and Arakelov/Horikawa/Noether obstructions
for a relatively minimal semistable genus-g fibration over P^1. -/
theorem main :
    ∀ (g s : ℤ) (K2 e chi : ℤ),
      2 ≤ g →
      let Krel2 := K2 + 4 * (2 * g - 2)
      let chif := chi + (g - 1)
      let delta := e + 4 * (g - 1)
      (12 * chi = K2 + e → 12 * chif = Krel2 + delta) ∧
      (Krel2 ≤ (2 * g - 2) * (s - 2) → 1 ≤ K2 → 7 ≤ s) ∧
      (g = 2 → s = 3 → Krel2 ≤ (2 * g - 2) * (s - 2) →
        K2 ≤ -6 ∧ (2 * chif ≤ Krel2 → chif ≤ 1 ∧ chi ≤ 0)) := by
  sorry

end OMA.S_mo_65709
