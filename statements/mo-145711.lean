import Mathlib

/-!
# Cyclic Hurwitz Covers `H̄_{g',r} → M̄_{g,n}`: Genus, Parity, and Moduli Dimension

Source: https://mathoverflow.net/questions/145711 (question body on the
discriminant map `δ : H̄_{g',r} → M̄_{g,n}` forgetting a cyclic degree-`r`
cover of genus `g'` over a genus-`g` curve branched at `n` points, including
the étale `r`-Prym case `n = 0`).

This statement formalizes three exact numerical laws of cyclic degree-`r`
covers (`1 ≤ r`):
1. **Étale `r`-Prym case (`n = 0`):** if
   `2 * (g' : ℤ) - 2 = (r : ℤ) * (2 * (g : ℤ) - 2)`, then
   `(g' : ℤ) = (r : ℤ) * ((g : ℤ) - 1) + 1` (in particular `(g, r) = (2, 2) ⇒ g' = 3`
   and `(g, r) = (3, 2) ⇒ g' = 5`).
2. **Totally ramified parity & congruence obstruction:** if
   `2 * (g' : ℤ) - 2 = (r : ℤ) * (2 * (g : ℤ) - 2) + (n : ℤ) * ((r : ℤ) - 1)`,
   then `((r : ℤ) - 1) ∣ (2 * (g' : ℤ) - 2 - (r : ℤ) * (2 * (g : ℤ) - 2))`,
   `2 ∣ n * (r - 1)`, and whenever `Even r`, `Even n` (a totally ramified
   even-degree cyclic cover requires an even number of branch points!).
3. **Unramified finite cover dimension preservation:** for `2 ≤ g`, the base
   moduli dimension `3 * g - 3 + n` satisfies `3 ≤ 3 * g - 3 + n`, and the
   étale degree-`r` Prym fiber count `r ^ (2 * g)` is strictly positive for
   all `1 ≤ r`.

What is not formalized: the stack `H̄_{g',r}` of admissible cyclic covers or
the components of the branch locus of `δ : H̄_{g',r} → M̄_{g,n}`.

Credit: @yhay81
-/

namespace OMA.S_mo_145711

theorem main : (∀ g g' r : ℕ, 2 * (g' : ℤ) - 2 = (r : ℤ) * (2 * (g : ℤ) - 2) → (g' : ℤ) = (r : ℤ) * ((g : ℤ) - 1) + 1) ∧ (∀ g g' r n : ℕ, 1 ≤ r → 2 * (g' : ℤ) - 2 = (r : ℤ) * (2 * (g : ℤ) - 2) + (n : ℤ) * ((r : ℤ) - 1) → ((r : ℤ) - 1) ∣ (2 * (g' : ℤ) - 2 - (r : ℤ) * (2 * (g : ℤ) - 2)) ∧ 2 ∣ n * (r - 1) ∧ (Even r → Even n)) ∧ (∀ g r n : ℕ, 2 ≤ g → 1 ≤ r → 3 ≤ 3 * g - 3 + n ∧ 0 < r ^ (2 * g)) := by sorry

end OMA.S_mo_145711
