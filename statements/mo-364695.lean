import Mathlib

/-!
# Riemann-Hurwitz numerics for a quotient curve of the same genus

Source: https://mathoverflow.net/questions/364695
Credit: @Kay0k1

Question Q1 asks which finite groups G of automorphisms of a smooth projective curve X of
genus g at least 1 have a quotient X/G of the same genus g. With n the order of G and e the
list of ramification indices over the branch points of X/G (each at least 2 and dividing n),
the Riemann-Hurwitz formula reads 2g - 2 = n (2g - 2) + sum of (n - n / x) over x in e.
Main proves that this equation holds exactly when there is no branch point and either g = 1
or n = 1: for g at least 2 only the trivial group occurs, and for g = 1 exactly the groups
acting without fixed points. Scope: curves, group actions and the Riemann-Hurwitz formula
itself are not formalized; the formula is taken as the hypothesis and only its numerical
consequences are proved. The identification of free actions in genus 1 with groups of
translations, and question Q2 on higher dimensional varieties, are not treated. Medium fit,
flagged for the coordinator.
-/

namespace OMA.S_mo_364695

theorem main :
    ∀ (g n : ℕ) (e : List ℕ), 1 ≤ g → 1 ≤ n → (∀ x ∈ e, 2 ≤ x ∧ x ∣ n) →
      ((2 * (g : ℤ) - 2 = (n : ℤ) * (2 * (g : ℤ) - 2)
          + (e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum) ↔
        (e = [] ∧ (g = 1 ∨ n = 1))) := by
  sorry

end OMA.S_mo_364695
