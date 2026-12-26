import OMAReductions.R_oeis_a391668_R1

/-!
Split H1 interval 2 ≤ k at k = 302.
-/

namespace OMA.R_oeis_a391668_R1_H1_R1

open OMA.S_oeis_a391668

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1+ε)*Real.log n ∧
      ∀ j ∈ Finset.Icc (n+1) (n+k), ¬p ∣ j

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1+ε)*Real.log n ∧
      ∀ j ∈ Finset.Icc (n+1) (n+k), ¬p ∣ j

theorem main : H1 → H2 → OMA.R_oeis_a391668_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a391668_R1_H1_R1
