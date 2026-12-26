import OMAReductions.R_oeis_a030547_R1

namespace OMA.R_oeis_a030547_R1_H2_R1

open OMA.S_oeis_a030547

/-- Semigroup law for `iterate` together with non-palindromicity of the first `15` iterates of `196`. -/
def H1 : Prop :=
  (∀ a b n : ℕ, iterate (a + b) n = iterate a (iterate b n)) ∧
  (∀ k : ℕ, k < 15 → ¬ isDecimalPalindrome (iterate k 196))

/-- Non-palindromicity from the `15`th iterate of `196` onward. -/
def H2 : Prop :=
  neverReachesPalindrome (iterate 15 196)

theorem main : H1 → H2 → OMA.R_oeis_a030547_R1.H2 := by
  intro h1 h2 k
  by_cases hk : k < 15
  · exact h1.2 k hk
  · have heq : k = (k - 15) + 15 := by omega
    rw [heq, h1.1 (k - 15) 15 196]
    exact h2 (k - 15)

end OMA.R_oeis_a030547_R1_H2_R1
