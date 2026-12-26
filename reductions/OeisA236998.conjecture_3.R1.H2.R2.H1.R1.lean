import OMAReductions.R_OeisA236998_conjecture_3_R1_H2_R2

/-!
Split H1 at prime = 300.
-/

namespace OMA.R_OeisA236998_conjecture_3_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ prime : ℕ, prime ≤ 300 → prime.Prime → 401 < prime →
    ∃ (support : Finset ℕ) (horizontal vertical index : ℕ),
      0 < horizontal ∧ 0 < vertical ∧ 0 < index ∧ horizontal.Coprime vertical ∧
      horizontal ^ 2 < prime ∧ index ∣ (∏ factor ∈ support, factor * (factor - 1)) ∧ index ∣ vertical ^ 2 ∧
      (vertical ^ 2 / index).primeFactors = support ∧
      prime * index = (∏ factor ∈ support, factor * (factor - 1)) * horizontal ^ 2 + vertical ^ 2

def H2 : Prop :=
  ∀ prime : ℕ, 300 < prime → prime.Prime → 401 < prime →
    ∃ (support : Finset ℕ) (horizontal vertical index : ℕ),
      0 < horizontal ∧ 0 < vertical ∧ 0 < index ∧ horizontal.Coprime vertical ∧
      horizontal ^ 2 < prime ∧ index ∣ (∏ factor ∈ support, factor * (factor - 1)) ∧ index ∣ vertical ^ 2 ∧
      (vertical ^ 2 / index).primeFactors = support ∧
      prime * index = (∏ factor ∈ support, factor * (factor - 1)) * horizontal ^ 2 + vertical ^ 2

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_3_R1_H2_R2.H1 := by
  intro h1 h2 prime
  by_cases hle : prime ≤ 300
  · exact h1 prime hle
  · exact h2 prime (by omega)

end OMA.R_OeisA236998_conjecture_3_R1_H2_R2_H1_R1
