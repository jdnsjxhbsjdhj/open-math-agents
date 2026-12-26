import OMAReductions.R_oeis_a288244_R1_H1_R1

/-!
Split tail 325850 < k at k = 326850.
-/

namespace OMA.R_oeis_a288244_R1_H1_R1_H2_R1

open OMA.S_oeis_a288244

def H1 : Prop :=
  ∀ k : ℕ, 325850 < k → k ≤ 326850 → prime (k+3) < 10^8 →
    k ∉ ({331503, 436610, 415067, 597309, 381993, 1319943, 474027, 491235, 566212,
      536651, 515908} : Finset ℕ) →
    2 * ((prime (k+3) - prime k) * (prime (k+3) - prime (k+1)) *
      (prime (k+3) - prime (k+2))) ≤ prime (k+3)

def H2 : Prop :=
  ∀ k : ℕ, 326850 < k → prime (k+3) < 10^8 →
    k ∉ ({331503, 436610, 415067, 597309, 381993, 1319943, 474027, 491235, 566212,
      536651, 515908} : Finset ℕ) →
    2 * ((prime (k+3) - prime k) * (prime (k+3) - prime (k+1)) *
      (prime (k+3) - prime (k+2))) ≤ prime (k+3)

theorem main : H1 → H2 → OMA.R_oeis_a288244_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 326850
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a288244_R1_H1_R1_H2_R1
