import OMAReductions.R_oeis_a283225_R1

/-!
Split tail 0 < k at k = 300.
-/

namespace OMA.R_oeis_a283225_R1_H2_R1

open OMA.S_oeis_a283225

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → pr k ≤ (pr (k + 2) - pr k) ^ 2 → pr k ^ 2 % pr (k + 2) ≠ pr (k + 2) ^ 2 % pr k →
    pr k ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 43, 47, 53, 59, 61, 73, 79, 83, 89, 109,
      113, 137, 139, 199, 211, 241, 283, 293, 313, 317, 523, 1321, 1327} : Finset ℕ)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → pr k ≤ (pr (k + 2) - pr k) ^ 2 → pr k ^ 2 % pr (k + 2) ≠ pr (k + 2) ^ 2 % pr k →
    pr k ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 43, 47, 53, 59, 61, 73, 79, 83, 89, 109,
      113, 137, 139, 199, 211, 241, 283, 293, 313, 317, 523, 1321, 1327} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a283225_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a283225_R1_H2_R1
