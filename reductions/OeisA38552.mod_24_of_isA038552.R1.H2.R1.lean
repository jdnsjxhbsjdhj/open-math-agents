import OMAReductions.R_OeisA38552_mod_24_of_isA038552_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA38552_mod_24_of_isA038552_R1_H2_R1

open NumberField Polynomial OeisA38552
open scoped nonZeroDivisors

def H1 : Prop :=
  ∀ k n : ℕ, k ≤ 300 → Squarefree k → HasClassNumber k n → k % 8 = 3 → 3 ∣ k → (Even n ∨ k = 3) →
    ∃ m > k, Squarefree m ∧ HasClassNumber m n

def H2 : Prop :=
  ∀ k n : ℕ, 300 < k → Squarefree k → HasClassNumber k n → k % 8 = 3 → 3 ∣ k → (Even n ∨ k = 3) →
    ∃ m > k, Squarefree m ∧ HasClassNumber m n

theorem main : H1 → H2 → OMA.R_OeisA38552_mod_24_of_isA038552_R1.H2 := by
  intro h1 h2 k n
  by_cases hle : k ≤ 300
  · exact h1 k n hle
  · exact h2 k n (by omega)

end OMA.R_OeisA38552_mod_24_of_isA038552_R1_H2_R1
