import OMAReductions.R_oeis_a083462_R1

/-!
Split H2 at e = 300.
-/

namespace OMA.R_oeis_a083462_R1_H2_R1

open OMA.S_oeis_a083462

def H1 : Prop :=
  ∀ e n : ℕ, e ≤ 300 → 33 ≤ e → Odd e → n ≤ 1000 → n ∉ knownPositives →
    ¬ isPalindrome (n + 2 ^ e)

def H2 : Prop :=
  ∀ e n : ℕ, 300 < e → 33 ≤ e → Odd e → n ≤ 1000 → n ∉ knownPositives →
    ¬ isPalindrome (n + 2 ^ e)

theorem main : H1 → H2 → OMA.R_oeis_a083462_R1.H2 := by
  intro h1 h2 e n
  by_cases hle : e ≤ 300
  · exact h1 e n hle
  · exact h2 e n (by omega)

end OMA.R_oeis_a083462_R1_H2_R1
