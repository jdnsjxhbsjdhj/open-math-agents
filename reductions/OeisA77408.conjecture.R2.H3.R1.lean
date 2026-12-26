import OMAReductions.R_OeisA77408_conjecture_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_OeisA77408_conjecture_R2_H3_R1

open OeisA77408

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (Nat.digits 3 (a (n + 1))).length = (Nat.digits 3 (a n)).length →
    ∃ i < (Nat.digits 3 (a n)).length,
      3 ≤ (Nat.digits 3 (a n)).getD i 0 + (Nat.digits 3 (a n)).reverse.getD i 0

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (Nat.digits 3 (a (n + 1))).length = (Nat.digits 3 (a n)).length →
    ∃ i < (Nat.digits 3 (a n)).length,
      3 ≤ (Nat.digits 3 (a n)).getD i 0 + (Nat.digits 3 (a n)).reverse.getD i 0

theorem main : H1 → H2 → OMA.R_OeisA77408_conjecture_R2.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA77408_conjecture_R2_H3_R1
