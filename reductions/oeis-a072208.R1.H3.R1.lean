import OMAReductions.R_oeis_a072208_R1

/-!
Split H3 interval 10000 ≤ k at k = 11000.
-/

namespace OMA.R_oeis_a072208_R1_H3_R1

def H1 : Prop :=
  ∀ k : ℕ, 10000 ≤ k → k ≤ 11000 → (Nat.digits 10 ((Nat.factorial k / 10 ^ (k / 4)) % 10 ^ 1024)).count 8 ≤ 54 →
    (Nat.digits 10 (Nat.factorial k)).count 8 ≠ 54

def H2 : Prop :=
  ∀ k : ℕ, 11000 < k → (Nat.digits 10 ((Nat.factorial k / 10 ^ (k / 4)) % 10 ^ 1024)).count 8 ≤ 54 →
    (Nat.digits 10 (Nat.factorial k)).count 8 ≠ 54

theorem main : H1 → H2 → OMA.R_oeis_a072208_R1.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 11000
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a072208_R1_H3_R1
