import OMAReductions.R_oeis_a398769_R2

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a398769_R2_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k % 2 = 1 →
    (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k →
    5 ∈ Nat.digits 10 k →
    1 ∈ Nat.digits 10 k

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k % 2 = 1 →
    (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k →
    5 ∈ Nat.digits 10 k →
    1 ∈ Nat.digits 10 k

theorem main : H1 → H2 → OMA.R_oeis_a398769_R2.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a398769_R2_H1_R1
