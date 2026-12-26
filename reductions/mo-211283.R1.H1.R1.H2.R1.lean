import OMAReductions.R_mo_211283_R1_H1_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_mo_211283_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 55 →
    Set.Infinite {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).«sum» < (Nat.digits 10 (b ^ k)).«sum»}

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 55 →
    Set.Infinite {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).«sum» < (Nat.digits 10 (b ^ k)).«sum»}

theorem main : H1 → H2 → OMA.R_mo_211283_R1_H1_R1.H2 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_mo_211283_R1_H1_R1_H2_R1
