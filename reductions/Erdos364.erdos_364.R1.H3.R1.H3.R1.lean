import OMAReductions.R_Erdos364_erdos_364_R1_H3_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_Erdos364_erdos_364_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 36 = 35 → 36 ∣ n + 1 → 4 ∣ n + 1 →
    ¬ (Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 36 = 35 → 36 ∣ n + 1 → 4 ∣ n + 1 →
    ¬ (Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2))

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_R1_H3_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos364_erdos_364_R1_H3_R1_H3_R1
