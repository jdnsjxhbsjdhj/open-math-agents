import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R3

/-!
Split H2 at N = 300.
-/

namespace OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R3_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ n ≥ N, ∃ a : ℕ, a ∣ n.factorial ∧
    a + 1 ∣ n.factorial ∧ n.factorial < 2 * a ^ 2

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ n ≥ N, ∃ a : ℕ, a ∣ n.factorial ∧
    a + 1 ∣ n.factorial ∧ n.factorial < 2 * a ^ 2

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R3.H2 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R3_H2_R1
