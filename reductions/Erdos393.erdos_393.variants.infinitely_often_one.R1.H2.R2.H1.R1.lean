import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2

/-!
Split H1 at N = 300.
-/

namespace OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ n ≥ N, ∀ d : ℕ, (n + d + 1).Prime → n + d + 1 ≤ n ^ 3 →
    jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))) (n + d + 1) ≠ -1

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ n ≥ N, ∀ d : ℕ, (n + d + 1).Prime → n + d + 1 ≤ n ^ 3 →
    jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))) (n + d + 1) ≠ -1

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2.H1 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2_H1_R1
