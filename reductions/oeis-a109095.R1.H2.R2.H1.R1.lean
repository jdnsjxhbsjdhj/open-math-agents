import OMAReductions.R_oeis_a109095_R1_H2_R2

/-!
Split H1 at N = 300.
-/

namespace OMA.R_oeis_a109095_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ N a : ℕ, N ≤ 300 → 6 ≤ a → a + 2 ≤ N →
    4 * a.factorial + 1 = (2 * N - 1) ^ 2 →
    ∃ x : ℕ, N = x.factorial

def H2 : Prop :=
  ∀ N a : ℕ, 300 < N → 6 ≤ a → a + 2 ≤ N →
    4 * a.factorial + 1 = (2 * N - 1) ^ 2 →
    ∃ x : ℕ, N = x.factorial

theorem main : H1 → H2 → OMA.R_oeis_a109095_R1_H2_R2.H1 := by
  intro h1 h2 N a
  by_cases hle : N ≤ 300
  · exact h1 N a hle
  · exact h2 N a (by omega)

end OMA.R_oeis_a109095_R1_H2_R2_H1_R1
