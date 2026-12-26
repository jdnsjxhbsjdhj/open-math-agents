import OMAReductions.R_oeis_a110074_R1_H1_R1

/-!
Split H1 interval 1 < v at v = 301.
-/

namespace OMA.R_oeis_a110074_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ v : ℕ, 1 < v → v ≤ 301 → Nat.Coprime 6 v → Squarefree v → ¬ v.Prime → v % 16 = 1 →
    2 * v.totient + 1 = v → ¬ (6 * v + 1).Prime

def H2 : Prop :=
  ∀ v : ℕ, 301 < v → Nat.Coprime 6 v → Squarefree v → ¬ v.Prime → v % 16 = 1 →
    2 * v.totient + 1 = v → ¬ (6 * v + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a110074_R1_H1_R1.H1 := by
  intro h1 h2 v hlo
  by_cases hle : v ≤ 301
  · exact h1 v hlo hle
  · exact h2 v (by omega)

end OMA.R_oeis_a110074_R1_H1_R1_H1_R1
