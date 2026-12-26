import OMAReductions.R_Erdos398_erdos_398_R2

/-!
Split H1 interval 8 < p at p = 308.
-/

namespace OMA.R_Erdos398_erdos_398_R2_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, 8 < p → p ≤ 308 → p.Prime → p ^ 2 ∣ (p - 1).factorial + 1 →
    ∀ k : ℕ, ((p - 1).factorial + 1) / p ^ 2 ≠ k ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 308 < p → p.Prime → p ^ 2 ∣ (p - 1).factorial + 1 →
    ∀ k : ℕ, ((p - 1).factorial + 1) / p ^ 2 ≠ k ^ 2

theorem main : H1 → H2 → OMA.R_Erdos398_erdos_398_R2.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 308
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_Erdos398_erdos_398_R2_H1_R1
