import OMAReductions.R_mo_327108_R1_H1_R1

/-!
Split H2 at M = 300.
-/

namespace OMA.R_mo_327108_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 300 → IsPrimePow M → ¬ M.Prime →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → IsPrimePow M → ¬ M.Prime →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

theorem main : H1 → H2 → OMA.R_mo_327108_R1_H1_R1.H2 := by
  intro h1 h2 M
  by_cases hle : M ≤ 300
  · exact h1 M hle
  · exact h2 M (by omega)

end OMA.R_mo_327108_R1_H1_R1_H2_R1
