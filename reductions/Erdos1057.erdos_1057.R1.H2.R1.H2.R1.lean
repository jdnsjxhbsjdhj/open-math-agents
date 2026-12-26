import OMAReductions.R_Erdos1057_erdos_1057_R1_H2_R1

/-!
Split tail 3 ≤ K at K = 303.
-/

namespace OMA.R_Erdos1057_erdos_1057_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ K : ℕ, 3 ≤ K → K ≤ 303 → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    2 ^ (m * (K - 1)) ≤ (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K

def H2 : Prop :=
  ∀ K : ℕ, 303 < K → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    2 ^ (m * (K - 1)) ≤ (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_R1_H2_R1.H2 := by
  intro h1 h2 K hlo
  by_cases hle : K ≤ 303
  · exact h1 K hlo hle
  · exact h2 K (by omega)

end OMA.R_Erdos1057_erdos_1057_R1_H2_R1_H2_R1
