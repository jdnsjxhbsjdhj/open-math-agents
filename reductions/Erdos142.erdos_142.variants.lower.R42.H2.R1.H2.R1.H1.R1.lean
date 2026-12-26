import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1_H1_R1

open Filter Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R42

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ C : ℕ, ∀ t N : ℕ, 2 ≤ t →
    2 ^ ((Nat.log 2 t + 2) ^ C) ≤ N → t * r k N < N

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ C : ℕ, ∀ t N : ℕ, 2 ≤ t →
    2 ^ ((Nat.log 2 t + 2) ^ C) ≤ N → t * r k N < N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1_H1_R1
