import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2_H1_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ A : ℕ, ∀ (S : Finset ℕ), (S : Set ℕ).IsAPOfLengthFree k →
    ∀ t : ℕ, (S.filter (fun n => Nat.log 2 n = t)).card * (t + 1) ^ 5 ≤ A * 2 ^ t

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ A : ℕ, ∀ (S : Finset ℕ), (S : Set ℕ).IsAPOfLengthFree k →
    ∀ t : ℕ, (S.filter (fun n => Nat.log 2 n = t)).card * (t + 1) ^ 5 ≤ A * 2 ^ t

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2_H1_R1_H1_R1
