import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1_H1_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → 2 ≤ k % 5 → ∃ J : ℕ, ∀ j ≥ J, ∀ f : ℕ → Fin ((j+1)^3),
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d < 2^j ∧ f (a+i*d) = f a

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → 2 ≤ k % 5 → ∃ J : ℕ, ∀ j ≥ J, ∀ f : ℕ → Fin ((j+1)^3),
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d < 2^j ∧ f (a+i*d) = f a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1_H1_R1_H1_R1
