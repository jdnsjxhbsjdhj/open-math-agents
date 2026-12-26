import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1_H1_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ C c e : ℝ, 0 < C ∧ 0 < c ∧ 0 < e ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 N →
      C * exp (-c * (log N) ^ e) * N < S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ C c e : ℝ, 0 < C ∧ 0 < c ∧ 0 < e ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 N →
      C * exp (-c * (log N) ^ e) * N < S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1_H1_R1
