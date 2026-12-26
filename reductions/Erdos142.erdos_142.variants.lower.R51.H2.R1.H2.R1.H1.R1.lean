import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ q : ℕ in atTop,
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ q ∧
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M → M < S.card * q ^ 3 →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ q : ℕ in atTop,
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ q ∧
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M → M < S.card * q ^ 3 →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1_H1_R1
