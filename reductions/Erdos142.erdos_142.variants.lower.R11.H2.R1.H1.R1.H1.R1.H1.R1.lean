import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
    ∀ c : ℕ → Fin (4 ^ m), ∃ a e : ℕ, 0 < e ∧
      ∀ i < k, a + i * e < 4 ^ (m ^ D) ∧ c (a + i * e) = c a

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
    ∀ c : ℕ → Fin (4 ^ m), ∃ a e : ℕ, 0 < e ∧
      ∀ i < k, a + i * e < 4 ^ (m ^ D) ∧ c (a + i * e) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1_H1_R1
