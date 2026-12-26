import OMAReductions.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1

/-!
Split tail 1 ≤ m at m = 301.
-/

namespace OMA.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 301 → ∃ K : ℕ,
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ¬ Squarefree c ∧ ¬ Squarefree (a * b) ∧
      ABC.radical (a * b * c) ^ (m + 1) < c ^ m ∧
      K * ABC.radical (a * b * c) ^ 2 < a * b * c ∧
      ABC.radical c ^ (2 * m) * ABC.radical (a * b * c) < c ^ m ∧
      (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ c)}.Finite

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → ∃ K : ℕ,
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ¬ Squarefree c ∧ ¬ Squarefree (a * b) ∧
      ABC.radical (a * b * c) ^ (m + 1) < c ^ m ∧
      K * ABC.radical (a * b * c) ^ 2 < a * b * c ∧
      ABC.radical c ^ (2 * m) * ABC.radical (a * b * c) < c ^ m ∧
      (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ c)}.Finite

theorem main : H1 → H2 → OMA.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1_H2_R1
