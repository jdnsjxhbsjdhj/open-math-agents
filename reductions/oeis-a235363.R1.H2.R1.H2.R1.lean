import OMAReductions.R_oeis_a235363_R1_H2_R1

/-!
Split tail 100000 < n at n = 101000.
-/

namespace OMA.R_oeis_a235363_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 100000 < n → n ≤ 101000 → ¬ (2 * n + 1).Prime → Squarefree (2 * n + 1) →
    (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 101000 < n → ¬ (2 * n + 1).Prime → Squarefree (2 * n + 1) →
    (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a235363_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 101000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a235363_R1_H2_R1_H2_R1
