import OMAReductions.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1

/-!
Split tail 5 ≤ r at r = 15.
-/

namespace OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ r : ℕ, 5 ≤ r → r ≤ 15 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ v : Fin r → ℕ, (∀ i, r.Full (v i)) → ∑ i, v i ≠ n

def H2 : Prop :=
  ∀ r : ℕ, 15 < r → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ v : Fin r → ℕ, (∀ i, r.Full (v i)) → ∑ i, v i ≠ n

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1.H2 := by
  intro h1 h2 r hr
  by_cases hle : r ≤ 15
  · exact h1 r hr hle
  · exact h2 r (by omega)

end OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1_H2_R1
