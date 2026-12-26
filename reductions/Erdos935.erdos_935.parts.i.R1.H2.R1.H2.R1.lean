import OMAReductions.R_Erdos935_erdos_935_parts_i_R1_H2_R1

/-!
Split tail 1 ≤ r at r = 10.
-/

namespace OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ 10 → ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m) ^ r < n ^ (2 * r + 1)

def H2 : Prop :=
  ∀ r : ℕ, 10 < r → ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m) ^ r < n ^ (2 * r + 1)

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1.H2 := by
  intro h1 h2 r hr
  by_cases hle : r ≤ 10
  · exact h1 r hr hle
  · exact h2 r (by omega)

end OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1_H2_R1
