import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1

/-!
Split H4 interval 5 ≤ n at n = 305.
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H4_R1

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 305 → ∀ a : Fin (n - 1 + 4) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 5 - 1 ≤ (subseqSums a).card

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → ∀ a : Fin (n - 1 + 4) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 5 - 1 ≤ (subseqSums a).card

theorem main : H1 → H2 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H4_R1
