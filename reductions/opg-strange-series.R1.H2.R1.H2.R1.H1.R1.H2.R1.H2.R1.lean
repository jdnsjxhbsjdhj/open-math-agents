import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Split tail 1 < n at n = 301.
-/

namespace OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Function OMA.S_opg_strange_series

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → ((n % 1024 = 111 ∧ (0x25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591 : ℕ).testBit ((n % 262144) / 1024) = true) ∨
      (n % 1024 = 239 ∧ (0xffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef : ℕ).testBit ((n % 262144) / 1024) = true)) →
    let S : ℕ → ℕ := fun m => (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2
    ∃ r : ℕ, S^[r] n < n

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ((n % 1024 = 111 ∧ (0x25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591 : ℕ).testBit ((n % 262144) / 1024) = true) ∨
      (n % 1024 = 239 ∧ (0xffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef : ℕ).testBit ((n % 262144) / 1024) = true)) →
    let S : ℕ → ℕ := fun m => (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2
    ∃ r : ℕ, S^[r] n < n

theorem main : H1 → H2 → OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
