import OMAReductions.R_oeis_a177356_R1_H2_R3

/-!
Split H1 interval 3 ≤ b at b = 303.
-/

namespace OMA.R_oeis_a177356_R1_H2_R3_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ b : ℕ, 3 ≤ b → b ≤ 303 → ∀ L : ℕ, ∃ n > L, b ∣ n ∧
    ∀ x : ℕ, 0 < x → x < n → b ∣ x →
      ∃ k : ℕ, 0 < k ∧ ∃ d : ℕ → ℕ, (∀ i < k, d i < b) ∧
        |(b : ℤ)^k * x - ∑ i ∈ Finset.range k,
          (b : ℤ)^(k-1-i) * (i+1+n : ℕ) * d i| ≤ 1

def H2 : Prop :=
  ∀ b : ℕ, 303 < b → ∀ L : ℕ, ∃ n > L, b ∣ n ∧
    ∀ x : ℕ, 0 < x → x < n → b ∣ x →
      ∃ k : ℕ, 0 < k ∧ ∃ d : ℕ → ℕ, (∀ i < k, d i < b) ∧
        |(b : ℤ)^k * x - ∑ i ∈ Finset.range k,
          (b : ℤ)^(k-1-i) * (i+1+n : ℕ) * d i| ≤ 1

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R3.H1 := by
  intro h1 h2 b hlo
  by_cases hle : b ≤ 303
  · exact h1 b hlo hle
  · exact h2 b (by omega)

end OMA.R_oeis_a177356_R1_H2_R3_H1_R1
