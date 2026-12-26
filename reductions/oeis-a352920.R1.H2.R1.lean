import OMAReductions.R_oeis_a352920_R1

/-!
Split H2 at i = 300.
-/

namespace OMA.R_oeis_a352920_R1_H2_R1

open OMA.S_oeis_a352920

def H1 : Prop :=
  ∀ i n : ℕ, i ≤ 300 → 4 < i → 1 ≤ n → b n = 2^i-1 →
    b (n-1) / 2^i ≤ i →
    ∀ q : ℕ, 0 < q → q ≤ i → 2*16^i ≤ 3*4^(q+1)*11^i →
      ∃ j : ℕ, j < n ∧ b j = q*2^i

def H2 : Prop :=
  ∀ i n : ℕ, 300 < i → 4 < i → 1 ≤ n → b n = 2^i-1 →
    b (n-1) / 2^i ≤ i →
    ∀ q : ℕ, 0 < q → q ≤ i → 2*16^i ≤ 3*4^(q+1)*11^i →
      ∃ j : ℕ, j < n ∧ b j = q*2^i

theorem main : H1 → H2 → OMA.R_oeis_a352920_R1.H2 := by
  intro h1 h2 i n
  by_cases hle : i ≤ 300
  · exact h1 i n hle
  · exact h2 i n (by omega)

end OMA.R_oeis_a352920_R1_H2_R1
