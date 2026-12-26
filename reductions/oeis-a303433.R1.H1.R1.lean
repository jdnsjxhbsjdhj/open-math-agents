import OMAReductions.R_oeis_a303433_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a303433_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 32 ∈ ({7, 15, 27, 31} : Finset ℕ) →
    ∃ B : ℕ, ∀ k : ℕ, OMA.S_oeis_a303433.collatz^[k] n ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 32 ∈ ({7, 15, 27, 31} : Finset ℕ) →
    ∃ B : ℕ, ∀ k : ℕ, OMA.S_oeis_a303433.collatz^[k] n ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a303433_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a303433_R1_H1_R1
