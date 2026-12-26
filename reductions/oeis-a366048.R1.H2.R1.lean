import OMAReductions.R_oeis_a366048_R1

/-!
Split tail 50 < n at n = 350.
-/

namespace OMA.R_oeis_a366048_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 50 < n → n ≤ 350 → ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ,
    ∑ i ∈ Finset.range n, (1 : ℚ) / (Nat.divisors (k + i)).card = C

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ,
    ∑ i ∈ Finset.range n, (1 : ℚ) / (Nat.divisors (k + i)).card = C

theorem main : H1 → H2 → OMA.R_oeis_a366048_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a366048_R1_H2_R1
