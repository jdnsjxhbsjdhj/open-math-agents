import OMAReductions.R_oeis_a191677_R1

/-!
Split tail 1 < n at n = 300.
-/

namespace OMA.R_oeis_a191677_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → ¬ n.Prime → Odd n → ¬ 3 ∣ n → ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ n.Prime → Odd n → ¬ 3 ∣ n → ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a191677_R1.H2 := by
  intro h1 h2 n hn hnp ho h3
  by_cases hle : n ≤ 300
  · exact h1 n hn hle hnp ho h3
  · exact h2 n (by omega) hnp ho h3

end OMA.R_oeis_a191677_R1_H2_R1
