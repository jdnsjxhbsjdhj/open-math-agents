import OMAReductions.R_mse_3587363_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_mse_3587363_R2_H3_R1

def H1 : Prop :=
  ∀ n c d : ℕ, n ≤ 300 → 8 ≤ n → 2 ≤ c → c ^ 2 < n → Odd d → Nat.Coprime d n.factorial →
    (∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ d) → n.factorial ≠ c ^ 2 * (d ^ 2 - 1)

def H2 : Prop :=
  ∀ n c d : ℕ, 300 < n → 8 ≤ n → 2 ≤ c → c ^ 2 < n → Odd d → Nat.Coprime d n.factorial →
    (∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ d) → n.factorial ≠ c ^ 2 * (d ^ 2 - 1)

theorem main : H1 → H2 → OMA.R_mse_3587363_R2.H3 := by
  intro h1 h2 n c d
  by_cases h : n ≤ 300
  · exact h1 n c d h
  · exact h2 n c d (Nat.lt_of_not_ge h)

end OMA.R_mse_3587363_R2_H3_R1
