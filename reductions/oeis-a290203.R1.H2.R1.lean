import OMAReductions.R_oeis_a290203_R1

/-!
Split tail 2 ≤ m at m = 302.
-/

namespace OMA.R_oeis_a290203_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 302 → ¬ (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ q ≤ m ∧ p ^ a ∣ m ∧ m < q + p ^ a) →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → p ∣ m.choose k ∨ r ∣ m.choose k

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → ¬ (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ q ≤ m ∧ p ^ a ∣ m ∧ m < q + p ^ a) →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → p ∣ m.choose k ∨ r ∣ m.choose k

theorem main : H1 → H2 → OMA.R_oeis_a290203_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 302
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a290203_R1_H2_R1
