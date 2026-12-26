import OMAReductions.R_oeis_a234530_R1

/-!
Split H2 at N = 300.
-/

namespace OMA.R_oeis_a234530_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ p : ℕ, N < p ∧ p.Prime ∧
    ∀ r : ℕ, r.Prime → Odd r → r * r ≤ OMA.S_oeis_a234530.q p + 1 →
      ¬ r ∣ OMA.S_oeis_a234530.q p + 1

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ p : ℕ, N < p ∧ p.Prime ∧
    ∀ r : ℕ, r.Prime → Odd r → r * r ≤ OMA.S_oeis_a234530.q p + 1 →
      ¬ r ∣ OMA.S_oeis_a234530.q p + 1

theorem main : H1 → H2 → OMA.R_oeis_a234530_R1.H2 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_oeis_a234530_R1_H2_R1
