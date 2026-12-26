import OMAReductions.R_oeis_a295124_R1

namespace OMA.R_oeis_a295124_R1_H2_R1

/-- Simultaneous prime extensions certified across all odd squarefree seeds `k ≤ 21`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 21 → Odd k → Squarefree k →
    (∀ l : ℕ, l.Prime → ∃ t : ℕ, ¬ l ∣ t ∧ ∀ d e : ℕ, k = d * e →
      ¬ l ∣ 2 * d + e * t ∧ ¬ l ∣ 2 * d * t + e) →
    ∃ q : ℕ, q.Prime ∧ k < q ∧ ∀ d e : ℕ, k = d * e → (2 * d + e * q).Prime ∧ (2 * d * q + e).Prime

/-- Remaining odd squarefree seeds `21 < k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 21 < k → Odd k → Squarefree k →
    (∀ l : ℕ, l.Prime → ∃ t : ℕ, ¬ l ∣ t ∧ ∀ d e : ℕ, k = d * e →
      ¬ l ∣ 2 * d + e * t ∧ ¬ l ∣ 2 * d * t + e) →
    ∃ q : ℕ, q.Prime ∧ k < q ∧ ∀ d e : ℕ, k = d * e → (2 * d + e * q).Prime ∧ (2 * d * q + e).Prime

theorem main : H1 → H2 → OMA.R_oeis_a295124_R1.H2 := by
  intro h1 h2 k hodd hsf hadm
  by_cases hle : k ≤ 21
  · exact h1 k hle hodd hsf hadm
  · exact h2 k (by omega) hodd hsf hadm

end OMA.R_oeis_a295124_R1_H2_R1
