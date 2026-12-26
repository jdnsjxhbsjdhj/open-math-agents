import OMAReductions.R_ScholzConjecture_scholz_conjecture_R1_H2_R2

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → Odd n →
    ¬ (∃ (E : Finset ℕ) (r : ℕ) (a t : ℕ → ℕ),
      1 ∈ E ∧ n ∈ E ∧ E.card = additionChainLength n + 1 ∧
      (∀ i < r, 0 < a i ∧ a i ∈ E) ∧
      (∀ e ∈ E, 1 < e → ∃ i < r, ∃ b ∈ E, 0 < b ∧ b ≤ t i ∧ e = a i + b) ∧
      (∑ i ∈ Finset.range r, t i) ≤ n - 1) →
    additionChainLength (2^n-1) ≤ n-1+additionChainLength n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n →
    ¬ (∃ (E : Finset ℕ) (r : ℕ) (a t : ℕ → ℕ),
      1 ∈ E ∧ n ∈ E ∧ E.card = additionChainLength n + 1 ∧
      (∀ i < r, 0 < a i ∧ a i ∈ E) ∧
      (∀ e ∈ E, 1 < e → ∃ i < r, ∃ b ∈ E, 0 < b ∧ b ≤ t i ∧ e = a i + b) ∧
      (∑ i ∈ Finset.range r, t i) ≤ n - 1) →
    additionChainLength (2^n-1) ≤ n-1+additionChainLength n

theorem main : H1 → H2 → OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R2_H1_R1
