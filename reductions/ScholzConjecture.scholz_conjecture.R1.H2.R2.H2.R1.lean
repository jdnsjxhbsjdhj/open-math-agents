import OMAReductions.R_ScholzConjecture_scholz_conjecture_R1_H2_R2

/-!
Split tail 0 < m at m = 300.
-/

namespace OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → additionChainLength (2*m) ≤ additionChainLength m →
    ¬ (∃ (E : Finset ℕ) (r : ℕ) (a t : ℕ → ℕ),
      1 ∈ E ∧ (2*m) ∈ E ∧ E.card = additionChainLength (2*m) + 1 ∧
      (∀ i < r, 0 < a i ∧ a i ∈ E) ∧
      (∀ e ∈ E, 1 < e → ∃ i < r, ∃ b ∈ E, 0 < b ∧ b ≤ t i ∧ e = a i + b) ∧
      (∑ i ∈ Finset.range r, t i) ≤ (2*m) - 1) →
    additionChainLength (2^(2*m)-1) ≤ 2*m-1+additionChainLength (2*m)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → additionChainLength (2*m) ≤ additionChainLength m →
    ¬ (∃ (E : Finset ℕ) (r : ℕ) (a t : ℕ → ℕ),
      1 ∈ E ∧ (2*m) ∈ E ∧ E.card = additionChainLength (2*m) + 1 ∧
      (∀ i < r, 0 < a i ∧ a i ∈ E) ∧
      (∀ e ∈ E, 1 < e → ∃ i < r, ∃ b ∈ E, 0 < b ∧ b ≤ t i ∧ e = a i + b) ∧
      (∑ i ∈ Finset.range r, t i) ≤ (2*m) - 1) →
    additionChainLength (2^(2*m)-1) ≤ 2*m-1+additionChainLength (2*m)

theorem main : H1 → H2 → OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R2_H2_R1
