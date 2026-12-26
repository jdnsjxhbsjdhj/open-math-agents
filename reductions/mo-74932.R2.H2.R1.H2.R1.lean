import OMAReductions.R_mo_74932_R2_H2_R1

/-!
Split tail 209 ≤ k at k = 509.
-/

namespace OMA.R_mo_74932_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 209 ≤ k → k ≤ 509 → ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ E : Finset ℕ,
    (∀ m ∈ E, 0 < m ∧ m < 2^(k+1) ∧ m % 5 = d ∧
      ¬ ∃ w x y : Fin 4 → ℤ,
        (m : ℤ) = (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4)) →
    E.card < 2^(175*k/256-18)

def H2 : Prop :=
  ∀ k : ℕ, 509 < k → ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ E : Finset ℕ,
    (∀ m ∈ E, 0 < m ∧ m < 2^(k+1) ∧ m % 5 = d ∧
      ¬ ∃ w x y : Fin 4 → ℤ,
        (m : ℤ) = (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4)) →
    E.card < 2^(175*k/256-18)

theorem main : H1 → H2 → OMA.R_mo_74932_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 509
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_mo_74932_R2_H2_R1_H2_R1
