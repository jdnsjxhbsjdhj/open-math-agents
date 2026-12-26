import OMAReductions.R_Green59_green_59_R1_H2_R1_H2_R1

/-!
Split tail 3 ≤ j at j = 303.
-/

namespace OMA.R_Green59_green_59_R1_H2_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ j : ℕ, 3 ≤ j → j ≤ 303 → ∀ᶠ y : ℕ in Filter.atTop,
    ∀ n : ℕ, 2 ≤ n → n < (y+1)^j →
      (∀ p ∈ n.primeFactors, y < p) →
      800*n^2 > y^5 →
      n.primeFactorsList.length < j →
      ∃ l r : List ℕ, l.prod + r.prod = n ∧
        l.length ≤ 2*j-1 ∧ r.length ≤ 2*j-1 ∧
        (∀ a ∈ l, 0 < a ∧ a ≤ y) ∧
        (∀ a ∈ r, 0 < a ∧ a ≤ y)

def H2 : Prop :=
  ∀ j : ℕ, 303 < j → ∀ᶠ y : ℕ in Filter.atTop,
    ∀ n : ℕ, 2 ≤ n → n < (y+1)^j →
      (∀ p ∈ n.primeFactors, y < p) →
      800*n^2 > y^5 →
      n.primeFactorsList.length < j →
      ∃ l r : List ℕ, l.prod + r.prod = n ∧
        l.length ≤ 2*j-1 ∧ r.length ≤ 2*j-1 ∧
        (∀ a ∈ l, 0 < a ∧ a ≤ y) ∧
        (∀ a ∈ r, 0 < a ∧ a ≤ y)

theorem main : H1 → H2 → OMA.R_Green59_green_59_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 303
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_Green59_green_59_R1_H2_R1_H2_R1_H2_R1
