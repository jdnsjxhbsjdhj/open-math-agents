import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H1_R1

open NumberField OeisA38552 Polynomial

def H1 : Prop :=
  ∀ n r : ℕ, n ≤ 300 → Even n → IsA038552 n r → r % 4 = 2 →
    ∃ k : ℕ, r < k ∧ Odd k ∧ IsFundamentalDiscr (-(k : ℤ)) ∧
      classNumberOfDiscriminant (-(k : ℤ)) = n

def H2 : Prop :=
  ∀ n r : ℕ, 300 < n → Even n → IsA038552 n r → r % 4 = 2 →
    ∃ k : ℕ, r < k ∧ Odd k ∧ IsFundamentalDiscr (-(k : ℤ)) ∧
      classNumberOfDiscriminant (-(k : ℤ)) = n

theorem main : H1 → H2 → OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1.H1 := by
  intro h1 h2 n r
  by_cases hle : n ≤ 300
  · exact h1 n r hle
  · exact h2 n r (by omega)

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H1_R1
