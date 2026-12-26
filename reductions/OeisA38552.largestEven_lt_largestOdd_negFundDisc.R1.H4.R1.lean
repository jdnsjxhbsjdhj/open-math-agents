import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H4_R1

open NumberField OeisA38552

def H1 : Prop :=
  ∀ n e : ℕ, n ≤ 300 → 30256 < n → Even n → ¬ (n / 2).Prime → Even e →
    IsFundamentalDiscr (-(e : ℤ)) → classNumberOfDiscriminant (-(e : ℤ)) = n →
    IsGreatest {m : ℕ | Even m ∧ IsFundamentalDiscr (-(m : ℤ)) ∧
      classNumberOfDiscriminant (-(m : ℤ)) = n} e →
    (∃ a : ℕ, Odd a ∧ IsFundamentalDiscr (-(a : ℤ)) ∧
      classNumberOfDiscriminant (-(a : ℤ)) = n) →
    ∃ d : ℕ, e < d ∧ Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) = n

def H2 : Prop :=
  ∀ n e : ℕ, 300 < n → 30256 < n → Even n → ¬ (n / 2).Prime → Even e →
    IsFundamentalDiscr (-(e : ℤ)) → classNumberOfDiscriminant (-(e : ℤ)) = n →
    IsGreatest {m : ℕ | Even m ∧ IsFundamentalDiscr (-(m : ℤ)) ∧
      classNumberOfDiscriminant (-(m : ℤ)) = n} e →
    (∃ a : ℕ, Odd a ∧ IsFundamentalDiscr (-(a : ℤ)) ∧
      classNumberOfDiscriminant (-(a : ℤ)) = n) →
    ∃ d : ℕ, e < d ∧ Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) = n

theorem main : H1 → H2 → OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1.H4 := by
  intro h1 h2 n e
  by_cases hle : n ≤ 300
  · exact h1 n e hle
  · exact h2 n e (by omega)

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H4_R1
