import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H3_R1

open NumberField OeisA38552

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 300 → 30256 < 2 * p → p.Prime → Even e → IsFundamentalDiscr (-(e : ℤ)) →
    classNumberOfDiscriminant (-(e : ℤ)) = 2 * p →
    IsGreatest {m : ℕ | Even m ∧ IsFundamentalDiscr (-(m : ℤ)) ∧
      classNumberOfDiscriminant (-(m : ℤ)) = 2 * p} e →
    (∃ a : ℕ, Odd a ∧ IsFundamentalDiscr (-(a : ℤ)) ∧
      classNumberOfDiscriminant (-(a : ℤ)) = 2 * p) →
    ∃ (d q : ℕ) (x y : ℤ), e < d ∧ Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      q.Prime ∧ 2 < q ∧ 4 * q < d ∧ ¬ (q : ℤ) ∣ x ∧
      x ^ 2 + (d : ℤ) * y ^ 2 = 4 * (q : ℤ) ^ p ∧
      Even (classNumberOfDiscriminant (-(d : ℤ))) ∧
      0 < classNumberOfDiscriminant (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) < 4 * p

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → 30256 < 2 * p → p.Prime → Even e → IsFundamentalDiscr (-(e : ℤ)) →
    classNumberOfDiscriminant (-(e : ℤ)) = 2 * p →
    IsGreatest {m : ℕ | Even m ∧ IsFundamentalDiscr (-(m : ℤ)) ∧
      classNumberOfDiscriminant (-(m : ℤ)) = 2 * p} e →
    (∃ a : ℕ, Odd a ∧ IsFundamentalDiscr (-(a : ℤ)) ∧
      classNumberOfDiscriminant (-(a : ℤ)) = 2 * p) →
    ∃ (d q : ℕ) (x y : ℤ), e < d ∧ Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      q.Prime ∧ 2 < q ∧ 4 * q < d ∧ ¬ (q : ℤ) ∣ x ∧
      x ^ 2 + (d : ℤ) * y ^ 2 = 4 * (q : ℤ) ^ p ∧
      Even (classNumberOfDiscriminant (-(d : ℤ))) ∧
      0 < classNumberOfDiscriminant (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) < 4 * p

theorem main : H1 → H2 → OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1.H3 := by
  intro h1 h2 p e
  by_cases hle : p ≤ 300
  · exact h1 p e hle
  · exact h2 p e (by omega)

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H3_R1
