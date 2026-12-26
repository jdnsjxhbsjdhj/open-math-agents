import OMAReductions.R_oeis_a214419_R1

open OMA.S_oeis_a214419

private lemma decagonal_le_one {k : ℕ} (hk : k ≤ 1) : decagonal k ≤ 1 := by
  have hc : k = 0 ∨ k = 1 := by omega
  rcases hc with rfl | rfl <;> decide

private lemma decagonal_ge_ten {k : ℕ} (hk : 2 ≤ k) : 10 ≤ decagonal k := by
  unfold decagonal
  have h4 : 5 ≤ 4 * k - 3 := by omega
  calc 10 = 2 * 5 := by norm_num
    _ ≤ k * (4 * k - 3) := Nat.mul_le_mul hk h4

private lemma lo_eq_finset :
    {n : ℕ | 0 < n ∧ n ≤ 9 ∧ ¬ IsSumOfThree n} = (({4, 5, 6, 7, 8, 9} : Finset ℕ) : Set ℕ) := by
  ext n
  simp only [Finset.coe_insert, Finset.coe_singleton]
  constructor
  · intro hn
    have hn0 : 0 < n := hn.1
    have hn9 : n ≤ 9 := hn.2.1
    have hns : ¬ IsSumOfThree n := hn.2.2
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ⟨1, 0, 0, by decide⟩ hns
    · exact absurd ⟨1, 1, 0, by decide⟩ hns
    · exact absurd ⟨1, 1, 1, by decide⟩ hns
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
  · intro hn
    have h49 : 4 ≤ n ∧ n ≤ 9 := by
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    refine ⟨by omega, h49.2, ?_⟩
    rintro ⟨a, b, c, heq⟩
    by_cases ha : 2 ≤ a
    · have := decagonal_ge_ten ha; omega
    · by_cases hb : 2 ≤ b
      · have := decagonal_ge_ten hb; omega
      · by_cases hc : 2 ≤ c
        · have := decagonal_ge_ten hc; omega
        · have := decagonal_le_one (by omega : a ≤ 1)
          have := decagonal_le_one (by omega : b ≤ 1)
          have := decagonal_le_one (by omega : c ≤ 1)
          omega

theorem OMA.solution : OMA.R_oeis_a214419_R1.H1 := by
  unfold OMA.R_oeis_a214419_R1.H1
  rw [lo_eq_finset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  decide
