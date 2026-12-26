import OMAReductions.R_oeis_a373610_R1_H1_R1

-- Reduction oeis-a373610.R1.H1.R1.H1.R1 of step oeis-a373610.R1.H1.R1.H1
-- Credit: @MacChan1203

namespace OMA.R_oeis_a373610_R1_H1_R1_H1_R1

open OMA.S_oeis_a373610

-- The bound below follows from Somu and Tran (2024), Lemma 4, since m divides itself.
-- The kernel extends the 2 * 3^a approach of @para1lel (desk note 1007864).
/-- The small-multiplier closure lemma for practical numbers. -/
def H1 : Prop :=
  ∀ m t : ℕ, IsPractical m → 0 < t → t ≤ m + 1 → IsPractical (m * t)

/-- Seek a medium divisor b of the quotient d after removing a smooth
kernel M. The lower size requirement is written without division. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ i a k d b : ℕ,
    let M := 2 * 2^i * 3^a
    n = M * d + k * (3 * k - 2) ∧ 0 < d ∧ b ∣ d ∧
      b ≤ M ∧ d ≤ M * b * b

lemma kernel_practical (h : H1) (i a : ℕ) :
    IsPractical (2 * 2^i * 3^a) := by
  have one : IsPractical 1 := by
    refine ⟨by decide, ?_⟩
    intro m hm
    exact ⟨∅, Finset.empty_subset _, by simp [show m = 0 by omega]⟩
  have base : IsPractical (2 * 2^i) := by
    induction i with
    | zero => simpa using h 1 2 one (by decide) (by decide)
    | succ i ih =>
      rw [pow_succ, ← mul_assoc]
      exact h _ 2 ih (by decide) (by have := ih.1; omega)
  induction a with
  | zero => simpa using base
  | succ a ih =>
    rw [pow_succ, ← mul_assoc]
    apply h _ 3 ih (by decide)
    have hp : 0 < 2^i * 3^a := by positivity
    rw [mul_assoc]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a373610_R1_H1_R1.H1 := by
  intro h cover
  obtain ⟨N, hN⟩ := cover
  change S.Finite
  apply (Set.finite_Iio N).subset
  intro n hn
  change n < N
  by_contra! hlarge
  obtain ⟨i, a, k, d, b, he, hd, hb, hsmall, hsize⟩ := hN n hlarge
  let M : ℕ := 2 * 2^i * 3^a
  obtain ⟨c, rfl⟩ := hb
  have bp : 0 < b := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hd)
  have cp : 0 < c := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hd)
  have hc : c ≤ M * b := by
    apply Nat.le_of_mul_le_mul_left _ bp
    rw [mul_comm b (M * b)]
    exact hsize
  have first : IsPractical (M * b) :=
    h M b (kernel_practical h i a) bp (Nat.le_succ_of_le hsmall)
  apply hn.2
  exact ⟨M * b * c, k, h _ c first cp (Nat.le_succ_of_le hc),
    by rw [mul_assoc M b c]; exact he⟩

end OMA.R_oeis_a373610_R1_H1_R1_H1_R1
