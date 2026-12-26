import OMAReductions.R_Erdos383_erdos_383_R1

namespace OMA.R_Erdos383_erdos_383_R1_H2_R2

open scoped Classical

/-- Finite inclusion-exclusion with a uniform one-sided error per intersection.
The total error budget is strictly smaller than the predicted survivor count. -/
def H1 : Prop :=
  ∀ (P S : Finset ℕ) (f : ℕ → ℕ → ℝ) (c ε : ℝ),
    (S.powerset.card : ℝ) * ε < P.card * (1 - c) ^ S.card →
    (∀ T ∈ S.powerset, P.card * (-c) ^ T.card - ε ≤
      ∑ p ∈ P, ∏ i ∈ T, f p i) →
    0 < ∑ p ∈ P, ∏ i ∈ S, (1 + f p i)

/-- Joint large-factor estimates on a common dyadic interval of primes.
For even sets of shifts this asks for a lower bound on intersection counts,
and for odd sets an upper bound. The parameter c models the single-shift
frequency and can vary with the interval. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    let P := (Finset.Icc X (2 * X)).filter Nat.Prime
    let S := Finset.Icc 1 k
    ∃ c ε : ℝ, 0 ≤ c ∧ c < 1 ∧ 0 ≤ ε ∧
      (S.powerset.card : ℝ) * ε < P.card * (1 - c) ^ S.card ∧
      ∀ T ∈ S.powerset, P.card * (-c) ^ T.card - ε ≤
        ∑ p ∈ P, ∏ i ∈ T,
          if ∃ q : ℕ, q.Prime ∧ q ∣ p ^ 2 + i ∧ p < q then (-1 : ℝ) else 0

lemma inclusion_exclusion : H1 := by
  intro P S f c ε budget bounds
  simp_rw [Finset.prod_one_add]
  rw [Finset.sum_comm]
  apply lt_of_lt_of_le _ (Finset.sum_le_sum bounds)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have model := Finset.prod_one_add (f := fun _ : ℕ => -c) S
  simp only [Finset.prod_const, ← sub_eq_add_neg] at model
  rw [← model]
  exact sub_pos.mpr budget

theorem main : H1 → H2 → OMA.R_Erdos383_erdos_383_R1.H2 := by
  intro sieve estimates k hk N
  obtain ⟨X, hX, h⟩ := estimates k hk N
  obtain ⟨c, ε, _, _, _, budget, bounds⟩ := h
  let P := (Finset.Icc X (2 * X)).filter Nat.Prime
  let S := Finset.Icc 1 k
  let f := fun p i : ℕ =>
    if ∃ q : ℕ, q.Prime ∧ q ∣ p ^ 2 + i ∧ p < q then (-1 : ℝ) else 0
  have pos := sieve P S f c ε budget bounds
  have witness : ∃ p ∈ P, 0 < ∏ i ∈ S, (1 + f p i) := by
    by_contra! hn
    exact pos.not_ge (Finset.sum_nonpos hn)
  obtain ⟨p, hp, hpos⟩ := witness
  obtain ⟨hx, prime⟩ := Finset.mem_filter.mp hp
  refine ⟨p, hX.trans (Finset.mem_Icc.mp hx).1, prime, ?_⟩
  intro i hi q hq hd
  by_contra! hlt
  have bad : ∃ r : ℕ, r.Prime ∧ r ∣ p ^ 2 + i ∧ p < r := ⟨q, hq, hd, hlt⟩
  exact hpos.ne' (Finset.prod_eq_zero hi (by simp [f, bad]))

end OMA.R_Erdos383_erdos_383_R1_H2_R2
