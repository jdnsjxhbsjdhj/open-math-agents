import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R1

namespace OMA.R_Erdos1049_erdos_1049_R1_H2_R1_H2_R1

private def S (a b : ℤ) (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range N, ((n + 1).divisors.card : ℤ) * b ^ (n + 1) * a ^ (N - (n + 1))

private theorem step (a b : ℤ) (n : ℕ) :
    S a b (n + 1) = a * S a b n + ((n + 1).divisors.card : ℤ) * b ^ (n + 1) := by
  unfold S
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [show n + 1 - (i + 1) = n - (i + 1) + 1 by omega, pow_succ]
  ring

/-- Exponential separation absorbs a quadratic factor, including the next divisor digit. -/
def H1 : Prop :=
  ∀ a b d : ℤ, 1 < b → b < a → 0 < d → ∃ k : ℕ, ∀ n : ℕ, k ≤ n →
    (n + 2 : ℤ) * (d * (n + 1 : ℤ) * b ^ (n + 1) * a +
      d * ((n + 1).divisors.card : ℤ) * b ^ (n + 1)) < a ^ n

/-- Every integer trajectory of the forced recurrence eventually leaves the
interval [0,a^n/(n+1)). The starting index and initial value are unrestricted. -/
def H2 : Prop :=
  ∀ a b : ℤ, 1 < b → b < a → a.natAbs.Coprime b.natAbs →
    ∀ d : ℤ, 0 < d → ∀ k : ℕ, ∀ u : ℕ → ℤ,
      (∀ n : ℕ, k ≤ n →
        u (n + 1) + d * ((n + 1).divisors.card : ℤ) * b ^ (n + 1) = a * u n) →
      ∃ n : ℕ, k ≤ n ∧ (u n < 0 ∨ a ^ n ≤ (n + 1 : ℤ) * u n)

theorem main : H1 → H2 → OMA.R_Erdos1049_erdos_1049_R1_H2_R1.H2 := by
  intro hg he a b hb hab hc d hd
  change ∃ n : ℕ, d * (n + 1 : ℤ) * b ^ (n + 1) * a <
    (a - b) ^ 2 * ((-(d * S a b n)) % a ^ n)
  by_contra! h
  have ha : 0 < a := by omega
  let u : ℕ → ℤ := fun n => (-(d * S a b n)) % a ^ n
  let t : ℕ → ℤ := fun n => d * ((n + 1).divisors.card : ℤ) * b ^ (n + 1)
  have hu (n : ℕ) : 0 ≤ u n := Int.emod_nonneg _ (pow_ne_zero _ ha.ne')
  have ht (n : ℕ) : 0 ≤ t n := by unfold t; positivity
  obtain ⟨k, hk⟩ := hg a b d hb hab hd
  have strong (n : ℕ) (hn : k ≤ n) : (n + 2 : ℤ) * (u n + t n) < a ^ n := by
    have hs : 1 ≤ (a - b) ^ 2 := by nlinarith [show 1 ≤ a - b by omega]
    have hu' := (le_mul_of_one_le_left (hu n) hs).trans (h n)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left hu' _) (by positivity)) (hk n hn)
  have small (n : ℕ) (hn : k ≤ n) : 2 * (u n + t n) < a ^ n :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) (add_nonneg (hu n) (ht n))) (strong n hn)
  have bound (n : ℕ) (hn : k ≤ n) : u n < a ^ n := by
    have := small n hn
    have := hu n
    have := ht n
    omega
  have recu (n : ℕ) (hn : k ≤ n) : u (n + 1) + t n = a * u n := by
    have hm : u (n + 1) + t n ≡ a * u n [ZMOD a ^ (n + 1)] := by
      have h₁ : u (n + 1) ≡ -(d * S a b (n + 1)) [ZMOD a ^ (n + 1)] := by
        simp [Int.ModEq, u]
      have h₂ : -(d * S a b n) ≡ u n [ZMOD a ^ n] := by simp [Int.ModEq, u]
      apply (h₁.add_right (t n)).trans
      rw [step, show -(d * (a * S a b n + ((n + 1).divisors.card : ℤ) * b ^ (n + 1))) +
          t n = a * -(d * S a b n) by unfold t; ring, pow_succ']
      exact h₂.mul_left'
    have hl : u (n + 1) + t n < a ^ (n + 1) := by
      have hnext := small (n + 1) (by omega)
      have hnow := small n hn
      have hpow : a ^ n ≤ a ^ (n + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) (by omega)
      have := hu n
      have := ht (n + 1)
      omega
    have hr : a * u n < a ^ (n + 1) := by
      rw [pow_succ']
      exact mul_lt_mul_of_pos_left (bound n hn) ha
    unfold Int.ModEq at hm
    rwa [Int.emod_eq_of_lt (add_nonneg (hu _) (ht _)) hl,
      Int.emod_eq_of_lt (mul_nonneg ha.le (hu _)) hr] at hm
  obtain ⟨n, hn, hbad⟩ := he a b hb hab hc d hd k u recu
  refine hbad.elim (not_lt.mpr (hu n)) (not_le.mpr ?_)
  exact lt_of_le_of_lt (mul_le_mul (by omega) (le_add_of_nonneg_right (ht n))
    (hu n) (by positivity)) (strong n hn)

end OMA.R_Erdos1049_erdos_1049_R1_H2_R1_H2_R1
