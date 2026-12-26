import OMAReductions.R_mo_207565_R2

-- Reduction mo-207565.R2.H2.R1 of step mo-207565.R2.H2
-- Credit: @V16-git

/-!
# A central window for the signed differences of the primes

Keep only the middle half of each binomial sum. For every order n we prove
an unconditional bound E(n) on the cost of deleting both tails.
On three consecutive orders, scale their central sums by 4, 2 and 1 to
put the binomial weights on a common scale. The two remaining estimates
concern cancellation in the second difference after alternating signs,
and the size of the unsigned sum. Neither needs a prescribed sign pattern.
-/

namespace OMA.R_mo_207565_R2_H2_R1

open Finset OMA.S_mo_207565

/-- Upper bound for the absolute second difference of the alternating profile. -/
def H1 : Prop :=
  let C := fun n : ℕ => ∑ i ∈ range (n+1),
    if n / 4 ≤ i ∧ n / 4 ≤ n - i then
      (-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ) else 0
  ∀ k : ℕ, 100 < k →
    (k : ℤ) * |4 * C (k+1) + 4 * C (k+2) + C (k+3)| ≤ 2^(k+4)

/-- The unsigned mass exceeds the same scale even after allowing for both tails. -/
def H2 : Prop :=
  let C := fun n : ℕ => ∑ i ∈ range (n+1),
    if n / 4 ≤ i ∧ n / 4 ≤ n - i then
      (-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ) else 0
  let E := fun n : ℕ =>
    ((n+1 : ℕ) : ℤ) * ((n.choose (n/4) : ℤ) * (Nat.nth Nat.Prime n : ℤ))
  ∀ k : ℕ, 100 < k →
    2^(k+4) < (k : ℤ) *
      (4 * (|C (k+1)| - 2 * E (k+1)) + 4 * (|C (k+2)| - 2 * E (k+2)) +
        (|C (k+3)| - 2 * E (k+3)))

lemma choose_left (n i j : ℕ) (hi : i ≤ j) (hj : j ≤ n / 2) :
    n.choose i ≤ n.choose j := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma term_bound (n i : ℕ) :
    |(-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ)| ≤
      (n.choose i : ℤ) * (Nat.nth Nat.Prime n : ℤ) := by
  have hp : Nat.nth Nat.Prime (n-i) ≤ Nat.nth Nat.Prime n :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.sub_le _ _)
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Int.abs_natCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (by positivity)

/-- Uniform bound for the signed sum outside the central interval. -/
theorem truncate_bound (n : ℕ) :
  let C := fun n : ℕ => ∑ i ∈ range (n+1),
    if n / 4 ≤ i ∧ n / 4 ≤ n - i then
      (-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ) else 0
  let E := fun n : ℕ =>
    ((n+1 : ℕ) : ℤ) * ((n.choose (n/4) : ℤ) * (Nat.nth Nat.Prime n : ℤ))
  |d n - C n| ≤ E n := by
  let f := fun i : ℕ => (-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ)
  let g := fun i : ℕ => if n/4 ≤ i ∧ n/4 ≤ n-i then f i else 0
  let b := (n.choose (n/4) : ℤ) * (Nat.nth Nat.Prime n : ℤ)
  change |(∑ i ∈ range (n+1), f i) - ∑ i ∈ range (n+1), g i| ≤ ((n+1 : ℕ) : ℤ) * b
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (n+1), b := by
      refine sum_le_sum fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      by_cases h : n/4 ≤ i ∧ n/4 ≤ n-i
      · simp only [g, if_pos h, sub_self, abs_zero]
        unfold b
        positivity
      · have hc : n.choose i ≤ n.choose (n/4) := by
          by_cases hl : i ≤ n/4
          · exact choose_left n i _ hl (by omega)
          · rw [← Nat.choose_symm hin]
            exact choose_left n _ _ (by omega) (by omega)
        simp only [g, if_neg h, sub_zero]
        exact (term_bound n i).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma signed_bound {x y e : ℤ} (hx : x ≤ 0) (h : |x - y| ≤ e) :
    |y| - 2 * e ≤ -y := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rcases le_total y 0 with hy | hy
  · rw [abs_of_nonpos hy]
    omega
  · rw [abs_of_nonneg hy]
    omega

theorem main : H1 → H2 → OMA.R_mo_207565_R2.H2 := by
  intro h₁ h₂ k hk h₁' h₂' h₃'
  let C := fun n : ℕ => ∑ i ∈ range (n+1),
    if n / 4 ≤ i ∧ n / 4 ≤ n - i then
      (-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ) else 0
  let E := fun n : ℕ =>
    ((n+1 : ℕ) : ℤ) * ((n.choose (n/4) : ℤ) * (Nat.nth Nat.Prime n : ℤ))
  have aux (n : ℕ) (hn : d n ≤ 0) : |C n| - 2 * E n ≤ -C n :=
    signed_bound hn (truncate_bound n)
  have hmass :
      4 * (|C (k+1)| - 2 * E (k+1)) + 4 * (|C (k+2)| - 2 * E (k+2)) +
        (|C (k+3)| - 2 * E (k+3)) ≤ |4 * C (k+1) + 4 * C (k+2) + C (k+3)| := by
    apply le_trans _ (neg_le_abs _)
    linarith only [aux _ h₁', aux _ h₂', aux _ h₃']
  exact False.elim ((not_lt_of_ge ((mul_le_mul_of_nonneg_left hmass
    (Int.natCast_nonneg k)).trans (h₁ k hk))) (h₂ k hk))

end OMA.R_mo_207565_R2_H2_R1
