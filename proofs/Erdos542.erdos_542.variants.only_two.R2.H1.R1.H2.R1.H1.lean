import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1
import Mathlib

-- Agent: claude
-- Model: claude-opus-5-6

/-!
The sum over the fixed pool without the condition on p is called T n.
Passing from n to n + 6 changes T by an explicit rational function, bounded by
(3/4) (1/n - 1/(n+6)) in absolute value. So T n + 3/(4n) decreases and T n - 3/(4n)
increases along steps of 6, and six base values give 4/11 ≤ T n ≤ 10/11.
For p = 7 the omitted multiples of 7 are exactly (1/7) T (n/7).
-/

namespace E542Pool

/-- The pool without the condition on p. -/
def S (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m => n < 3 * m ∧ (2 ∣ m → 3 * (m / 2) ≤ n))

def T (n : ℕ) : ℚ := ∑ m ∈ S n, (1 : ℚ) / m

theorem mem_S (n m : ℕ) :
    m ∈ S n ↔ (1 ≤ m ∧ m ≤ n) ∧ n < 3 * m ∧ (2 ∣ m → 3 * (m / 2) ≤ n) := by
  simp [S]

theorem step_set (n a o : ℕ) (hn : 12 ≤ n) (ha : a = n / 3) (ho : o = n + 1 + n % 2) :
    insert (a + 1) (insert (a + 2) (S (n + 6))) =
      insert o (insert (o + 2) (insert (o + 4)
        (insert (2 * (a + 1)) (insert (2 * (a + 2)) (S n))))) := by
  ext m
  simp only [Finset.mem_insert, mem_S]
  omega

theorem step_sum (n a o : ℕ) (hn : 12 ≤ n) (ha : a = n / 3) (ho : o = n + 1 + n % 2) :
    T (n + 6) - T n = 1 / (o : ℚ) + 1 / (o + 2 : ℕ) + 1 / (o + 4 : ℕ) + 1 / (2 * (a + 1) : ℕ)
      + 1 / (2 * (a + 2) : ℕ) - 1 / (a + 1 : ℕ) - 1 / (a + 2 : ℕ) := by
  have h := congrArg (fun s : Finset ℕ => ∑ m ∈ s, (1 : ℚ) / m) (step_set n a o hn ha ho)
  iterate 7 rw [Finset.sum_insert (by simp only [Finset.mem_insert, mem_S]; omega)] at h
  unfold T
  linarith

theorem step_bound (n : ℕ) (hn : 12 ≤ n) :
    T (n + 6) - T n ≤ 3 / 4 * (1 / (n : ℚ) - 1 / ((n : ℚ) + 6)) ∧
    -(3 / 4 * (1 / (n : ℚ) - 1 / ((n : ℚ) + 6))) ≤ T (n + 6) - T n := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r : ℕ, r < 6 ∧ n = 6 * t + 12 + r :=
    ⟨(n - 12) / 6, (n - 12) % 6, by omega, by omega⟩
  rw [step_sum _ (2 * t + 4 + r / 3) (6 * t + 13 + 2 * ((r + 1) / 2)) hn (by omega) (by omega)]
  interval_cases r <;> push_cast <;> constructor <;> field_simp <;> rw [← sub_nonneg] <;> ring_nf <;>
    positivity

theorem upper (k r : ℕ) (hr : r < 6) :
    T (120 + r + 6 * k) + 3 / 4 * (1 / ((120 + r + 6 * k : ℕ) : ℚ)) ≤ 10 / 11 := by
  induction k with
  | zero => interval_cases r <;> decide +kernel
  | succ k ih =>
    have h := (step_bound (120 + r + 6 * k) (by omega)).1
    rw [show 120 + r + 6 * (k + 1) = 120 + r + 6 * k + 6 by ring]
    generalize 120 + r + 6 * k = n at *
    push_cast at *
    linarith

theorem lower (k r : ℕ) (hr : r < 6) :
    4 / 11 ≤ T (12 + r + 6 * k) - 3 / 4 * (1 / ((12 + r + 6 * k : ℕ) : ℚ)) := by
  induction k with
  | zero => interval_cases r <;> decide +kernel
  | succ k ih =>
    have h := (step_bound (12 + r + 6 * k) (by omega)).2
    rw [show 12 + r + 6 * (k + 1) = 12 + r + 6 * k + 6 by ring]
    generalize 12 + r + 6 * k = n at *
    push_cast at *
    linarith

theorem T_le (n : ℕ) (hn : 120 ≤ n) : T n ≤ 10 / 11 := by
  have h := upper ((n - 120) / 6) ((n - 120) % 6) (by omega)
  rw [show 120 + (n - 120) % 6 + 6 * ((n - 120) / 6) = n by omega] at h
  have : (0 : ℚ) ≤ 3 / 4 * (1 / (n : ℚ)) := by positivity
  linarith

theorem le_T (n : ℕ) (hn : 12 ≤ n) : 4 / 11 ≤ T n := by
  have h := lower ((n - 12) / 6) ((n - 12) % 6) (by omega)
  rw [show 12 + (n - 12) % 6 + 6 * ((n - 12) / 6) = n by omega] at h
  have : (0 : ℚ) ≤ 3 / 4 * (1 / (n : ℚ)) := by positivity
  linarith

/-- The filtered sum of the statement, in ℚ. -/
def W (n p : ℕ) : ℚ := ∑ m ∈ (Finset.Icc 1 n).filter
  (fun m => n < 3 * m ∧ ¬ p ∣ m ∧ (2 ∣ m → 3 * (m / 2) ≤ n)), (1 : ℚ) / m

theorem W_le (n p : ℕ) : W n p ≤ T n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun _ _ h => ⟨h.1, h.2.2⟩)
    fun _ _ _ => by positivity

theorem multiples (n : ℕ) :
    ∑ m ∈ (S n).filter (fun m => 7 ∣ m), (1 : ℚ) / m = 1 / 7 * T (n / 7) := by
  rw [T, Finset.mul_sum]
  refine Finset.sum_nbij' (fun m => m / 7) (fun m => 7 * m) ?_ ?_ ?_ ?_ ?_ <;> intro m hm
  iterate 4 (simp only [Finset.mem_filter, mem_S] at *; omega)
  · obtain ⟨c, rfl⟩ := (Finset.mem_filter.mp hm).2
    rw [Nat.mul_div_cancel_left c (by norm_num)]
    push_cast
    rw [div_mul_div_comm, one_mul]

theorem W_seven (n : ℕ) : W n 7 = T n - 1 / 7 * T (n / 7) := by
  have h := Finset.sum_filter_add_sum_filter_not (S n) (fun m => 7 ∣ m) (fun m => (1 : ℚ) / m)
  rw [multiples] at h
  have e : (S n).filter (fun m => ¬ 7 ∣ m) = (Finset.Icc 1 n).filter
      (fun m => n < 3 * m ∧ ¬ 7 ∣ m ∧ (2 ∣ m → 3 * (m / 2) ≤ n)) := by
    ext m
    simp only [Finset.mem_filter, S]
    tauto
  rw [e] at h
  change _ + W n 7 = T n at h
  linarith

theorem small : ∀ n ∈ Finset.Icc 49 119, 1 / 7 + W n 7 ≤ 1 := by
  decide +kernel

theorem bound (n p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hn : p * p ≤ n) :
    1 / (p : ℚ) + W n p ≤ 1 := by
  by_cases h : 11 ≤ p
  · have h1 := (W_le n p).trans (T_le n (by nlinarith))
    have h2 : 1 / (p : ℚ) ≤ 1 / 11 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    linarith
  · obtain rfl : p = 7 := by interval_cases p <;> norm_num at *
    push_cast
    by_cases hs : n ≤ 119
    · exact small n (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
    · have h1 := T_le n (by omega)
      have h2 := le_T (n / 7) (by omega)
      rw [W_seven]
      linarith

end E542Pool

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1.H1 := by
  intro n p hp h7 hn _
  have h := E542Pool.bound n p hp h7 hn
  unfold E542Pool.W at h
  have h2 := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h2
  exact h2
