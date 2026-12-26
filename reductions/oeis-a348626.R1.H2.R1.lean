import OMAReductions.R_oeis_a348626_R1
import Mathlib

/-!
# Which near-integer events can drive the intermediate losses?
Credit: @Zihanbubu. OEIS A348626 (Max Alekseyev, David desJardins).
We use @jh005479-sudo's remainder bounds and the original formalization
by Sudharsan Rajendiran. Source: https://oeis.org/A348626.

At step n, write A for the next greedy denominator, g for the old gap
and d = A - sqrt(1/g) for the one-sided rounding error. The new cubic
remainder is between d and 6d. We separate the harmonic weight of
exponentially close hits from avoidance of a much deeper band.
The lower end of that band matters: even closer hits are allowed,
because they contribute nothing to the exact truncated series in H2.
Both Diophantine conditions below remain open.
-/

namespace OMA.R_oeis_a348626_R1_H2_R1
open Filter Finset OMA.S_oeis_a348626
open scoped Topology

def H1 : Prop :=
  let gap := fun n : ℕ => 1 - ((st n).1 : ℝ)
  let δ := fun n : ℕ => (a (n+1) : ℝ) - Real.sqrt (1 / gap n)
  Summable (fun n => if δ n < 6 * Real.exp (-(n : ℝ)) then 1 / ((n : ℝ) + 1) else 0)

def H2 : Prop :=
  let gap := fun n : ℕ => 1 - ((st n).1 : ℝ)
  let δ := fun n : ℕ => (a (n+1) : ℝ) - Real.sqrt (1 / gap n)
  let w := fun n : ℕ => (2/3 : ℝ)^(n+1)
  ∀ᶠ n : ℕ in atTop, 6 * Real.exp (-(1 / ((n : ℝ) + 1) / w n)) ≤ δ n ∨
    δ n ≤ Real.exp (-(1 / w n))

theorem main : H1 → H2 → OMA.R_oeis_a348626_R1.H2 := by
  intro hfreq hband
  let gap := fun n : ℕ => 1 - ((st n).1 : ℝ)
  let δ := fun n : ℕ => (a (n+1) : ℝ) - Real.sqrt (1 / gap n)
  let w := fun n : ℕ => (2/3 : ℝ)^(n+1)
  let C := fun n : ℕ => (a (n+1) : ℝ)^3 * gap (n+1)
  let L := fun n : ℕ => w n * Real.log (6 / C n)
  let E := fun n : ℕ =>
    if δ n < 6 * Real.exp (-(n : ℝ)) then 1 / ((n : ℝ) + 1) else 0
  change Summable E at hfreq
  change ∀ᶠ n : ℕ in atTop, 6 * Real.exp (-(1 / ((n : ℝ) + 1) / w n)) ≤ δ n ∨
      δ n ≤ Real.exp (-(1 / w n)) at hband
  have bounds (n : ℕ) : 0 < C n ∧ δ n ≤ C n ∧ C n ≤ 6 * δ n := by
    let A : ℝ := a (n+1)
    let g := gap n
    let r := Real.sqrt (1 / g)
    obtain ⟨hn, _, hlo, hhi⟩ := ParallelA348626.remainder_bounds n
    change 1 < g * A^2 at hlo
    change g * A^2 ≤ 4 at hhi
    have hg : 0 < g := pos_of_mul_pos_left (lt_trans zero_lt_one hlo) (sq_nonneg A)
    have hA : 0 < A := lt_of_le_of_ne (Nat.cast_nonneg _) (by
      intro hzero
      rw [← hzero] at hlo
      norm_num at hlo)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have he : g * r^2 = 1 := by
      unfold r
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have hd : 0 ≤ A - r := by
      apply sub_nonneg.mpr
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le h.le 2) hg.le]
    have aux : g * A * r ≤ 2 := by
      nlinarith [mul_nonneg hg.le (sq_nonneg (A - 2*r))]
    have low : 1 ≤ g * A * (A+r) := by nlinarith [show 0 ≤ g*A*r by positivity]
    have high : g * A * (A+r) ≤ 6 := by nlinarith
    have step : gap (n+1) = g - 1 / A^2 := by
      have recEq : (st (n+1)).1 = (st n).1 + 1 / (a (n+1) : ℚ)^2 := rfl
      unfold g A gap
      rw [recEq]
      push_cast
      ring
    have id : C n = (A - r) * (g * A * (A + r)) := by
      change A^3 * gap (n+1) = _
      rw [step]
      calc
        _ = g*A^3 - A := by field_simp
        _ = _ := by linear_combination A * he
    refine ⟨mul_pos (pow_pos hA 3) hn, ?_⟩
    change A - r ≤ C n ∧ C n ≤ 6 * (A - r)
    rw [id]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left low hd, mul_le_mul_of_nonneg_left high hd]
  have hs : Summable (fun n : ℕ => (n : ℝ) * w n) := by
    have h := (summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (2/3:ℝ)) (by norm_num)).mul_right (2/3:ℝ)
    simpa only [w, pow_one, pow_succ, pow_zero, one_mul, mul_assoc] using h
  change Summable (fun n => if (8/9:ℝ)^n < L n ∧ L n < 1 then L n else 0)
  apply Summable.of_norm_bounded_eventually (hs.add hfreq)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hband] with n hn
  obtain ⟨hc, hlow, hhigh⟩ := bounds n
  have hw : 0 < w n := by unfold w; positivity
  have hE : 0 ≤ E n := by unfold E; split <;> positivity
  have up (b : ℝ) (h : 6 * Real.exp (-b) ≤ δ n) : L n ≤ w n * b := by
    apply mul_le_mul_of_nonneg_left _ hw.le
    apply (Real.log_le_iff_le_exp (by positivity)).2
    rw [Real.exp_neg, ← div_eq_mul_inv] at h
    rw [div_le_iff₀ hc, mul_comm]
    exact (div_le_iff₀ (Real.exp_pos _)).mp (h.trans hlow)
  change ‖if (8/9:ℝ)^n < L n ∧ L n < 1 then L n else 0‖ ≤ (n : ℝ) * w n + E n
  split
  · rename_i h
    rw [Real.norm_of_nonneg (le_of_lt (lt_trans (by positivity) h.1))]
    by_cases hh : δ n < 6 * Real.exp (-(n : ℝ))
    · rcases hn with hb | hb
      · have e := up _ hb
        rw [mul_div_cancel₀ _ hw.ne'] at e
        unfold E
        rw [if_pos hh]
        exact e.trans (le_add_of_nonneg_left (by positivity))
      · have lo : 1 / w n ≤ Real.log (6 / C n) := by
          apply (Real.le_log_iff_exp_le (by positivity)).2
          rw [Real.exp_neg, ← one_div] at hb
          have aux := (le_div_iff₀ (Real.exp_pos _)).mp hb
          rw [le_div_iff₀ hc]
          nlinarith [mul_le_mul_of_nonneg_right hhigh (Real.exp_pos (1/w n)).le]
        have hle := (div_le_iff₀ hw).mp lo
        unfold L at h
        nlinarith [h.2]
    · have e := up _ (le_of_not_gt hh)
      rw [mul_comm] at e
      exact e.trans (le_add_of_nonneg_right hE)
  · rw [norm_zero]
    positivity

end OMA.R_oeis_a348626_R1_H2_R1
