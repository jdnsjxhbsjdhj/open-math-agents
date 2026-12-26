import OMAReductions.R_Erdos15_erdos_15_R1

/-!
Write r k for the reciprocal of prime number k (starting at zero).
The imbalance between the two successive drops of r in each pair has an
absolutely convergent tail, by monotonicity. We ask that these tails themselves
be absolutely summable. This sufficient condition is stronger than the
conditional convergence needed after summation by parts.
-/

namespace OMA.R_Erdos15_erdos_15_R1_H2_R1

open Filter Topology Finset



/-- Zero density of primes along the even indices. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * (1 / ((2*n).nth Nat.Prime : ℝ))) atTop (𝓝 0)

/-- Cancellation between adjacent reciprocal prime gaps. The recurrence and
decay of f uniquely specify f as the tail of the unweighted imbalances. -/
def H2 : Prop :=
  ∃ f : ℕ → ℝ, Summable f ∧ ∀ i : ℕ, f i - f (i+1) =
    ((1 / ((2*i).nth Nat.Prime : ℝ)) - (1 / ((2*i+1).nth Nat.Prime : ℝ))) - ((1 / ((2*i+1).nth Nat.Prime : ℝ)) - (1 / ((2*(i+1)).nth Nat.Prime : ℝ)))

lemma r_pos (k : ℕ) : 0 < (1 / (k.nth Nat.Prime : ℝ)) := by
  have hp : 0 < k.nth Nat.Prime :=
    lt_of_lt_of_le (by simp : 0 < Nat.nth Nat.Prime 0)
      (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.zero_le k))
  positivity

lemma r_anti : Antitone (fun k : ℕ => 1 / (k.nth Nat.Prime : ℝ)) := by
  intro a b h
  have hp : 0 < a.nth Nat.Prime :=
    lt_of_lt_of_le (by simp : 0 < Nat.nth Nat.Prime 0)
      (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.zero_le a))
  apply one_div_le_one_div_of_le (by exact_mod_cast hp)
  exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime h

theorem main : H1 → H2 → OMA.R_Erdos15_erdos_15_R1.H2 := by
  intro hd ⟨f, hf, he⟩
  have bound (i : ℕ) : |f i| ≤ (1 / ((2*i).nth Nat.Prime : ℝ)) := by
    have aux (n : ℕ) (hn : i ≤ n) : |f i| ≤ (1 / ((2*i).nth Nat.Prime : ℝ)) - (1 / ((2*n).nth Nat.Prime : ℝ)) + |f n| := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n _ ih =>
        have step : |f n - f (n+1)| ≤ (1 / ((2*n).nth Nat.Prime : ℝ)) - (1 / ((2*(n+1)).nth Nat.Prime : ℝ)) := by
          rw [he, abs_le]
          constructor <;> linarith [r_anti (show 2*n ≤ 2*n+1 by omega),
            r_anti (show 2*n+1 ≤ 2*(n+1) by omega)]
        linarith [abs_sub_abs_le_abs_sub (f n) (f (n+1))]
    have lim := (tendsto_const_nhds (x := (1 / ((2*i).nth Nat.Prime : ℝ)))).add hf.tendsto_atTop_zero.abs
    simp only [abs_zero, add_zero] at lim
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop i] with n hn
    linarith [aux n hn, r_pos (2*n)]
  unfold H1 at hd
  let B (n : ℕ) := (n : ℝ) * ((1 / ((2*n).nth Nat.Prime : ℝ)) + f n)
  have hb : Tendsto B atTop (𝓝 0) := by
    have hu := hd.add hd
    rw [zero_add] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · intro n
      exact mul_nonneg (by positivity) (by linarith [(abs_le.mp (bound n)).1])
    · intro n
      dsimp [B]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (abs_le.mp (bound n)).2 _) (by positivity)
  let S (n : ℕ) := B n - ∑ i ∈ range n, f i
  have hs : CauchySeq S := (hb.sub hf.hasSum.tendsto_sum_nat).cauchySeq
  have step (i : ℕ) : S (i+1) - S i =
      (2*(i : ℝ)+2)*(1 / ((2*i+1).nth Nat.Prime : ℝ)) - (2*(i : ℝ)+1)*(1 / ((2*i).nth Nat.Prime : ℝ)) := by
    simp only [S, B, sum_range_succ, Nat.cast_add, Nat.cast_one]
    linear_combination -((i : ℝ)+1) * he i
  intro m hm
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hs (1 / (m : ℝ)) (by positivity)
  refine ⟨N, fun M hM => ?_⟩
  have h := (hN M hM).le
  rw [Real.dist_eq, ← sum_Ico_sub S hM] at h
  simp only [step, mul_one_div] at h
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h

end OMA.R_Erdos15_erdos_15_R1_H2_R1
