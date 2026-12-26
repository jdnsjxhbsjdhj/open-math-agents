import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R2

/-!
Failure at every length forces a large reciprocal sum at the next integer.
The weights below telescope from the first length containing each prime.
-/

namespace OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R1

open Filter Finset
open scoped Asymptotics Nat.Prime


/-- A weak Mertens lower bound in partial summation form.
It also follows by summing the Chebyshev lower bound for π. -/
def H1 : Prop :=
  ∀ᶠ x : ℕ in atTop, Real.log (Real.log (x + 1 : ℝ)) ≤
    2 * ∑ t ∈ range x, (π (t + 1) : ℝ) * (1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2))

/-- The independent pointwise conjecture in Erdős 950, part (iii). -/
def H2 : Prop :=
  Erdos950.f =o[atTop] (fun n : ℕ ↦ Real.log (Real.log n))

lemma weight_nonneg (t : ℕ) : 0 ≤ (1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2)) := by
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

lemma tail_bound (d x : ℕ) (hd : d ≤ x) :
    (∑ t ∈ range x, if d ≤ t then (1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2)) else 0) ≤ 1 / ((d : ℝ) + 1) := by
  rw [← sum_filter]
  have he : (range x).filter (fun t => d ≤ t) = Ico d x := by
    ext t
    simp [and_comm]
  rw [he]
  let g : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 1)
  have hw : (fun t : ℕ => (1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2))) = fun t => g t - g (t + 1) := by
    funext t
    simp [g, Nat.cast_add, add_assoc, one_add_one_eq_two]
  rw [hw, sum_Ico_eq_sub _ hd, sum_range_sub', sum_range_sub']
  dsimp [g]
  linarith [show 0 ≤ 1 / ((x : ℝ) + 1) by positivity]

lemma mass_bound (x : ℕ) :
    (∑ t ∈ range x, ((π x : ℝ) - π (x - (t + 1))) * (1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2))) ≤ Erdos950.f (x + 1) := by
  have term (t : ℕ) :
      ((π x : ℝ) - π (x - (t + 1))) * (1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2)) =
        ∑ p ∈ x.primesLE, if x - p ≤ t then (1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2)) else 0 := by
    rw [← sum_filter]
    have he : x.primesLE.filter (fun p => x - p ≤ t) =
        x.primesLE \ (x - (t + 1)).primesLE := by
      ext p
      simp only [mem_filter, Nat.mem_primesLE, Finset.mem_sdiff]
      have hp : p.Prime → 0 < p := fun h => h.pos
      grind
    rw [he, sum_const, nsmul_eq_mul, card_sdiff_of_subset
      (Nat.primesLE_mono (Nat.sub_le x (t + 1))), Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting, Nat.cast_sub
      (Nat.monotone_primeCounting (Nat.sub_le x (t + 1)))]
  simp_rw [term]
  rw [sum_comm]
  unfold Erdos950.f
  have he : (range (x + 1)).filter Prime = x.primesLE := by
    ext p
    simp [Nat.primesLE_eq_filter_range, Nat.prime_iff]
  rw [he]
  refine sum_le_sum fun p hp => ?_
  have h := Nat.le_of_mem_primesLE hp
  refine (tail_bound (x - p) x (Nat.sub_le _ _)).trans (le_of_eq ?_)
  rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
  ring_nf

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2.H2 := by
  intro h1 h2 j hj
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hs := Asymptotics.IsLittleO.bound h2 (show 0 < 1 / (4 * (j : ℝ)) by positivity)
  filter_upwards [h1, (tendsto_add_atTop_nat 1).eventually hs, eventually_ge_atTop 3]
    with x hx hf h3
  by_contra! bad
  have hsum : (∑ t ∈ range x, (π (t + 1) : ℝ) * (1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2))) ≤
      (j : ℝ) * Erdos950.f (x + 1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_bound x) hj'.le)
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    have ht' := mem_range.mp ht
    have hb := bad (x - (t + 1)) (by omega)
    rw [show x - (x - (t + 1)) = t + 1 by omega] at hb
    have hr : (j : ℝ) * π (x - (t + 1)) + π (t + 1) ≤ (j : ℝ) * π x := by
      exact_mod_cast hb
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (weight_nonneg t)
  have hp : 0 < Real.log (Real.log (x + 1 : ℝ)) := by
    apply Real.log_pos
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : (3 : ℝ) ≤ x := by exact_mod_cast h3
    linarith [Real.exp_one_lt_d9]
  simp only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, abs_of_pos hp] at hf
  have hu := (le_abs_self _).trans hf
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hu
  linarith

end OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R1
