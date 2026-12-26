import OMAReductions.R_arxiv_2402_02660_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# Exact rational separation tests

Bound each monomial using the endpoints of the absolute-value interval.
As the radius decreases to zero the finite sum of error bounds vanishes.
-/

open Polynomial Filter
open scoped Topology

private theorem power_error {x a e : ℝ} (h : |x - a| ≤ e) (i : ℕ) :
    |x ^ i - a ^ i| ≤ (|a| + e) ^ i - |a| ^ i := by
  have he := (abs_nonneg _).trans h
  have hx : |x| ≤ |a| + e := by
    have ht := abs_add_le a (x - a)
    rw [add_sub_cancel] at ht
    exact ht.trans (by linarith)
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      _ = |(x ^ i - a ^ i) * a + x ^ i * (x - a)| := by
        congr 1
        ring
      _ ≤ |(x ^ i - a ^ i) * a| + |x ^ i * (x - a)| := abs_add_le _ _
      _ ≤ ((|a| + e) ^ i - |a| ^ i) * |a| + (|a| + e) ^ i * e := by
        rw [abs_mul, abs_mul, abs_pow]
        exact add_le_add (mul_le_mul_of_nonneg_right ih (abs_nonneg _))
          (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _) h (abs_nonneg _) (by positivity))
      _ = _ := by ring

private theorem eval_error (p : ℤ[X]) (x : ℝ) (a : ℚ) (e : ℝ)
    (h : |x - a| ≤ e) :
    |aeval x p - (aeval a p : ℝ)| ≤
      ∑ i ∈ p.support, |(p.coeff i : ℝ)| * ((|(a : ℝ)| + e) ^ i - |(a : ℝ)| ^ i) := by
  simp only [aeval_def, eval₂_eq_sum, sum_def]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simp only [algebraMap_int_eq, Int.coe_castRingHom, Rat.cast_intCast, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (power_error h i) (abs_nonneg _)

theorem OMA.solution : OMA.R_arxiv_2402_02660_R1_H2_R1.H1 := by
  intro x q h
  let E := fun (p : ℤ[X]) (N : ℕ) =>
    ∑ i ∈ p.support, |(p.coeff i : ℝ)| *
      ((|(q N : ℝ)| + 1 / (N : ℝ)) ^ i - |(q N : ℝ)| ^ i)
  have he (p : ℤ[X]) (N : ℕ) (hN : 0 < N) :
      |aeval x p - (aeval (q N) p : ℝ)| ≤ E p N := eval_error p x (q N) _ (h N hN)
  have test (p : ℤ[X]) (N : ℕ) :
      ((∑ i ∈ p.support, |(p.coeff i : ℚ)| * ((|q N| + 1 / N) ^ i - |q N| ^ i)) <
        |aeval (q N) p|) ↔ E p N < |(aeval (q N) p : ℝ)| := by
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    rfl
  unfold Transcendental
  rw [← IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ]
  constructor
  · intro hx p hp
    have ha : 0 < |aeval x p| := abs_pos.mpr fun hz => hx ⟨p, hp, hz⟩
    have ht : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hq : Tendsto (fun N => (q N : ℝ)) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [Real.dist_eq, abs_sub_comm]
      exact h N hN
    have hE : Tendsto (E p) atTop (𝓝 0) := by
      have term (i : ℕ) (_ : i ∈ p.support) :=
        ((hq.abs.add ht).pow i |>.sub (hq.abs.pow i)).const_mul |(p.coeff i : ℝ)|
      simpa [E] using tendsto_finsetSum p.support term
    obtain ⟨N, hN, hlt⟩ := ((eventually_gt_atTop 0).and
      (hE.eventually (gt_mem_nhds (half_pos ha)))).exists
    refine ⟨N, hN, (test p N).mpr ?_⟩
    have hb := abs_add_le (aeval x p - (aeval (q N) p : ℝ)) (aeval (q N) p : ℝ)
    rw [sub_add_cancel] at hb
    linarith [he p N hN]
  · intro htest hx
    obtain ⟨p, hp, hz⟩ := hx
    obtain ⟨N, hN, hlt⟩ := htest p hp
    have hbound := he p N hN
    rw [hz, zero_sub, abs_neg] at hbound
    exact (not_lt_of_ge hbound) ((test p N).mp hlt)
