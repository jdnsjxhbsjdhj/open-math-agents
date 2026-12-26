import OMAReductions.R_Erdos145_erdos_145_R2

namespace OMA.R_Erdos145_erdos_145_R2_H2_R1

open Filter Finset Erdos145
open scoped Classical

/-- Elementary sieve step. Small squares cover at most
k * (1/4 + ∑_{d≥3} 1/(d*(d-1))) + √k ≤ 3k/4 + √k positions.
The additive slack absorbs the boundary and rounding errors. -/
def H1 : Prop := ∀ a k : ℕ,
  (∀ i : ℕ, 0 < i → i < k → ¬ Squarefree (a+i)) →
  k ≤ 8 * ((Ioo 0 k).filter fun i => ∃ d : ℕ, k < d^2 ∧ d^2 ∣ a+i).card + 32

/-- Uniform large deviation estimate for square divisibility alone.
Neither endpoint is required to be squarefree. -/
def H2 : Prop := ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
  ∀ k : ℕ, 0 < k →
    (((Icc 0 ⌊x⌋₊).filter fun a => k ≤ 8 * ((Ioo 0 k).filter fun i => ∃ d : ℕ, k < d^2 ∧ d^2 ∣ a+i).card + 32).card : ℝ)
      * (k : ℝ)^m ≤ C*x

lemma monoS : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite

lemma compareCounts (h : H1) (x : ℝ) (k : ℕ) :
    ((A x).filter fun n => s (n+1) - s n = k).card ≤
      ((Icc 0 ⌊x⌋₊).filter fun a => k ≤ 8 * ((Ioo 0 k).filter fun i => ∃ d : ℕ, k < d^2 ∧ d^2 ∣ a+i).card + 32).card := by
  apply card_le_card_of_injOn s _ monoS.injective.injOn
  intro n hn
  obtain ⟨hn, he⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨mem_preimage.mp hn, h _ _ ?_⟩
  intro i hi hik hs
  obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := Squarefree) hs
  change s j = s n + i at hj

  have hl := monoS.lt_iff_lt.mp (show s n < s j by omega)
  have hr := monoS.lt_iff_lt.mp (show s j < s (n+1) by omega)
  omega

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R2.H2 := by
  intro sieve tail q hq
  obtain ⟨m, hm⟩ := exists_nat_gt q
  obtain ⟨C, hC, bound⟩ := tail (m+2)
  let w (k : ℕ) : ℝ := 1 / (k : ℝ)^2
  have hw : Summable w := Real.summable_one_div_nat_pow.mpr (by decide)
  refine ⟨C * ∑' k, w k, ?_⟩
  filter_upwards [bound, eventually_gt_atTop (0 : ℝ)] with x hx hxp
  let gap (n : ℕ) := s (n+1) - s n
  let D := (A x).image gap
  have hg (n : ℕ) : (gap n : ℝ) = (s (n+1) : ℝ) - s n :=
    Nat.cast_sub (monoS.monotone (Nat.le_succ n))
  simp only [← hg]
  have split : (∑ n ∈ A x, (gap n : ℝ)^q) =
      ∑ k ∈ D, (((A x).filter fun n => gap n = k).card : ℝ) * (k : ℝ)^q := by
    rw [← sum_fiberwise_of_maps_to (s := A x) (t := D) (g := gap) (f := fun n => (gap n : ℝ)^q)
      (fun n hn => mem_image_of_mem gap hn)]
    apply sum_congr rfl
    intro k _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
  rw [split, mul_sum]
  refine le_trans (b := C * ∑ k ∈ D, w k) ?_
    (mul_le_mul_of_nonneg_left (hw.sum_le_tsum D (by intros; unfold w; positivity)) hC)
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hk0 : 0 < k := by
    obtain ⟨n, _, rfl⟩ := mem_image.mp hk
    exact Nat.sub_pos_of_lt (monoS (Nat.lt_succ_self n))
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hp : (0 : ℝ) < k := by positivity
  have hpow : (k : ℝ)^q ≤ (k : ℝ)^m := by
    simpa using Real.rpow_le_rpow_of_exponent_le hk1 hm.le
  have hc := Nat.cast_le (α := ℝ) |>.mpr (compareCounts sieve x k)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hc hpow (by positivity) (by positivity)) (by positivity)) ?_
  unfold w
  rw [one_div, inv_mul_le_iff₀ hxp, ← mul_assoc, ← div_eq_mul_one_div,
    le_div_iff₀ (by positivity : 0 < (k : ℝ)^2), mul_assoc, ← pow_add, mul_comm x]
  exact hx k hk0

end OMA.R_Erdos145_erdos_145_R2_H2_R1
