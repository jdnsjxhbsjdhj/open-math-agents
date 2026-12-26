import OMAReductions.R_Erdos357_erdos_357_variants_infinite_set_sum_R1

namespace OMA.R_Erdos357_erdos_357_variants_infinite_set_sum_R1_H2_R1

/- Summing the recurrence and dropping the last nonnegative term gives
a bound of 2 * (x 0 + C) for every partial sum. -/
def H1 : Prop := ∀ x y : ℕ → ℝ, (∀ k, 0 ≤ x k) →
  (∀ k, x (k+1) ≤ x k / 2 + y k) →
  (∃ C : ℝ, ∀ N : ℕ, ∑ k ∈ Finset.range N, y k ≤ C) → Summable x

/- Only charge dyadic blocks whose endpoint values are comparable.
The bound must hold uniformly over finite selections of such blocks. -/
def H2 : Prop := ∀ B : ℕ → ℕ, StrictMono B → Erdos357.HasDistinctSums B →
  (∀ d : ℕ, ∃ n : ℕ, ∀ j ≥ n, d ≤ B (j+1) - B j) →
  ∃ C : ℝ, ∀ S : Finset ℕ,
    (∀ k ∈ S, B (2^(k+1)) < 4 * B (2^k)) →
    ∑ k ∈ S, (2 : ℝ)^(k+1) / B (2^(k+1)) ≤ C

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_variants_infinite_set_sum_R1.H2 := by
  intro h1 h2 B hm hd hg
  have hp (k : ℕ) : 0 < (B (2^k) : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le (B 0)) (hm (by positivity : 0 < (2 : ℕ)^k))
  refine (summable_condensed_iff_of_nonneg (f := fun n => (1 : ℝ) / B n)
    (fun n => by positivity) ?_).mp ?_
  · intro m n hm0 hmn
    exact one_div_le_one_div_of_le (by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (hm hm0))
      (by exact_mod_cast hm.monotone hmn)
  simp only [← mul_div_assoc, mul_one]
  let y := fun k : ℕ => if B (2^(k+1)) < 4 * B (2^k) then
    (2 : ℝ)^(k+1) / B (2^(k+1)) else 0
  apply h1 _ y (fun k => by positivity)
  · intro k
    dsimp only [y]
    split
    · exact le_add_of_nonneg_left (by positivity)
    · rename_i h
      have hb : 4 * (B (2^k) : ℝ) ≤ B (2^(k+1)) := by exact_mod_cast le_of_not_gt h
      rw [add_zero, div_div, pow_succ (2 : ℝ) k]
      apply (div_le_div_iff₀ (hp _) (mul_pos (hp _) (by norm_num))).mpr
      nlinarith [mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2^k by positivity)]
  · obtain ⟨C, hc⟩ := h2 B hm hd hg
    refine ⟨C, fun N => ?_⟩
    have hs := hc ((Finset.range N).filter (fun k => B (2^(k+1)) < 4 * B (2^k))) (fun k hk => (Finset.mem_filter.mp hk).2)
    rw [Finset.sum_filter] at hs
    exact hs

end OMA.R_Erdos357_erdos_357_variants_infinite_set_sum_R1_H2_R1
