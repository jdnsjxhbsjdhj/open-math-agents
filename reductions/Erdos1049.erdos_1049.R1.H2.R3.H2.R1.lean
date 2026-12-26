import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R3

/-! Split the lattice sum over positive i,j with weight r^(ij) into the two
arms of the region min(i,j) ≤ n. Summing each row or column geometrically
gives A below. The omitted quadrant starts at (n+1,n+1).

The arithmetic test probes just one bit at a time. If D clears the denominator
of the limit, the scaled approximants approach integers strictly from below,
so their fractional parts must eventually lie in the upper half. -/

namespace OMA.R_Erdos1049_erdos_1049_R1_H2_R3_H2_R1

open Filter
open OMA.R_Erdos1049_erdos_1049_R1_H2_R3

/-- Geometric quadrant estimate, using ij ≥ (n+1)^2 + (i-n-1) + (j-n-1)
on the omitted quadrant. -/
def H1 : Prop :=
  let A (r : ℚ) (n : ℕ) : ℚ :=
    ∑ j ∈ Finset.range n, (r^(j+1) + (r^(j+1))^(n+1)) / (1-r^(j+1))
  ∀ r : ℚ, 0 < r → r < 1 → ∀ n : ℕ,
    let E := (∑' j : ℕ, (r : ℝ)^(j+1)/(1-(r : ℝ)^(j+1))) - (A r n : ℝ)
    0 < E ∧ E ≤ (r : ℝ)^((n+1)^2)/(1-(r : ℝ))^2

/-- For every fixed multiplier, infinitely many finite rational sums have
a zero in the first fractional binary place after shifting by n bits. -/
def H2 : Prop :=
  let A (r : ℚ) (n : ℕ) : ℚ :=
    ∑ j ∈ Finset.range n, (r^(j+1) + (r^(j+1))^(n+1)) / (1-r^(j+1))
  ∀ t : ℚ, 1 < t → (∀ z : ℤ, t ≠ (z : ℚ)) → ∀ D : ℕ, 0 < D →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Int.fract ((D : ℚ) * 2^n * A t⁻¹ n) < 1/2

lemma small (r : ℝ) (hr : 0 < r) (hl : r < 1) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, (D : ℝ) * 2^n * (r^((n+1)^2)/(1-r)^2) < 1/2 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hl
  have h' := (h.const_mul (D : ℝ)).div_const ((1-r)^2)
  rw [mul_zero, zero_div] at h'
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    h'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn hd
  change r^n < 1/2 at hn
  change (D : ℝ) * r^n / (1-r)^2 < 1/2 at hd
  have hp : (2 * r^n)^n ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have he : 2^n * r^((n+1)^2) ≤ r^n := by
    calc
      _ ≤ (2 : ℝ)^n * r^(n*n+n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_of_le_one hr.le hl.le (by nlinarith)
      _ = (2 * r^n)^n * r^n := by rw [pow_add, pow_mul, mul_pow, mul_assoc]
      _ ≤ r^n := mul_le_of_le_one_left (by positivity) hp
  rw [← mul_div_assoc, mul_assoc]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) (sq_nonneg _)) hd

theorem main : H1 → H2 → OMA.R_Erdos1049_erdos_1049_R1_H2_R3.H2 := by
  intro bound bits
  apply certificates_of_irrationality
  intro t ht hn
  rw [reciprocal_series t ht]
  rintro ⟨q, hq⟩
  let A (r : ℚ) (n : ℕ) : ℚ :=
    ∑ j ∈ Finset.range n, (r^(j+1) + (r^(j+1))^(n+1)) / (1-r^(j+1))
  let r := t⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hl : r < 1 := (inv_lt_one₀ (by linarith : 0 < t)).mpr ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small (r : ℝ)
    (by exact_mod_cast hr) (by exact_mod_cast hl) q.den)
  obtain ⟨n,hnN,hbit⟩ := bits t ht hn q.den q.den_pos N
  have hb := bound r hr hl n
  dsimp only at hb
  unfold r at hb
  rw [← hq] at hb
  have hs := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb.2
    (show 0 ≤ (q.den : ℝ) * 2^n by positivity)) (hN n hnN)
  have he : (q.den : ℚ) * 2^n * (q - A r n) < 1/2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hs
  have hp : 0 < q - A r n := by exact_mod_cast hb.1
  have hp' : 0 < (q.den : ℚ) * 2^n * (q - A r n) := by positivity
  let x := (q.den : ℚ) * 2^n * A r n
  let z := q.num * 2^n
  have hid : (q.den : ℚ) * 2^n * (q - A r n) = (z : ℚ) - x := by
    dsimp [z,x]
    push_cast
    rw [mul_sub, mul_right_comm, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
  rw [hid] at he hp'
  have hf : (⌊x⌋ : ℚ) ≤ x := Int.floor_le x
  have hz : ⌊x⌋ < z := by exact_mod_cast (show (⌊x⌋ : ℚ) < z by linarith)
  have hg : (⌊x⌋ : ℚ) + 1 ≤ z := by exact_mod_cast (show ⌊x⌋ + 1 ≤ z by omega)
  change x - (⌊x⌋ : ℚ) < 1/2 at hbit
  linarith

end OMA.R_Erdos1049_erdos_1049_R1_H2_R3_H2_R1
