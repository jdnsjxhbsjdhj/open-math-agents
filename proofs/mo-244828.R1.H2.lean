import OMAReductions.R_mo_244828_R1

open OMA.S_mo_244828 Filter
open scoped Topology

private theorem mass_sum (n : ℕ) : ∑ x : Box n, endpointMass x = 1 := by
  classical
  have count := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Walk n)) (Finset.univ : Finset (Box n)) (@endpoint n)
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at count
  have hpos : (0 : ℝ) < Fintype.card (Walk n) := by exact_mod_cast Fintype.card_pos
  simp only [endpointMass, ← Finset.sum_div, ← Nat.cast_sum]
  rw [count, div_self hpos.ne']

private theorem square_bound (n : ℕ) :
    1 ≤ ((2*(n : ℝ)+1)^3) * ∑ x : Box n, (endpointMass x)^2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := @endpointMass n)
  rw [mass_sum, one_pow, Finset.card_univ] at h
  have card : Fintype.card (Box n) = (2*n+1)^3 := by simp [Box, Fintype.card_pi]
  rw [card] at h
  push_cast at h
  exact h

theorem OMA.solution : OMA.R_mo_244828_R1.H2 := by
  intro p hp
  have hr : 1 < (1+p)^2 := by nlinarith
  have d := tendsto_pow_const_div_const_pow_of_one_lt 3 hr
  obtain ⟨n, hn, hn'⟩ :=
    (((tendsto_order.mp d).2 (1/27 : ℝ) (by norm_num)).and
      (eventually_ge_atTop (1:ℕ))).exists
  have decay := (div_lt_iff₀ (by positivity : 0 < ((1+p)^2)^n)).1 hn
  have larger : (2*(n:ℝ)+1)^3 < (1+p)^(2*n) := by
    rw [pow_mul]
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*(n:ℝ)+1)
      (show 2*(n:ℝ)+1 ≤ 3*n by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn']) 3]
  have spos : 0 < ∑ x : Box n, (endpointMass x)^2 := by
    by_contra! h
    have := square_bound n
    nlinarith [mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ (2*(n:ℝ)+1)^3) h]
  exact ⟨n, lt_of_le_of_lt (square_bound n)
    (mul_lt_mul_of_pos_right larger spos)⟩
