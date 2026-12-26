import OMAReductions.R_arxiv_2210_00027_R1_H2_R1
import Mathlib

section
open Finset Filter Complex
open scoped ComplexConjugate Topology Real

private theorem signed_sum {N : ℕ} {z : ℂ} (hn : (N:ℂ) ≠ 0)
    (hu : z * conj z = 1) (hp : z^N = -1) :
    (∑ r ∈ range N, ∑ s ∈ range N,
      (if s ≤ r then 1 else -1) * z^r * conj z^s) / N^2 = -2 / (N * (z - 1)) := by
  have hz : z - 1 ≠ 0 := sub_ne_zero.2 fun h => by norm_num [h] at hp
  have row (r) (hr : r ∈ range N) :
      ∑ s ∈ range N, (if s ≤ r then 1 else -1) * z^r * conj z^s = -2 / (z - 1) := by
    have e : ∑ s ∈ range N, (if s ≤ r then 1 else -1) * z^r * conj z^s =
        z^r * (2 * ∑ s ∈ range (r+1), conj z^s - ∑ s ∈ range N, conj z^s) := by
      rw [← show (range N).filter (· ≤ r) = range (r+1) by ext; simp at hr ⊢; omega,
        sum_filter, mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [e, eq_div_iff hz, ← hu]
    linear_combination z^(r+1) * (2 * geom_sum_mul_neg (conj z) (r+1) - geom_sum_mul_neg (conj z) N
      + (by simp [← map_pow, hp] : conj z^N = -1)) - 2 * pow_mul_pow_eq_one (r+1) hu
  rw [sum_congr rfl row]
  simp
  field_simp

private theorem lim_exp (c : ℂ) : Tendsto (fun N : ℕ => N * (exp (c / N) - 1)) atTop (𝓝 c) := by
  simpa [div_eq_inv_mul] using (Complex.hasDerivAt_exp 0).hasFDerivAt.lim c (c := Nat.cast)
    (l := atTop) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1_H2_R1.H2 := by
  intro n j
  let d : ℝ := n - j + 1/2
  have hd : d ≠ 0 := fun h => by
    have : (2 * (n - j) + 1 : ℝ) = 0 := by simp only [d] at h; linarith
    norm_cast at this
    omega
  let c : ℂ := 2 * π * d * I
  have hc : c ≠ 0 := by simp [c, hd, Real.pi_ne_zero]
  have e : (-2 / c).im = 1 / π * (1 / d) := by
    simp [c, div_im]
    field_simp
  have h := (continuous_im.tendsto _).comp (tendsto_const_nhds.div (lim_exp c) hc (a := -2))
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hn : (N:ℂ) ≠ 0 := by simpa
  dsimp only
  rw [← exp_conj, ← exp_add, map_div₀, map_natCast, ← add_div,
    show 2 * π * I * (n + ((1/2:ℝ):ℂ)) + conj (2 * π * I * (j + ((0:ℝ):ℂ))) = c by
      simp [c, d, map_ofNat]; ring,
    signed_sum hn]
  · rfl
  · simp [c, ← exp_conj, ← exp_add, map_ofNat, neg_div]
  · rw [← exp_nat_mul, mul_div_cancel₀ _ hn, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
    exact ⟨n - j, by simp [c, d]; ring⟩

end
