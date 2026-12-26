import OMAReductions.R_arxiv_2210_00027_R1_H2_R1_H3_R1
import Mathlib

section
open Finset ComplexConjugate

private noncomputable def weight {ι : Type} (I : Finset ι) (D : ℕ) (x y : ι → ℂ) : ℝ :=
  Complex.normSq ((∑ r ∈ I, x r * conj (y r)) / D)

private theorem weight_swap {ι : Type} {I : Finset ι} {D : ℕ} (x y : ι → ℂ) :
    weight I D x y = weight I D y x := by
  unfold weight
  rw [← Complex.normSq_conj]
  simp [map_sum, mul_comm]

private theorem weights_sum {ι κ : Type} [DecidableEq κ] {I : Finset ι} {D : ℕ}
    (hd : 0 < D) {K : Finset κ} {W : κ → ι → ℂ}
    (hw : ∀ j ∈ K, ∀ k ∈ K, ∑ r ∈ I, W j r * conj (W k r) = if j = k then (D:ℂ) else 0)
    {x : ι → ℂ} (hx : ∑ r ∈ I, x r * conj (x r) = D) :
    ∑ j ∈ K, weight I D x (W j) ≤ 1 := by
  have hd' : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let c (j) := (∑ r ∈ I, x r * conj (W j r)) / D
  let y (r) := x r - ∑ j ∈ K, c j * W j r
  have hy (j) (hj : j ∈ K) : ∑ r ∈ I, y r * conj (W j r) = 0 := by
    simp only [y, sub_mul, sum_mul, sum_sub_distrib, mul_assoc]
    rw [sum_comm]
    simp +contextual [← mul_sum, hw, mul_ite, hj, c, div_mul_cancel₀ _ hd']
  have orth : ∑ r ∈ I, y r * conj (y r) = ∑ r ∈ I, y r * conj (x r) := by
    conv_lhs =>
      arg 2
      ext r
      rhs
      unfold y
    simp only [map_sub, map_sum, map_mul, mul_sub, mul_sum, sum_sub_distrib]
    rw [sum_comm]
    simp +contextual [mul_left_comm (y _), ← mul_sum, hy]
  have e : ∑ r ∈ I, y r * conj (x r) = D - (∑ j ∈ K, (weight I D x (W j) : ℂ)) * D := by
    simp only [y, c, sub_mul, sum_mul, sum_sub_distrib, hx, mul_assoc]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, weight, ← Complex.mul_conj, mul_assoc, map_div₀, map_natCast,
      div_mul_cancel₀ _ hd', map_sum]
    congr 1
    simp [mul_comm]
  have pos : 0 ≤ (∑ r ∈ I, y r * conj (y r)).re := by
    simp [Complex.mul_conj, sum_nonneg, Complex.normSq_nonneg]
  rw [orth, e] at pos
  simp at pos
  nlinarith [(by positivity : (0:ℝ) < D)]

private theorem weighted {ι : Type} (S : Finset ι) (w b : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i ≤ 1) (p : ℝ) (hp : 2 < p) :
    |∑ i ∈ S, w i * b i|^p ≤ ∑ i ∈ S, w i * |b i|^p := by
  refine (Real.rpow_le_rpow (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i h => by rw [abs_mul, abs_of_nonneg (hw i h)])) (by linarith)).trans ?_
  simpa only [smul_eq_mul, Real.zero_rpow (show p ≠ 0 by linarith), mul_zero, zero_add] using
    (convexOn_rpow (show 1 ≤ p by linarith)).map_add_sum_le (p := fun i => |b i|) hw
    (sub_add_cancel 1 _) (fun i _ => abs_nonneg (b i)) (sub_nonneg.2 hs) Set.self_mem_Ici

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1_H2_R1_H3_R1.H2 := by
  intro p hp I D hd K E b W V hw hv B
  let w (n j) := weight I D (V n) (W j)
  have e (n) : (∑ r ∈ I, ∑ s ∈ I, B r s * V n r * conj (V n s)) / (D:ℂ)^2 =
      ((∑ j ∈ K, w n j * b j:ℝ):ℂ) := by
    push_cast [w, weight, ← Complex.mul_conj]
    simp only [B, map_div₀, map_sum, map_mul, Complex.conj_conj, map_natCast, div_mul_div_comm,
      sum_mul_sum]
    simp only [sum_mul, sum_div, sum_comm (t := K)]
    ring_nf
    simp only [mul_comm, mul_assoc, mul_left_comm]
  simp_rw [e, Complex.ofReal_re]
  refine (sum_le_sum fun n hn => weighted K (w n) b (fun j _ => Complex.normSq_nonneg _)
    (weights_sum hd hw (by simpa using hv n hn n hn)) p hp).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_mul]
  refine mul_le_of_le_one_left (by positivity) ?_
  simp_rw [w, weight_swap _ (W j)]
  exact weights_sum hd hv (by simpa using hw j hj j hj)

end
