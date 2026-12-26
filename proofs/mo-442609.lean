import OMAStatements.S_mo_442609
import Mathlib

open OMA.S_mo_442609

theorem OMA.solution : type_of% @OMA.S_mo_442609.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Cone dilation invariance
    intro p q t x y hcone
    unfold simonsCone at hcone ⊢
    have h1 : (∑ i : Fin (p + 1), (t * x i) ^ 2) = t ^ 2 * ∑ i : Fin (p + 1), (x i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ j : Fin (q + 1), (t * y j) ^ 2) = t ^ 2 * ∑ j : Fin (q + 1), (y j) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]; linear_combination t ^ 2 * hcone
  · -- (2) Link S^p x S^q minimality (H = 0) and |A|^2 = p + q
    intro p q hp hq
    dsimp only
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hsum_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by linarith
    refine ⟨by field_simp [hsum_pos.ne'], ?_, ?_⟩
    · rw [Real.sqrt_div hq_pos.le, Real.sqrt_div hp_pos.le]
      have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
      have hsq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
      field_simp [hsp.ne', hsq.ne']
      nlinarith [Real.sq_sqrt hp_pos.le, Real.sq_sqrt hq_pos.le]
    · rw [Real.sq_sqrt (div_nonneg hq_pos.le hp_pos.le),
        neg_sq, Real.sq_sqrt (div_nonneg hp_pos.le hq_pos.le)]
      field_simp [hp_pos.ne', hq_pos.ne']; ring
  · -- (3) Simons dimension-7 stability threshold discriminant n^2 - 8n + 8
    intro n
    refine ⟨by ring, fun h2 h6 => ?_, fun h7 => ?_⟩
    · have h2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      have h6r : (n : ℝ) ≤ (6 : ℝ) := by exact_mod_cast h6
      nlinarith
    · have h7r : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h7
      nlinarith
  · -- (4) Radial Jacobi operator on power modes r^α
    intro n α r hr
    have hd1_all : ∀ s : ℝ, 0 < s → deriv (fun t : ℝ => t ^ α) s = α * s ^ (α - 1) := fun s hs =>
      (Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')).deriv
    have hfd1 : deriv (fun t : ℝ => t ^ α) =ᶠ[nhds r] fun s : ℝ => α * s ^ (α - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      exact hd1_all s hs
    have hd2 : deriv (deriv (fun t : ℝ => t ^ α)) r = α * (α - 1) * r ^ (α - 2) := by
      rw [hfd1.deriv_eq]
      have h := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hr.ne')).const_mul α
      rw [h.deriv, show α - 1 - 1 = α - 2 by ring]; ring
    rw [hd2, hd1_all r hr]
    have hp1 : r * r ^ (α - 1) = r ^ α := by
      conv_lhs => arg 1; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr]; congr 1; ring
    have hp2 : r ^ 2 * r ^ (α - 2) = r ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1; push_cast; ring
    calc r ^ 2 * (α * (α - 1) * r ^ (α - 2)) + ((n : ℝ) - 1) * r * (α * r ^ (α - 1)) +
          ((n : ℝ) - 1) * r ^ α
        = α * (α - 1) * (r ^ 2 * r ^ (α - 2)) + ((n : ℝ) - 1) * α * (r * r ^ (α - 1)) +
          ((n : ℝ) - 1) * r ^ α := by ring
      _ = (α * (α + (n : ℝ) - 2) + ((n : ℝ) - 1)) * r ^ α := by rw [hp1, hp2]; ring
  · -- (5) Exact Simons cone roots α = -2, -3 at n = 7
    norm_num
