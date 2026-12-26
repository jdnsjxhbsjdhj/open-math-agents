import OMAStatements.S_mo_402533

open OMA.S_mo_402533

theorem OMA.solution : type_of% @OMA.S_mo_402533.main := by
  intro E _ _ u x₀ r α C hr
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have key : ∀ x y : E, |blowup E u x₀ r α x - blowup E u x₀ r α y| =
      |u (x₀ + r • x) - u (x₀ + r • y)| / r ^ α := by
    intro x y
    have e : blowup E u x₀ r α x - blowup E u x₀ r α y =
        (u (x₀ + r • x) - u (x₀ + r • y)) / r ^ α := by
      unfold blowup
      ring
    rw [e, abs_div, abs_of_pos hrα]
  have hn : ∀ x y : E, ‖(x₀ + r • x) - (x₀ + r • y)‖ ^ α = r ^ α * ‖x - y‖ ^ α := by
    intro x y
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg _)]
  constructor
  · intro h x y
    rw [key, div_le_iff₀ hrα]
    have h1 := h (x₀ + r • x) (x₀ + r • y)
    rw [hn] at h1
    linarith
  · intro h x y
    have h1 := h (r⁻¹ • (x - x₀)) (r⁻¹ • (y - x₀))
    rw [key, div_le_iff₀ hrα] at h1
    have ex : ∀ z : E, x₀ + r • r⁻¹ • (z - x₀) = z := by
      intro z
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    have h2 := hn (r⁻¹ • (x - x₀)) (r⁻¹ • (y - x₀))
    rw [ex, ex] at h1 h2
    rw [h2]
    linarith
