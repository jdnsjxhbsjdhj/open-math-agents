import OMAStatements.S_mo_233090

/-!
Source: https://mathoverflow.net/questions/233090
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the two-point case, geometric core. For distinct unit vectors x, y in a real
inner product space (S^2 is the case of dimension 3) put r(x,y) = (x-y)/|x-y|. The
theorem shows r is a unit vector, r(y,x) = -r(x,y), r(x,-x) = x, and that the
straight-line paths from x to r and from y to -r stay strictly on opposite sides of
the hyperplane orthogonal to r, so they never vanish and never collide after
normalisation. This is the equivariant deformation of ordered pairs onto antipodal
pairs, giving B(S^2,2) homotopy equivalent to RP^2 and hence the ring
F_2[u]/(u^3); the ring itself and the cases n > 2 and RP^2 are not formalised.
-/

open OMA.S_mo_233090
open RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_233090.main := by
  intro E _ _ x y hx hy hxy r
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hn : ‖r x y‖ = 1 := by
    show ‖(‖x - y‖)⁻¹ • (x - y)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne']
  have hsq : ‖x - y‖ ^ 2 = 2 - 2 * ⟪x, y⟫ := by
    rw [norm_sub_sq_real, hx, hy]; ring
  have hs : ⟪x, y⟫ < 1 := by nlinarith [pow_pos hd 2]
  have hrr : ⟪r x y, r x y⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hxr : ⟪x, r x y⟫ = (‖x - y‖)⁻¹ * (1 - ⟪x, y⟫) := by
    show ⟪x, (‖x - y‖)⁻¹ • (x - y)⟫ = _
    rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hx]; norm_num
  have hyr : ⟪y, r x y⟫ = (‖x - y‖)⁻¹ * (⟪x, y⟫ - 1) := by
    show ⟪y, (‖x - y‖)⁻¹ • (x - y)⟫ = _
    rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hy, real_inner_comm x y]; norm_num
  have hp : 0 < (‖x - y‖)⁻¹ * (1 - ⟪x, y⟫) := mul_pos (inv_pos.2 hd) (by linarith)
  refine ⟨hn, ?_, ?_, ?_⟩
  · show (‖y - x‖)⁻¹ • (y - x) = -((‖x - y‖)⁻¹ • (x - y))
    rw [norm_sub_rev y x, ← neg_sub x y, smul_neg]
  · show (‖x - -x‖)⁻¹ • (x - -x) = x
    have h2 : x - -x = (2 : ℝ) • x := by rw [two_smul]; abel
    rw [h2, norm_smul, hx, smul_smul]; norm_num
  · intro t ht0 ht1
    constructor
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hrr, hxr]
      rcases ht0.eq_or_lt with h | h
      · rw [← h]; simpa using hp
      · have : 0 ≤ (1 - t) * ((‖x - y‖)⁻¹ * (1 - ⟪x, y⟫)) := mul_nonneg (by linarith) hp.le
        linarith
    · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hrr, hyr]
      have e : (‖x - y‖)⁻¹ * (⟪x, y⟫ - 1) = -((‖x - y‖)⁻¹ * (1 - ⟪x, y⟫)) := by ring
      rw [e]
      rcases ht0.eq_or_lt with h | h
      · rw [← h]; simpa using hp
      · have : 0 ≤ (1 - t) * ((‖x - y‖)⁻¹ * (1 - ⟪x, y⟫)) := mul_nonneg (by linarith) hp.le
        linarith
