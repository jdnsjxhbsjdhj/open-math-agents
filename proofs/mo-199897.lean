import OMAStatements.S_mo_199897
import Mathlib

open OMA.S_mo_199897

theorem OMA.solution : type_of% @OMA.S_mo_199897.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Frobenius condition alpha * dalpha = 0 implies phi(phi(beta)) = 0
    intro R _ d α dα _ hd2 hdl hFrob β
    rw [hdl (d β), hd2 β, mul_zero, sub_zero, ← mul_assoc, hFrob, zero_mul]
  · -- (2) H^0(alpha) = ker(phi) is a subalgebra
    intro R _ d α hd1 hadd hleib
    dsimp only
    refine ⟨by rw [hd1, mul_zero], fun f g hf hg => ⟨?_, ?_⟩⟩
    · rw [hadd, mul_add, hf, hg, add_zero]
    · rw [hleib, mul_add,
        show α * (d f * g) = (α * d f) * g by ring,
        show α * (f * d g) = f * (α * d g) by ring, hf, hg]
      ring
  · -- (3) Concrete radial foliation on R^2: x d_y - y d_x kills x^2 + y^2
    intro x y
    dsimp only
    have hfx : deriv (fun u : ℝ => u * y) x = y := by
      simp [((hasDerivAt_id' x).mul_const y).deriv]
    have hfy : deriv (fun v : ℝ => x * v) y = x := by
      simp [((hasDerivAt_id' y).const_mul x).deriv]
    have hgx : deriv (fun u : ℝ => u ^ 2 + y ^ 2) x = 2 * x := by
      simp [((hasDerivAt_pow 2 x).add_const (y ^ 2)).deriv]
    have hgy : deriv (fun v : ℝ => x ^ 2 + v ^ 2) y = 2 * y := by
      simp [((hasDerivAt_pow 2 y).const_add (x ^ 2)).deriv]
    rw [hfx, hfy, hgx, hgy]
    exact ⟨by ring, by ring⟩
  · -- (4) H^*(alpha) is an H^0(alpha)-module
    intro R _ α df dβ β hf hβ
    refine ⟨by rw [mul_zero, add_zero, mul_add, ← mul_assoc, hf, zero_mul, hβ, add_zero], fun f => ?_⟩
    rw [mul_add, ← mul_assoc, hf, zero_mul, zero_add,
      show α * (f * dβ) = f * (α * dβ) by ring, hβ, mul_zero]
  · -- (5) Non-integrable contact form Frobenius determinant -1 != 0
    have hd : (Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, -1]]).det = -1 := by
      simp [Matrix.det_fin_three]
    exact ⟨hd, by rw [hd]; norm_num⟩
