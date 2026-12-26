import OMAStatements.S_mo_496148
import Mathlib

open OMA.S_mo_496148

theorem OMA.solution : type_of% @OMA.S_mo_496148.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Rescaling invariance of strict 1/4-pinching
    intro Kmin Kmax c ⟨hpos, hle, hlt⟩ hc
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    refine ⟨div_pos hpos hc2, div_le_div_of_nonneg_right hle hc2.le, ?_⟩
    calc Kmax / c ^ 2 < (4 * Kmin) / c ^ 2 := div_lt_div_of_pos_right hlt hc2
      _ = 4 * (Kmin / c ^ 2) := by ring
  · -- (2) Strict curvature comparison K3 / 2 < K1 + K2
    intro Kmin Kmax K1 K2 K3 ⟨_, _, hlt⟩ h1l _ h2l _ _ h3u
    linarith
  · -- (3) Round sphere S^n(R) is strictly 1/4-pinched
    intro R hR
    have hpos : 0 < 1 / R ^ 2 := by positivity
    exact ⟨hpos, le_rfl, by linarith⟩
  · -- (4) Umbilic round-sphere Gauss equation
    intro E _ _ ν R a11 a22 a12 hν hR ha11 ha22 ha12
    rw [ha11, ha22, ha12, mul_one, mul_zero, zero_smul, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        sub_zero, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
    ring
  · -- (5) Skew-symmetry of normal-bundle curvature [A, B]
    intro n A B hA hB
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA, hB]
    ext i j; simp
  · -- (6) Codimension-1 vanishing of normal-bundle curvature R^perp = 0
    intro n S a b
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul, mul_comm a b, sub_self]
