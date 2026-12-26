import OMAStatements.S_mo_390126
import Mathlib

open OMA.S_mo_390126

theorem OMA.solution : type_of% @OMA.S_mo_390126.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Closed-loop FTC vanishing
    intro F hF01 hdiff hcont
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (hdiff t (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht)).hasDerivAt)
      (hcont.intervalIntegrable_of_Icc zero_le_one)
    rw [h, hF01, sub_self]
  · -- (2) Properties of canonical symplectic form on T*R^n
    intro n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v; unfold canonOmega; rw [dotProduct_comm v.1 v.2]; ring
    · intro v w; unfold canonOmega; rw [dotProduct_comm w.2 v.1, dotProduct_comm w.1 v.2]; ring
    · intro v hv
      apply Prod.ext
      · ext i
        have h := hv (0, Pi.single i 1)
        unfold canonOmega at h
        simp [dotProduct, Pi.single_apply] at h
        exact h
      · ext i
        have h := hv (Pi.single i 1, 0)
        unfold canonOmega at h
        simp [dotProduct, Pi.single_apply] at h
        exact h
    · intro p1 p2; unfold canonOmega; simp
    · intro w hw
      ext i
      have h := hw (Pi.single i 1)
      unfold canonOmega at h
      simp [dotProduct, Pi.single_apply] at h
      exact h
  · -- (3) Liouville 1-form vanishes along cotangent fibers
    intro n q p hq t
    have hconst : q = fun _ => q 0 := funext hq
    rw [hconst, deriv_const]
    simp
  · -- (4) Monotonicity equivalence when I_omega = 0
    intro G _ Iω Iμ hzero
    constructor
    · constructor
      · rintro ⟨lam, hlam, hEq⟩ C
        have := hEq C
        rw [hzero C] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hlam.ne'
      · intro hμ
        exact ⟨1, one_pos, fun C => by rw [hzero C, hμ C, mul_zero]⟩
    · constructor
      · intro h C
        have := h 1 one_pos C
        rw [hzero C, one_mul] at this
        exact this.symm
      · intro hμ lam _ C
        rw [hzero C, hμ C, mul_zero]
