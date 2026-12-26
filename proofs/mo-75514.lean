import OMAStatements.S_mo_75514
import Mathlib
-- ID: mo-75514
-- UTC: 2026-12-25T14:10:57Z
-- SHA: 1dbe3f9436330f4d4f116c63dbe09a52384cd792
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_75514.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ d F r hr
    have e := Matrix.det_smul (r • (1 : Matrix (Fin d) (Fin d) K) - F) r⁻¹
    simpa [smul_sub, smul_smul, hr] using e.symm
  · intro q n d hq hn
    have h : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    have a := one_lt_pow₀ h (show n ≠ 0 by omega)
    constructor
    · rw [pow_mul, ← inv_pow, ← mul_pow, mul_sub, inv_mul_cancel₀ (by linarith), mul_one]
    · intro hd
      have b := inv_lt_one_of_one_lt₀ a
      exact ⟨pow_pos (by linarith) _, pow_lt_one₀ (by linarith)
        (sub_lt_self _ (by positivity)) (by omega)⟩
  · intro q n d hq hn hd
    have h : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    have a := one_lt_pow₀ h (show n ≠ 0 by omega)
    constructor
    · intro e
      have f := (pow_right_strictMono₀ h).injective
        (inv_injective (mul_right_cancel₀ (pow_ne_zero d (sub_pos.mpr a).ne') e))
      have hn2 : 2 ≤ n := by
        by_contra! h'
        rw [show n = 1 by omega, one_mul] at f
        omega
      have hd2 : 2 ≤ d := by
        by_contra! h'
        rw [show d = 1 by omega, mul_one] at f
        omega
      constructor <;> nlinarith
    · rintro ⟨rfl, rfl⟩
      rfl
