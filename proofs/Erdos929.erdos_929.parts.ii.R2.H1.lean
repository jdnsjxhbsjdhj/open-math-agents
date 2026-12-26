import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R2.H1 := by
  intro h ε hε
  let m : ℕ := ⌈1 / ε⌉₊ + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hlt : 1 / (m : ℝ) < ε := by
    rw [one_div_lt (by exact_mod_cast hm) hε]
    have := Nat.le_ceil (1 / ε)
    dsimp [m]
    push_cast
    linarith
  filter_upwards [h m hm, eventually_ge_atTop 1] with k hkS hk1
  calc (k : ℝ) ^ (1 - ε) ≤ (k : ℝ) ^ (1 - 1 / (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by linarith)
    _ = ((k : ℝ) ^ (m - 1 : ℕ)) ^ ((m : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ m)]
        field_simp
        push_cast
        ring
    _ ≤ ((Erdos929.S k : ℝ) ^ m) ^ ((m : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkS) (by positivity)
    _ = Erdos929.S k := Real.pow_rpow_inv_natCast (by positivity) (by omega)
