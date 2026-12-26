import OMAStatements.S_mo_394197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394197.main := by
  intro k _
  have hX : Prime (PowerSeries.X : PowerSeries k) := PowerSeries.X_prime
  refine ⟨?_, ?_⟩
  · intro n x y h
    obtain ⟨i, hi, u, hu⟩ := (dvd_prime_pow hX n).1 (Dvd.intro y h)
    have hx : x = ((u⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) * PowerSeries.X ^ i := by
      rw [← hu, mul_comm x, Units.inv_mul_cancel_left]
    refine ⟨i, hi, u⁻¹, hx, ?_⟩
    rw [inv_inv]
    apply mul_left_cancel₀ (pow_ne_zero i hX.ne_zero)
    calc PowerSeries.X ^ i * y = (u : PowerSeries k) * (x * y) := by rw [← hu]; ring
      _ = (u : PowerSeries k) * (PowerSeries.X ^ i * PowerSeries.X ^ (n - i)) := by
          rw [h, ← pow_add, Nat.add_sub_cancel' hi]
      _ = _ := by ring
  · rintro i j ⟨w, hw⟩
    apply le_antisymm
    · apply (pow_dvd_pow_iff hX.ne_zero hX.not_unit).1
      exact ⟨((w⁻¹ : (PowerSeries k)ˣ) : PowerSeries k), by
        rw [hw, mul_comm, Units.inv_mul_cancel_left]⟩
    · apply (pow_dvd_pow_iff hX.ne_zero hX.not_unit).1
      exact ⟨(w : PowerSeries k), by rw [hw, mul_comm]⟩
