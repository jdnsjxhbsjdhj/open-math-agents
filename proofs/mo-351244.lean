import OMAStatements.S_mo_351244
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_351244

theorem coeff_even (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (evenPart f) = 2⁻¹ * (PowerSeries.coeff n f + (-1) ^ n * PowerSeries.coeff n f) := by
  simp [evenPart, PowerSeries.coeff_rescale, mul_add]

theorem coeff_odd (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (oddPart f) = 2⁻¹ * (PowerSeries.coeff n f - (-1) ^ n * PowerSeries.coeff n f) := by
  simp [oddPart, PowerSeries.coeff_rescale]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_351244.main := by
  refine ⟨fun k hk => ?_, fun f => ⟨?_, ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩, ?_⟩
  · exact bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)
  · ext n
    rw [map_add, coeff_even, coeff_odd]
    ring
  · ext n
    rw [coeff_even, coeff_even]
    rcases neg_one_pow_eq_or ℚ n with h | h <;> rw [h] <;> ring
  · rw [coeff_even, pow_succ, pow_mul]; norm_num
  · rw [coeff_even, pow_mul]; norm_num; ring
  · rw [coeff_odd, pow_mul]; norm_num
  · rw [coeff_odd, pow_succ, pow_mul]; norm_num; ring
  · refine ⟨MvPolynomial.aeval (fun o => Option.elim o (MvPolynomial.X none) (fun _ => 0)),
      MvPolynomial.aeval (fun o => Option.elim o 0 (fun k => MvPolynomial.X (some k))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext1 o; cases o <;> simp
    · ext1 o; cases o <;> simp
    · simp
    · simp
    · simp
    · simp
    · intro g
      induction g using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p o hp => cases o <;> simp
    · intro g
      induction g using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p o hp => cases o <;> simp
