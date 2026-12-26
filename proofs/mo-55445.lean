import OMAStatements.S_mo_55445
import Mathlib

open Polynomial

namespace OMA_Helpers

lemma norm_add_small {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [PadicInt.norm_add_eq_max_of_ne h.ne', max_eq_left h.le]

lemma norm_mul_small {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} {r : ℝ} (h : ‖y‖ < r) : ‖x * y‖ < r := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one x)) h

lemma deriv_norm {p : ℕ} [Fact p.Prime] (P : Polynomial ℤ_[p]) (z : ℤ_[p])
    (hz : ‖z‖ < ‖eval 0 (derivative P)‖) :
    ‖eval z (derivative P)‖ = ‖eval 0 (derivative P)‖ := by
  obtain ⟨k, hk⟩ := (derivative P).evalSubFactor z 0
  have h : eval z (derivative P) = eval 0 (derivative P) + k * z := by
    linear_combination hk
  rw [h]
  exact norm_add_small (norm_mul_small hz)

lemma dist_eq {p : ℕ} [Fact p.Prime] (P : Polynomial ℤ_[p]) (z z' : ℤ_[p])
    (hz : ‖z‖ < ‖eval 0 (derivative P)‖) (hz' : ‖z'‖ < ‖eval 0 (derivative P)‖) :
    ‖eval z P - eval z' P‖ = ‖eval 0 (derivative P)‖ * ‖z - z'‖ := by
  obtain ⟨k, hk⟩ := P.binomExpansion z' (z - z')
  have h : eval z P - eval z' P = (eval z' (derivative P) + k * (z - z')) * (z - z') := by
    rw [add_sub_cancel] at hk
    linear_combination hk
  have hd := deriv_norm P z' hz'
  have hs : ‖z - z'‖ < ‖eval z' (derivative P)‖ := by
    rw [hd, sub_eq_add_neg]
    refine lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt hz ?_)
    rwa [norm_neg]
  rw [h, norm_mul, norm_add_small (norm_mul_small hs), hd]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_55445.main := by
  refine ⟨fun p _ P h0 => ⟨fun w hw => ?_, fun z z' => dist_eq P z z', fun z => deriv_norm P z⟩,
    fun p _ hp a => ⟨by simp [OMA.S_mo_55445.slopeAt], ?_⟩⟩
  · unfold OMA.S_mo_55445.slopeAt at *
    have hs : 0 < ‖eval 0 (derivative P)‖ := by
      by_contra hc
      have : ‖eval 0 (derivative P)‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
      rw [this] at hw
      have := norm_nonneg w
      norm_num at hw
      linarith
    obtain ⟨z, hz, hz1, -⟩ := hensels_lemma (F := P - C w) (a := (0 : ℤ_[p])) (by
      simpa [coe_aeval_eq_eval, h0] using hw)
    have hz' : eval z P = w := by
      simpa [coe_aeval_eq_eval, sub_eq_zero] using hz
    have hz1' : ‖z‖ < ‖eval 0 (derivative P)‖ := by
      simpa [coe_aeval_eq_eval] using hz1
    refine ⟨z, ⟨hz1', hz'⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    have h := dist_eq P y z hy hz1'
    rw [hy', hz', sub_self, norm_zero] at h
    rcases mul_eq_zero.mp h.symm with h | h
    · exact absurd h hs.ne'
    · exact sub_eq_zero.mp (norm_eq_zero.mp h)
  · have h2 : ‖(2 : ℤ_[p])‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => hp ?_)
      have h' : ‖((2 : ℤ) : ℤ_[p])‖ < 1 := by exact_mod_cast h
      rw [PadicInt.norm_int_lt_one_iff_dvd] at h'
      exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp (by exact_mod_cast h')
    have hu := PadicInt.mul_inv h2
    set u := (2 : ℤ_[p]).inv
    have hun : ‖u‖ = 1 := by
      have := congrArg norm hu
      rwa [norm_mul, h2, one_mul, norm_one] at this
    refine ⟨-(a * u), by rw [norm_neg, norm_mul, hun, mul_one], ?_, ?_⟩
    · simp
      linear_combination (-a) * hu
    · have : eval (-(a * u)) (C a * X + X ^ 2) = -((a * u) ^ 2) := by
        simp
        linear_combination (a ^ 2 * u) * hu
      rw [this, norm_neg, norm_pow, norm_mul, hun, mul_one]
