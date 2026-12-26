import OMAStatements.S_mo_96504
import Mathlib

namespace OMA_Helpers
open PowerSeries OMA.S_mo_96504

noncomputable def a (S : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => -(∑ i : Fin (n + 1), a S i.1 * coeff (n - i.1) S) / ((n : ℚ) + 1)
decreasing_by exact i.2

lemma exists_unit (S : PowerSeries ℚ) :
    ∃ e : (PowerSeries ℚ)ˣ, d⁄dX ℚ (e : PowerSeries ℚ) = -(S * (e : PowerSeries ℚ)) := by
  have hu : IsUnit (PowerSeries.mk (a S)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk, a]
    exact isUnit_one
  obtain ⟨e, he⟩ := hu
  refine ⟨e, ?_⟩
  rw [he]
  ext n
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, a, map_neg, mul_comm S,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (PowerSeries.mk (a S)) * coeff j S) n,
    ← Fin.sum_univ_eq_sum_range (fun i => coeff i (PowerSeries.mk (a S)) * coeff (n - i) S)]
  simp only [PowerSeries.coeff_mk]
  field_simp

lemma leib (f g : PowerSeries ℚ) : d⁄dX ℚ (f * g) = f * d⁄dX ℚ g + g * d⁄dX ℚ f := by
  rw [Derivation.leibniz]; rfl

lemma conj (R R' : PowerSeries ℚ) (h : constantCoeff R = constantCoeff R') :
    ∃ e : (PowerSeries ℚ)ˣ, ∀ f : PowerSeries ℚ,
      crit R ((e : PowerSeries ℚ) * f) = (e : PowerSeries ℚ) * crit R' f := by
  have hd : X ∣ R - R' := by
    rw [PowerSeries.X_dvd_iff, map_sub, h, sub_self]
  obtain ⟨S, hS⟩ := hd
  obtain ⟨e, he⟩ := exists_unit S
  refine ⟨e, fun f => ?_⟩
  have hR : R = R' + X * S := by rw [← hS]; ring
  rw [crit, crit, leib, he, hR]
  ring

lemma eig (R f : PowerSeries ℚ) (c : ℚ) (hf : f ≠ 0) (h : crit R f = C c * f) :
    ∃ n : ℕ, c = n + constantCoeff R := by
  obtain ⟨n, g, hg, hfg⟩ : ∃ (n : ℕ) (g : PowerSeries ℚ), constantCoeff g ≠ 0 ∧ f = X ^ n * g := by
    classical
    have hex : ∃ n, coeff n f ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf (PowerSeries.ext (by simpa using hc))
    have hdiv : X ^ (Nat.find hex) ∣ f := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      simpa using Nat.find_min hex hm
    obtain ⟨g, hg⟩ := hdiv
    refine ⟨Nat.find hex, g, ?_, hg⟩
    have h1 := Nat.find_spec hex
    intro h0
    apply h1
    generalize Nat.find hex = m at *
    have := PowerSeries.coeff_X_pow_mul g m 0
    rw [zero_add] at this
    rw [hg, this, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  refine ⟨n, ?_⟩
  have hX : (X : PowerSeries ℚ) * d⁄dX ℚ (X ^ n) = C (n : ℚ) * X ^ n := by
    ext m
    cases m with
    | zero => cases n <;> simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      split_ifs with hm
      · subst hm; push_cast; ring
      · simp
  have key : X ^ n * (C (n : ℚ) * g + X * d⁄dX ℚ g + R * g) = X ^ n * (C c * g) := by
    rw [crit, hfg, leib] at h
    linear_combination h - g * hX
  have k2 := mul_left_cancel₀ (pow_ne_zero n PowerSeries.X_ne_zero) key
  have k3 := congrArg constantCoeff k2
  simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    zero_mul, add_zero] at k3
  apply mul_right_cancel₀ hg
  linarith

lemma le (R R' : PowerSeries ℚ) (E : PowerSeries ℚ ≃ₗ[ℚ] PowerSeries ℚ)
    (hE : ∀ f, E (crit R f) = crit R' (E f)) :
    ∃ n : ℕ, constantCoeff R = n + constantCoeff R' := by
  obtain ⟨e, he⟩ := conj R (C (constantCoeff R)) (by simp)
  have h1 := he 1
  have h2 : crit R (e : PowerSeries ℚ) = constantCoeff R • (e : PowerSeries ℚ) := by
    rw [mul_one] at h1
    rw [h1, crit, PowerSeries.smul_eq_C_mul]
    simp [mul_comm]
  refine eig R' (E e) _ ?_ ?_
  · rw [Ne, LinearEquiv.map_eq_zero_iff]
    exact e.ne_zero
  · rw [← hE, h2, map_smul, PowerSeries.smul_eq_C_mul]

end OMA_Helpers

open PowerSeries OMA.S_mo_96504 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_96504.main := by
  refine ⟨fun R => ?_, fun R hR => ?_, fun R R' => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨e, he⟩ := exists_unit R
    refine ⟨e, fun f => ?_⟩
    rw [Units.inv_mul_eq_iff_eq_mul, leib, he]
    ring
  · obtain ⟨e, he⟩ := conj R 0 (by simpa using hR)
    refine ⟨e, fun f => ?_⟩
    rw [Units.inv_mul_eq_iff_eq_mul, he]
  · rintro ⟨E, hE⟩
    obtain ⟨n, hn⟩ := le R R' E hE
    obtain ⟨m, hm⟩ := le R' R E.symm (fun f => by
      rw [LinearEquiv.symm_apply_eq, hE, LinearEquiv.apply_symm_apply])
    have h1 : (0 : ℚ) ≤ n := n.cast_nonneg
    have h2 : (0 : ℚ) ≤ m := m.cast_nonneg
    linarith
  · obtain ⟨e, he⟩ := conj R' R h.symm
    refine ⟨LinearEquiv.ofBijective (LinearMap.mulLeft ℚ (e : PowerSeries ℚ)) ⟨?_, ?_⟩, ?_⟩
    · intro x y hxy
      exact e.isUnit.mul_left_cancel hxy
    · intro y
      exact ⟨((e⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * y, by simp⟩
    · intro f
      exact (he f).symm
