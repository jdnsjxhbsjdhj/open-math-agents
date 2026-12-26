import OMAStatements.S_mo_382143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_382143.main := by
  intro R k _ _ _ p _ _ φ ζ h1 hne
  constructor
  · have h : (φ ζ - 1) ^ p = 0 := by
      rw [sub_pow_char, ← map_pow, h1]
      simp
    exact sub_eq_zero.mp (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp h)
  · have hS : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
      have h := geom_sum_mul ζ p
      rw [h1, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
    have hd : ζ - 1 ∣ ∑ i ∈ Finset.range p, (ζ ^ i - 1) :=
      Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one ζ i
    rw [Finset.sum_sub_distrib, hS] at hd
    simpa using hd
