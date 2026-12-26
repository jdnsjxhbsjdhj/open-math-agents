import OMAStatements.S_mo_220666
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220666.main := by
  intro K _ h2 h3
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h3 h3) h3
  refine ⟨?_, ?_, ?_⟩
  · intro t s
    constructor
    · rintro ⟨r, hr1, hr2⟩
      have ht : t = -3 * r ^ 2 := by linear_combination hr2
      have hs : s = 2 * r ^ 3 := by linear_combination hr1 - r * hr2
      rw [ht, hs]; ring
    · intro hdisc
      by_cases ht : t = 0
      · subst ht
        have hs2 : s ^ 2 = 0 := by
          have : 27 * s ^ 2 = 0 := by linear_combination hdisc
          exact (mul_eq_zero.mp this).resolve_left h27
        refine ⟨0, ?_, by ring⟩
        have hs : s = 0 := eq_zero_of_pow_eq_zero hs2
        rw [hs]; ring
      · refine ⟨-3 * s / (2 * t), ?_, ?_⟩
        · have h2t : (2 : K) * t ≠ 0 := mul_ne_zero h2 ht
          field_simp [h2t]
          linear_combination -s * hdisc
        · have h2t : (2 : K) * t ≠ 0 := mul_ne_zero h2 ht
          field_simp [h2t]
          linear_combination hdisc
  · intro t s
    constructor
    · rintro ⟨c, m, hm⟩
      have h3c := congrArg (fun p : Polynomial K ↦ p.coeff 3) hm
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h3c
      have hm3 : m = 3 := by
        by_contra hne
        simp [Ne.symm hne] at h3c
        exact h4 h3c
      subst hm3
      have h1c := congrArg (fun p : Polynomial K ↦ p.coeff 1) hm
      have h0c := congrArg (fun p : Polynomial K ↦ p.coeff 0) hm
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h1c h0c
      exact ⟨h1c.resolve_left h4, h0c.resolve_left h4⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨4, 3, by simp⟩
  · intro n hn t ht
    rintro ⟨c, m, hm⟩
    have h0c := congrArg (fun p : Polynomial K ↦ p.coeff 0) hm
    have hpos : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at h0c
    have hm0 : m = 0 := by
      by_contra hne
      simp [Ne.symm hne] at h0c
      exact h0c.elim h4 ht
    subst hm0
    have hnc := congrArg (fun p : Polynomial K ↦ p.coeff (n + 1)) hm
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow, hpos.symm] at hnc
    exact h4 hnc
