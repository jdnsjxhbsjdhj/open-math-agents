import OMAStatements.S_mo_445342
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_445342.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ _ degA degB pull push d hdegB hpp hdeg
    have hkill : ∀ x : A, x ∈ degA.ker → d • x = 0 := fun x hx ↦ by
      have hpull0 : pull x = 0 := hdegB (by
        rw [hdeg x, show degA x = 0 from hx, mul_zero, map_zero])
      rw [← hpp x, hpull0, map_zero]
    refine ⟨fun x hx ↦ ⟨hkill x hx, addOrderOf_dvd_of_nsmul_eq_zero (hkill x hx)⟩, ?_⟩
    exact AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x ↦ Subtype.ext (by
      change d • x.1 = 0; exact hkill x.1 x.2)
  · intro p ν n hn
    have hfac : p ^ (2 * ν) - 1 = (p ^ ν - 1) * (p ^ ν + 1) := by
      by_cases h0 : p ^ ν = 0
      · have h2 : p ^ (2 * ν) = 0 := by rw [pow_mul', h0, zero_pow (by decide)]
        simp [h0, h2]
      · have h1 : 1 ≤ p ^ ν := Nat.one_le_iff_ne_zero.mpr h0
        have hsq : p ^ (2 * ν) = p ^ ν * p ^ ν := by rw [two_mul, pow_add]
        zify [h1, show 1 ≤ p ^ (2 * ν) by nlinarith]
        rw [two_mul, pow_add]; push_cast; ring
    rw [hfac]
    exact dvd_mul_of_dvd_right hn _
  · intro p ν F _ _ hcard u
    by_cases hu : u = 0
    · subst hu
      rw [zero_pow (by positivity), zero_pow (by
        by_cases h : p ^ ν = 0
        · exfalso; have hc : 0 < Fintype.card F := Fintype.card_pos
          rw [hcard, two_mul, pow_add, h, zero_mul] at hc; exact lt_irrefl 0 hc
        · exact h)]
    · have hpow_card : u ^ (p ^ (2 * ν)) = u := by
        rw [← hcard]; exact FiniteField.pow_card u
      calc (u ^ (p ^ ν + 1)) ^ (p ^ ν)
          = u ^ (p ^ ν * p ^ ν + p ^ ν) := by rw [← pow_mul, add_mul, one_mul]
        _ = u ^ (p ^ (2 * ν)) * u ^ (p ^ ν) := by rw [pow_add, show p ^ ν * p ^ ν = p ^ (2 * ν) by rw [two_mul, pow_add]]
        _ = u * u ^ (p ^ ν) := by rw [hpow_card]
        _ = u ^ (p ^ ν + 1) := by rw [pow_succ']
