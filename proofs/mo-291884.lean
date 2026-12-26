import OMAStatements.S_mo_291884
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291884.main := by
  intro k A n m d r
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_291884.maassCoeff
    have h : Nat.gcd n (Nat.gcd r.natAbs m) = Nat.gcd m (Nat.gcd r.natAbs n) := by
      rw [Nat.gcd_comm n, Nat.gcd_comm r.natAbs m, Nat.gcd_assoc]
    have h2 : 4 * (n : ℤ) * (m : ℤ) = 4 * (m : ℤ) * (n : ℤ) := by ring
    rw [h, h2]
  · unfold OMA.S_mo_291884.maassCoeff
    rw [Int.natAbs_neg, neg_sq]
  · intro h
    unfold OMA.S_mo_291884.maassCoeff
    rw [h]
    simp
  · rintro ⟨a, rfl⟩ hr ⟨b, rfl⟩
    obtain ⟨c, rfl⟩ := Int.natCast_dvd.mpr hr
    have h : 4 * ((d * a : ℕ) : ℤ) * ((d * b : ℕ) : ℤ) - ((d : ℤ) * c) ^ 2
        = (d : ℤ) ^ 2 * (4 * (a * b) - c ^ 2) := by
      push_cast
      ring
    rw [h]
    refine ⟨dvd_mul_right _ _, ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hd'), Int.mul_ediv_cancel_left _ hd']
      omega
