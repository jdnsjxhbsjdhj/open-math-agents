import OMAStatements.S_mo_289509
import Mathlib

open OMA.S_mo_289509 in
theorem OMA.solution : type_of% @OMA.S_mo_289509.main := by
  intro t n0 c c1 c2 p n k s ns A _ y
  refine ⟨by simp [inOrder], by simp [inOrder], ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    simp only [inOrder, qmul, Prod.snd_add, Prod.snd_neg] at *
    refine ⟨dvd_add ha hb, (dvd_neg).2 ha, ?_⟩
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _))
      (dvd_mul_of_dvd_right hb _)
  · constructor
    · intro h a ha
      exact dvd_trans (Int.natCast_dvd_natCast.2 h) ha
    · intro h
      have := h (0, (c2 : ℤ)) (by simp [inOrder])
      exact Int.natCast_dvd_natCast.1 this
  · intro a
    simp only [inOrder, Int.natCast_dvd]
    exact Nat.lcm_dvd_iff.symm
  · intro B
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (B + p * ∏ j : Fin s, ns j + 1)
    refine ⟨q, hq2, by omega, ?_⟩
    intro hp hns hd
    have hpos : 0 < p * ∏ j : Fin s, ns j := by
      apply Nat.mul_pos (Nat.pos_of_ne_zero hp)
      exact Finset.prod_pos (fun j _ => Nat.pos_of_ne_zero (hns j))
    have := Nat.le_of_dvd hpos hd
    omega
  · intro hkn ⟨z, hz⟩
    refine ⟨(p ^ (n - k) : ℕ) • z, ?_⟩
    rw [hz, smul_smul, ← pow_add, Nat.add_sub_cancel' hkn]
