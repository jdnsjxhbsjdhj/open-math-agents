import OMAStatements.S_mo_353102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_353102.main := by
  intro p hp
  refine ⟨fun n hn => sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn, fun k => ?_⟩
  have h1 : 1 < p := hp.out.one_lt
  have h2 : (p.digits (p ^ k)).sum = 1 := by
    have h := Nat.digits_base_pow_mul (b := p) (k := k) (m := 1) h1 one_pos
    rw [mul_one] at h
    rw [h, Nat.digits_of_lt p 1 one_ne_zero h1]
    simp
  have h3 : 0 < p ^ k := pow_pos hp.out.pos k
  rw [sub_one_mul_padicValNat_factorial, h2]
  omega
