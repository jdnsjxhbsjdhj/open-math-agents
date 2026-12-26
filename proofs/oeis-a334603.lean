import OMAStatements.S_oeis_a334603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a334603.main := by
  rintro (_ | n) h
  · omega
  have := Fact.mk (Nat.one_lt_pow n.succ_ne_zero (by norm_num : 1 < 11))
  have h1 := ZMod.orderOf_one_add_mul_prime (by norm_num : Nat.Prime 11) (by norm_num) (-1)
    (by norm_num) n
  have h2 : orderOf (-1 : ZMod (11 ^ (n + 1))) = 2 := by
    rw [orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg]
    exact fun h => absurd (h ▸ Odd.pow (by decide) : Odd 2) (by decide)
  have := (Commute.all (-1 : ZMod (11 ^ (n + 1))) (1 + (11 : ℕ) * (-1 : ℤ))).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw [h1, h2]; exact Nat.Coprime.pow_right n (by norm_num))
  rw [h1, h2] at this
  rw [Nat.add_sub_cancel, ← this]
  show orderOf (10 : ZMod (11 ^ (n + 1))) = _
  congr 1
  push_cast
  ring
