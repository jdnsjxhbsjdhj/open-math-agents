import OMAReductions.R_oeis_a062518_R1_H2_R1
import Mathlib

open OMA.S_oeis_a062518

private lemma pandigital_mul_ten {x : ℕ} (hx : x ≠ 0) (hp : Pandigital x) :
    Pandigital (10 * x) := by
  unfold Pandigital at *
  have hdig : Nat.digits 10 (10 * x) = 0 :: Nat.digits 10 x := by
    rw [show 10 * x = 0 + 10 * x by omega]
    exact Nat.digits_add 10 (by decide) 0 x (by decide) (Or.inr hx)
  rw [hdig, List.toFinset_cons, hp]
  exact Finset.insert_eq_of_mem (Finset.mem_range.mpr (by decide))

private lemma pandigital_pow_ten_mul {x : ℕ} (hx : x ≠ 0) (hp : Pandigital x) :
    ∀ k : ℕ, Pandigital (10 ^ k * x)
  | 0 => by simpa using hp
  | k + 1 => by
    rw [pow_succ', mul_assoc]
    exact pandigital_mul_ten (mul_ne_zero (by positivity) hx) (pandigital_pow_ten_mul hx hp k)

theorem OMA.solution : OMA.R_oeis_a062518_R1_H2_R1.H1 := by
  intro m e hm hp
  rw [Nat.mul_pow]
  have hne : m ^ e ≠ 0 := pow_ne_zero e (by omega)
  exact pandigital_pow_ten_mul hne hp e
