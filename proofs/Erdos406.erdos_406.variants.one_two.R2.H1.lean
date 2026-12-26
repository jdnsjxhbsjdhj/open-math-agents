import OMAReductions.R_Erdos406_erdos_406_variants_one_two_R2
import Mathlib

-- Credit: @bigdegenenergy

private theorem power_remainder (k : ℕ) : (2 : ℕ) ^ k % 27 = 2 ^ (k % 18) % 27 := by
  have hblock (j : ℕ) : ((2 : ℕ) ^ 18) ^ j % 27 = 1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih] <;> decide
  calc
    (2 : ℕ) ^ k % 27 = 2 ^ (k % 18 + 18 * (k / 18)) % 27 :=
      congrArg (fun e : ℕ => (2 : ℕ) ^ e % 27) (Nat.mod_add_div k 18).symm
    _ = 2 ^ (k % 18) % 27 := by
      rw [pow_add, pow_mul, Nat.mul_mod, hblock, mul_one, Nat.mod_mod]

private theorem zero_of_remainder (n : ℕ) (hn : 9 ≤ n)
    (hr : n % 27 ∈ [1, 2, 4, 8, 5, 10, 20, 19, 11, 7]) :
    0 ∈ Nat.digits 3 n := by
  have hbase : 1 < (3 : ℕ) := by decide
  rw [Nat.digits_eq_cons_digits_div hbase (show n ≠ 0 by omega),
    Nat.digits_eq_cons_digits_div hbase (show n / 3 ≠ 0 by omega),
    Nat.digits_eq_cons_digits_div hbase (show n / 3 / 3 ≠ 0 by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [List.mem_cons]
  have hd := Nat.mod_add_div n 27
  omega

theorem OMA.solution : OMA.R_Erdos406_erdos_406_variants_one_two_R2.H1 := by
  intro k hk hr
  apply zero_of_remainder
  · calc
      9 ≤ (2 : ℕ) ^ 5 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  · rw [power_remainder]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
