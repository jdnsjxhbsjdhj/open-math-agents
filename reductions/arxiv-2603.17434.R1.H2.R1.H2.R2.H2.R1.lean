import OMAReductions.R_arxiv_2603_17434_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
The parent leaf asks that `S_i(a) + 1` is not a square `b ^ 2` for `a ≥ 3`, `i ≥ 3`.
Split by the index modulo four. For `i = 4k` the identity `S_{2n} + 1 = C_n S_n`
with coprime factors makes `C_{2k}(a)` a square, but `C_{2k} = C_k ^ 2 - 2`,
which is impossible modulo four. This case is proved here. The odd indices (H1)
and the indices `4k + 2` (H2) stay open.
-/

open Polynomial Polynomial.Chebyshev

namespace OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R2_H2_R1

private theorem stride (n : ℤ) (k : ℕ) :
    C ℤ (k : ℤ) * S ℤ n = S ℤ (n + k) + S ℤ (n - k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [two_mul]
  | one =>
    simp only [Nat.cast_one, C_one]
    linear_combination -(S_add_one ℤ n)
  | more k hk hk1 =>
    push_cast at hk1 ⊢
    rw [show n + ((k : ℤ) + 2) = n + k + 2 by ring,
      show n - ((k : ℤ) + 2) = n - k - 2 by ring]
    have hplus := S_add_two ℤ (n + k)
    have hminus := S_sub_two ℤ (n - k)
    rw [show n + (k : ℤ) + 1 = n + ((k : ℤ) + 1) by ring] at hplus
    rw [show n - (k : ℤ) - 1 = n - ((k : ℤ) + 1) by ring] at hminus
    linear_combination S ℤ n * C_add_two ℤ k + X * hk1 - hk - hplus - hminus

private theorem pos_inc {a : ℤ} (ha : 3 ≤ a) (n : ℕ) :
    0 < (S ℤ (n : ℤ)).eval a ∧ (S ℤ (n : ℤ)).eval a < (S ℤ ((n + 1 : ℕ) : ℤ)).eval a := by
  induction n with
  | zero => constructor <;> simp [S_zero, S_one]; omega
  | succ n ih =>
    have h' := congrArg (Polynomial.eval a) (S_add_two ℤ (n : ℤ))
    simp only [eval_sub, eval_mul, eval_X] at h'
    push_cast at ih ⊢
    rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, h']
    have hpos := ih.1.trans ih.2
    have hprod := mul_nonneg (show 0 ≤ a - 2 by omega) hpos.le
    exact ⟨hpos, by nlinarith only [ih.2, hprod]⟩

private theorem S_even_zero (k : ℕ) : (S ℤ (2 * (k : ℤ))).eval 0 = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := congrArg (Polynomial.eval (0 : ℤ)) (S_add_two ℤ (2 * (k : ℤ)))
    simp only [eval_sub, eval_mul, eval_X, zero_mul, zero_sub] at h
    rw [show 2 * ((k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 2 by push_cast; ring, h, ih, pow_succ]
    ring

private theorem cop (a : ℤ) (k : ℕ) :
    IsCoprime ((C ℤ (2 * (k : ℤ))).eval a) ((S ℤ (2 * (k : ℤ))).eval a) := by
  have hcas := congrArg (Polynomial.eval a) (S_sq_add_S_sq ℤ (2 * (k : ℤ) - 1))
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, sub_add_cancel] at hcas
  have hC := congrArg (Polynomial.eval a) (C_eq_S_sub_X_mul_S ℤ (2 * (k : ℤ)))
  simp only [eval_sub, eval_mul, eval_X, eval_ofNat] at hC
  obtain ⟨t, ht⟩ := Polynomial.sub_dvd_eval_sub a 0 (S ℤ (2 * (k : ℤ)))
  rw [S_even_zero] at ht
  have hsq : ((-1 : ℤ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 : IsCoprime ((S ℤ (2 * (k : ℤ))).eval a) a :=
    ⟨(-1) ^ k, -((-1) ^ k * t), by linear_combination ((-1 : ℤ) ^ k) * ht + hsq⟩
  have h2 : IsCoprime ((S ℤ (2 * (k : ℤ))).eval a) ((S ℤ (2 * (k : ℤ) - 1)).eval a) :=
    ⟨(S ℤ (2 * (k : ℤ))).eval a,
      (S ℤ (2 * (k : ℤ) - 1)).eval a - a * (S ℤ (2 * (k : ℤ))).eval a,
      by linear_combination hcas⟩
  obtain ⟨u, v, huv⟩ := h1.mul_right h2
  rw [hC]
  exact ⟨-v, u + 2 * v, by linear_combination huv⟩

private theorem four_case (a k : ℕ) (ha : 3 ≤ a) (b : ℤ) :
    (S ℤ ((4 * k : ℕ) : ℤ)).eval (a : ℤ) ≠ b ^ 2 - 1 := by
  intro heq
  have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have hprod := congrArg (Polynomial.eval (a : ℤ)) (stride (2 * (k : ℤ)) (2 * k))
  push_cast at hprod
  rw [sub_self, S_zero, show 2 * (k : ℤ) + 2 * k = ((4 * k : ℕ) : ℤ) by push_cast; ring] at hprod
  simp only [eval_mul, eval_add, eval_one] at hprod
  have hcc := congrArg (Polynomial.eval (a : ℤ)) (C_mul_C ℤ (k : ℤ) (k : ℤ))
  rw [sub_self, C_zero, show (k : ℤ) + k = 2 * k by ring] at hcc
  simp only [eval_mul, eval_add, eval_ofNat] at hcc
  have hco := Int.isCoprime_iff_gcd_eq_one.mp (cop (a : ℤ) k)
  obtain ⟨y, hy⟩ := Int.sq_of_gcd_eq_one hco (show _ = b ^ 2 by rw [hprod, heq]; ring)
  have hs := (pos_inc ha' (2 * k)).1
  have h4 := (pos_inc ha' (4 * k)).1
  rw [show ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; ring] at hs
  rcases hy with hy | hy
  · rw [hy] at hcc
    generalize (C ℤ (k : ℤ)).eval (a : ℤ) = p at hcc
    have hz := congrArg (Int.cast : ℤ → ZMod 4) hcc
    push_cast at hz
    generalize (p : ZMod 4) = p' at hz
    generalize (y : ZMod 4) = q at hz
    revert p' q
    decide
  · rw [hy] at hprod
    nlinarith [sq_nonneg y, mul_nonneg hs.le (sq_nonneg y)]

/-- Odd indices: `S_{2m+1}(a) + 1` is not a square. -/
def H1 : Prop := ∀ a m : ℕ, 3 ≤ a → 1 ≤ m → ∀ b : ℤ,
  (S ℤ ((2 * m + 1 : ℕ) : ℤ)).eval (a : ℤ) ≠ b ^ 2 - 1

/-- Indices `4k + 2`: `S_{4k+2}(a) + 1` is not a square. -/
def H2 : Prop := ∀ a k : ℕ, 3 ≤ a → 1 ≤ k → ∀ b : ℤ,
  (S ℤ ((2 * (2 * k + 1) : ℕ) : ℤ)).eval (a : ℤ) ≠ b ^ 2 - 1

theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 a i ha hi b _ _ _ heq
  change (S ℤ (i : ℤ)).eval (a : ℤ) = (b : ℤ) ^ 2 - 1 at heq
  obtain ⟨m, rfl | rfl⟩ : ∃ m, i = 2 * m ∨ i = 2 * m + 1 := ⟨i / 2, by omega⟩
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩
    · exact four_case a k ha b (by rw [show 4 * k = 2 * (2 * k) by ring]; exact heq)
    · exact h2 a k ha (by omega) b heq
  · exact h1 a m ha (by omega) b heq

end OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R2_H2_R1
