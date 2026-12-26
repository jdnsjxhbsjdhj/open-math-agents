import OMAReductions.R_three_consecutive_integral_fibonacci_means_R1
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

-- Step three-consecutive-integral-fibonacci-means.R1.H1: hypothesis H1 of reduction three-consecutive-integral-fibonacci-means.R1
-- Credit: @sdphadke
-- Prime Frobenius for Fibonacci: F_p = (5/p) mod p, via (1+sqrt5)^p in Z[sqrt5].

-- Frobenius: (1 + √5)^p = 1 + √5^p mod p gives L_p = 1 and F_p = 5^(p/2) = (p/5) mod p
-- (Euler's criterion and quadratic reciprocity); halving by 2 finishes each residue class of p mod 5.
section
open Nat Zsqrtd

/-- `(1 + √5)^(n+1) = 2^n * (L_(n+1) + F_(n+1) √5)` with `L_(n+1) = 2 F_n + F_(n+1)`. -/
lemma pw (n : ℕ) : (1 + sqrtd : ℤ√5) ^ (n + 1) = ⟨2 ^ n * (2 * fib n + fib (n + 1)), 2 ^ n * fib (n + 1)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [fib_add_two, pow_succ] <;> ring

lemma sq5 (m : ℕ) : (sqrtd : ℤ√5) ^ (2 * m + 1) = ⟨0, 5 ^ m⟩ := by
  rw [_root_.pow_succ', pow_mul, sq, dmuld, ← Int.cast_pow, intCast_val, muld_val, mul_zero]

end

theorem OMA.solution : OMA.R_three_consecutive_integral_fibonacci_means_R1.H1 :=
  fun p hp hp5 => by
    rcases hp.eq_two_or_odd' with rfl | ⟨m, hm⟩
    · decide
    have := Fact.mk hp
    have h2 : (2 : ZMod p) ≠ 0 := ZMod.prime_ne_zero p 2 (by omega)
    have e3 := legendreSym.eq_pow p (5 : ℕ)
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) rfl ⟨m, hm⟩,
      jacobiSym.mod_left, ← Int.natCast_mod] at e3
    have e := congrArg (fun z : ℤ√5 => ((z.re, z.im) : ZMod p × ZMod p)) (add_pow_prime_eq hp 1 Zsqrtd.sqrtd)
    simp at e
    have := hp.eq_one_or_self_of_dvd 5
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases (by omega : p % 5 = 1 ∨ p % 5 = 4 ∨ p % 5 = 2 ∨ p % 5 = 3) with h | h | h | h <;>
      subst hm <;>
      simp [pw, sq5, show (2 : ZMod (2 * m + 1)) ^ (2 * m) = 1 from ZMod.pow_card_sub_one_eq_one h2] at e <;>
      norm_num [h, ← e.2, Nat.fib_add_two, show (2 * m + 1) / 2 = m by omega] at e3 ⊢ <;>
      first
        | exact ⟨mul_left_cancel₀ h2 (by linear_combination e.1 + e3), by simp [← e3]⟩
        | exact (fun k => ⟨k, by linear_combination k - e3⟩) (mul_left_cancel₀ h2 (by linear_combination e.1 - e3))
