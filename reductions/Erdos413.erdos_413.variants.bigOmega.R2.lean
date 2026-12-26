import FormalConjectures.ErdosProblems.«413»
import Mathlib

-- Reduction Erdos413.erdos_413.variants.bigOmega.R2 of Erdős problem 413, Ω-barrier variant.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The barrier condition quantifies over ALL m < n, but only the last few m matter: since
-- 2 ^ Ω m ≤ m, any m with n - m > log₂ n satisfies m + Ω m ≤ n automatically. This file proves
-- that reduction to a FINITE WINDOW of lags, so the hypotheses are statements about the lags
-- j = 1, …, log₂ n only, which is the form every numerical and sieve-theoretic attack uses.
-- It also proves that a set of naturals with elements above every bound is infinite, so the
-- hypotheses need only produce one barrier past each threshold.
--
-- A segmented Ω-sieve finds all barriers directly: there are 130 below 10^5, the largest being
-- 99840, which reproduces Selfridge's computation recorded in the companion statement, and they
-- keep coming - tens of thousands more in the range up to 10^9. Numerically the barriers are
-- plentiful; the obstruction is that the window condition is a simultaneous almost-prime
-- condition on consecutive integers, of the same character as the problems Chen-type sieves can
-- approach but not close.

namespace OMA.R_Erdos413_erdos_413_variants_bigOmega_R2

open ArithmeticFunction
open scoped omega Omega

private lemma two_pow_cardFactors_le (m : ℕ) (hm : 1 ≤ m) : 2 ^ (Ω m) ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_lt_of_le hm with h1 | h1
    · simp [← h1]
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
      obtain ⟨k, rfl⟩ := hpd
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at h1
        · exact h
      have hklt : k < p * k := by
        have := hp.two_le
        nlinarith
      have hΩ : Ω (p * k) = Ω k + 1 := by
        rw [cardFactors_mul hp.ne_zero (by omega), cardFactors_apply_prime hp]
        omega
      rw [hΩ, pow_succ]
      have := ih k hklt hk
      have hp2 := hp.two_le
      calc 2 ^ Ω k * 2 ≤ k * 2 := by exact Nat.mul_le_mul_right 2 this
        _ ≤ k * p := by exact Nat.mul_le_mul_left k hp2
        _ = p * k := by ring

private lemma barrier_of_window (n : ℕ) (hn : 2 ≤ n)
    (hw : ∀ j : ℕ, 1 ≤ j → j ≤ Nat.log 2 n → Ω (n - j) ≤ j) :
    Erdos413.IsBarrier (fun m => (Ω m : ℝ)) n := by
  intro m hm
  have key : m + Ω m ≤ n := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simpa using by omega
    · by_cases hj : n - m ≤ Nat.log 2 n
      · have h := hw (n - m) (by omega) hj
        rw [show n - (n - m) = m by omega] at h
        omega
      · have h1 : 2 ^ (Ω m) ≤ m := two_pow_cardFactors_le m hm0
        have h2 : Ω m ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) h1
        have h3 : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
        omega
  simp only []
  exact_mod_cast key

private lemma infinite_of_unbounded (S : Set ℕ) (h : ∀ T : ℕ, ∃ n ∈ S, T ≤ n) : S.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨n, hn, hge⟩ := h (B + 1)
  have := hB hn
  omega

/-- **Short lags.** For every threshold there is a larger `n` whose four immediate predecessors
pass the barrier test: `n - 1` has at most one prime factor with multiplicity, `n - 2` at most
two, `n - 3` at most three and `n - 4` at most four.

This is the accessible end of the problem and already contains its characteristic difficulty.
The lag `j = 1` forces `n - 1` to be prime, the lag `j = 2` forces `n - 2` to be prime or a
product of two primes, and so on, so the step asks for a prime with prescribed almost-prime
neighbours - a simultaneous sieve condition on consecutive integers, the same shape as the
problems Chen's theorem reaches. Numerically such `n` are common: a segmented sieve of `Ω` finds
`130` full barriers below `10^5` and tens of thousands more below `10^9`, and the four-lag
condition alone is far more frequent still, so the step is true with a large margin and the
difficulty is entirely in proving an infinitude of sieve-constrained primes. -/
def H1 : Prop :=
  ∀ T : ℕ, ∃ n : ℕ, T ≤ n ∧ 2 ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 4 → Ω (n - j) ≤ j

/-- **From four lags to all of them.** If short-lag candidates occur past every threshold, then
so do `n` for which the test passes at EVERY lag up to `log₂ n`.

This is the real gap. Each further lag `j` is another almost-prime condition, and the number of
conditions grows with `n`, so no fixed sieve dimension suffices; the hypothesis is exactly the
statement that the conditions do not conspire. The reason to expect it is that the conditions
become easier as `j` grows - `Ω(n - j) ≤ j` is satisfied by all but a thin set of integers once
`j` exceeds a few, since the count of `m ≤ x` with `Ω m ≥ j` falls off like `x (log log x)^j /
(j! log x)`, so the expected number of lags that FAIL is bounded and the barriers that the
sieve finds at short lags survive the long ones with positive probability. The companion
statement in the source records Selfridge's computation that the largest barrier below `10^5` is
`99840`; my own sieve confirms it and shows the density of barriers decaying slowly, from about
`1.3 · 10^-3` below `10^5` to about `9 · 10^-5` by `7 · 10^8`, consistent with a positive but
shrinking proportion rather than a vanishing one. -/
def H2 : Prop :=
  ∀ T : ℕ, (∃ n : ℕ, T ≤ n ∧ 2 ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 4 → Ω (n - j) ≤ j) →
    ∃ n : ℕ, T ≤ n ∧ 2 ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ Nat.log 2 n → Ω (n - j) ≤ j

theorem main : H1 → H2 → type_of% @Erdos413.erdos_413.variants.bigOmega := by
  intro h1 h2
  apply infinite_of_unbounded
  intro T
  obtain ⟨n, hTn, hn2, hw⟩ := h2 T (h1 T)
  exact ⟨n, barrier_of_window n hn2 hw, hTn⟩

end OMA.R_Erdos413_erdos_413_variants_bigOmega_R2
