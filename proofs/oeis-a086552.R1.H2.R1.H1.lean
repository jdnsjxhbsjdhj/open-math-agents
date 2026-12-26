import OMAReductions.R_oeis_a086552_R1_H2_R1
import Mathlib

private lemma tau_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_pair hp.one_lt.ne]

private lemma tau_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

theorem OMA.solution : OMA.R_oeis_a086552_R1_H2_R1.H1 := by
  intro n hge hle
  rcases (by omega : n = 26 ∨ n = 27 ∨ n = 28) with rfl | rfl | rfl
  · refine ⟨266240, by decide, ?_⟩
    have hp : (266239 : ℕ).Prime := by norm_num
    have hx : (266240 : ℕ).divisors.card = 52 := by
      change (2 ^ 12 * (5 * 13)).divisors.card = 52
      rw [Nat.Coprime.card_divisors_mul (by decide), Nat.Coprime.card_divisors_mul (by decide),
          tau_prime_pow (by norm_num) 12, tau_prime (by norm_num), tau_prime (by norm_num)]
    rw [hx, show 266240 - 1 = 266239 from rfl, tau_prime hp]
  · refine ⟨6300, by decide, ?_⟩
    have hp : (6299 : ℕ).Prime := by norm_num
    have hx : (6300 : ℕ).divisors.card = 54 := by
      change (2 ^ 2 * (3 ^ 2 * (5 ^ 2 * 7))).divisors.card = 54
      rw [Nat.Coprime.card_divisors_mul (by decide), Nat.Coprime.card_divisors_mul (by decide),
          Nat.Coprime.card_divisors_mul (by decide),
          tau_prime_pow (by norm_num) 2, tau_prime_pow (by norm_num) 2,
          tau_prime_pow (by norm_num) 2, tau_prime (by norm_num)]
    rw [hx, show 6300 - 1 = 6299 from rfl, tau_prime hp]
  · refine ⟨6720, by decide, ?_⟩
    have hp : (6719 : ℕ).Prime := by norm_num
    have hx : (6720 : ℕ).divisors.card = 56 := by
      change (2 ^ 6 * (3 * (5 * 7))).divisors.card = 56
      rw [Nat.Coprime.card_divisors_mul (by decide), Nat.Coprime.card_divisors_mul (by decide),
          Nat.Coprime.card_divisors_mul (by decide),
          tau_prime_pow (by norm_num) 6, tau_prime (by norm_num),
          tau_prime (by norm_num), tau_prime (by norm_num)]
    rw [hx, show 6720 - 1 = 6719 from rfl, tau_prime hp]
