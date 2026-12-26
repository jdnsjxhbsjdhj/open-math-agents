import OMAReductions.R_oeis_a108069_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic

private lemma prime_dvd_factorial_of_le {p n : ℕ} (hp : Nat.Prime p) (hpn : p ≤ n) :
    p ∣ Nat.factorial n := by
  have hp0 : 0 < p := hp.pos
  have h1 : p ∣ Nat.factorial p := by
    rw [← Nat.mul_factorial_pred hp.ne_zero]
    exact dvd_mul_right p _
  exact dvd_trans h1 (Nat.factorial_dvd_factorial hpn)

private lemma le_of_prime_dvd_factorial {p : ℕ} (hp : Nat.Prime p) :
    ∀ n : ℕ, p ∣ Nat.factorial n → p ≤ n
  | 0, h => by
    have h1 : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have := hp.two_le
    omega
  | n + 1, h => by
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with hd | hd
    · exact Nat.le_of_dvd (by omega) hd
    · have := le_of_prime_dvd_factorial hp n hd
      omega

theorem OMA.solution : OMA.R_oeis_a108069_R1_H2_R1.H2 := by
  intro i₁ i₂ i₃ j₁ j₂ j₃ _ h12 h23 h33 hj32 hj21 hp12 hp23 p hp hlo hhi
  by_cases hmid : j₂ < p
  · have hdvd : p ∣ Nat.factorial i₂ * Nat.factorial j₂ := by
      rw [← hp12]
      exact dvd_mul_of_dvd_right (prime_dvd_factorial_of_le hp hhi) _
    rcases hp.dvd_mul.mp hdvd with hd | hd
    · have := le_of_prime_dvd_factorial hp i₂ hd
      omega
    · have := le_of_prime_dvd_factorial hp j₂ hd
      omega
  · have hpj2 : p ≤ j₂ := by omega
    have hdvd : p ∣ Nat.factorial i₃ * Nat.factorial j₃ := by
      rw [← hp23]
      exact dvd_mul_of_dvd_right (prime_dvd_factorial_of_le hp hpj2) _
    rcases hp.dvd_mul.mp hdvd with hd | hd
    · have := le_of_prime_dvd_factorial hp i₃ hd
      omega
    · have := le_of_prime_dvd_factorial hp j₃ hd
      omega
