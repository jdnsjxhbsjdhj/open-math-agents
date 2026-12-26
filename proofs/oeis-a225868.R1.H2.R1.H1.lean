import OMAReductions.R_oeis_a225868_R1_H2_R1
import Mathlib

private lemma not_prime_of_seven_dvd {n : ℕ} (hgt : 7 < n) (hdvd : 7 ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 7 hdvd with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a225868_R1_H2_R1.H1 := by
  intro t hmem hp1 hp2 hp3 _ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  set q := t / 7
  have ht : t = 7 * q + (t % 7) := by omega
  rcases hmem with h0 | h2 | h3 | h4
  · rw [h0] at ht
    have hd : 7 ∣ 3600 * t ^ 2 + 7260 * t + 3661 := by
      refine ⟨25200 * q ^ 2 + 7260 * q + 523, ?_⟩
      rw [ht]; ring
    exact not_prime_of_seven_dvd (by omega) hd hp3
  · rw [h2] at ht
    have hd : 7 ∣ 30 * t + 31 := ⟨30 * q + 13, by rw [ht]; ring⟩
    exact not_prime_of_seven_dvd (by omega) hd hp1
  · rw [h3] at ht
    have hd : 7 ∣ 3600 * t ^ 2 + 7260 * t + 3661 := by
      refine ⟨25200 * q ^ 2 + 28860 * q + 8263, ?_⟩
      rw [ht]; ring
    exact not_prime_of_seven_dvd (by omega) hd hp3
  · rw [h4] at ht
    have hd : 7 ∣ 60 * t + 61 := ⟨60 * q + 43, by rw [ht]; ring⟩
    exact not_prime_of_seven_dvd (by omega) hd hp2
