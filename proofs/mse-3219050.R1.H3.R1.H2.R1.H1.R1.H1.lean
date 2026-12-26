import OMAReductions.R_mse_3219050_R1_H3_R1_H2_R1_H1_R1
import Mathlib

private lemma not_prime_of_mod_zero {n d : ℕ} (hd1 : d ≠ 1) (hdlt : d < n) (hmod : n % d = 0) : ¬ n.Prime := by
  intro hp
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
  · exact hd1 rfl
  · exact Nat.lt_irrefl _ hdlt

theorem OMA.solution : OMA.R_mse_3219050_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi h12 h9 h5a h5b h7a h7b h13a h13b h17a h17b h19a h19b _ _ _ _ hpm hpp
  have hk_eq : n = 36 * (n / 36) + 9 := by omega
  set k := n / 36
  have hk_lo : 1 ≤ k := by omega
  have hk_hi : k ≤ 8 := by omega
  interval_cases k
  · have hn : n = 45 := by omega
    subst hn
    exact not_prime_of_mod_zero (d := 11) (by decide) (by decide +kernel) (by decide +kernel) hpp
  · have hn : n = 81 := by omega
    subst hn
    exact not_prime_of_mod_zero (d := 281) (by decide) (by decide +kernel) (by decide +kernel) hpm
  · omega
  · omega
  · omega
  · omega
  · have hn : n = 261 := by omega
    subst hn
    exact not_prime_of_mod_zero (d := 47) (by decide) (by decide +kernel) (by decide +kernel) hpp
  · omega
