import OMAReductions.R_oeis_a291855_R1_H2_R1
import Mathlib

private lemma not_prime_of_dvd {N d : ℕ} (hd1 : 1 < d) (hdN : d < N) (hdvd : N % d = 0) :
    ¬ N.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdvd) with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a291855_R1_H2_R1.H1 := by
  intro n hn7 hn106 h3 h8 hM _
  have hnp : n.Prime := Nat.Prime.of_mersenne hM
  have h8c : n = 11 ∨ n = 29 ∨ n = 35 ∨ n = 53 ∨ n = 59 ∨ n = 77 ∨ n = 83 ∨ n = 101 := by omega
  rcases h8c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (not_prime_of_dvd (d := 23) (by norm_num) (by norm_num) (by norm_num) hM)
  · exact False.elim (not_prime_of_dvd (d := 233) (by norm_num) (by norm_num) (by norm_num) hM)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 35) hnp)
  · exact False.elim (not_prime_of_dvd (d := 6361) (by norm_num) (by norm_num) (by norm_num) hM)
  · exact False.elim (not_prime_of_dvd (d := 179951) (by norm_num) (by norm_num) (by norm_num) hM)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 77) hnp)
  · exact False.elim (not_prime_of_dvd (d := 167) (by norm_num) (by norm_num) (by norm_num) hM)
  · exact not_prime_of_dvd (d := 809) (by norm_num) (by norm_num) (by norm_num)
