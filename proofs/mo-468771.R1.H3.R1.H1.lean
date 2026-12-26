import OMAReductions.R_mo_468771_R1_H3_R1

/-!
# Proof of `mo-468771.R1.H3.R1.H1`

Eliminates all 8 values `n ≤ 300` with `n % 36 = 35` by exhibiting a prime `p`
such that `p ∣ m` and `¬ p ^ 2 ∣ m` for one of `m ∈ {n, n + 1, n + 2}`.
-/

namespace OMA.P_mo_468771_R1_H3_R1_H1

open OMA.S_mo_468771

private lemma not_powerful_of_prime {m p : ℕ} (hp : p.Prime) (hd : p ∣ m) (hnd : ¬ p ^ 2 ∣ m) :
    ¬ Powerful m :=
  fun h => hnd (h.2 p hp hd)

theorem solve : OMA.R_mo_468771_R1_H3_R1.H1 := by
  intro n hle hmod ⟨h0, h1, h2⟩
  have hcases : n = 35 ∨ n = 71 ∨ n = 107 ∨ n = 143 ∨ n = 179 ∨ n = 215 ∨ n = 251 ∨ n = 287 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_powerful_of_prime (p := 5) (by norm_num) (by norm_num) (by norm_num) h0
  · exact not_powerful_of_prime (p := 71) (by norm_num) (by norm_num) (by norm_num) h0
  · exact not_powerful_of_prime (p := 107) (by norm_num) (by norm_num) (by norm_num) h0
  · exact not_powerful_of_prime (p := 11) (by norm_num) (by norm_num) (by norm_num) h0
  · exact not_powerful_of_prime (p := 179) (by norm_num) (by norm_num) (by norm_num) h0
  · exact not_powerful_of_prime (p := 5) (by norm_num) (by norm_num) (by norm_num) h0
  · exact not_powerful_of_prime (p := 251) (by norm_num) (by norm_num) (by norm_num) h0
  · exact not_powerful_of_prime (p := 7) (by norm_num) (by norm_num) (by norm_num) h0

end OMA.P_mo_468771_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_468771_R1_H3_R1.H1 :=
  OMA.P_mo_468771_R1_H3_R1_H1.solve
