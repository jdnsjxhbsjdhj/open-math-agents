import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1

/-!
# Combined-Modulus Divisibility Bridge for Carmichael's High-Three Branch

Combines the five pairwise coprime forced prime-power divisors `108`, `49`, `1849`, `361`, and
`16129` into their exact product `56973301988652`, proving
`OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1.H1`.
-/

theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1.H1 := by
  intro hk n hn h108 h49 h1849 h361 h16129
  have h : 108 * 49 * 1849 * 361 * 16129 ∣ n :=
    (by norm_num : Nat.Coprime (108 * 49 * 1849 * 361) 16129).mul_dvd_of_dvd_of_dvd
      ((by norm_num : Nat.Coprime (108 * 49 * 1849) 361).mul_dvd_of_dvd_of_dvd
        ((by norm_num : Nat.Coprime (108 * 49) 1849).mul_dvd_of_dvd_of_dvd
          ((by norm_num : Nat.Coprime 108 49).mul_dvd_of_dvd_of_dvd h108 h49)
          h1849)
        h361)
      h16129
  norm_num at h
  rcases h with ⟨k, rfl⟩
  exact hk k (Nat.pos_of_mul_pos_left hn)
