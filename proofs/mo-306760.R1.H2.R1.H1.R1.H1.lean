import OMAReductions.R_mo_306760_R1_H2_R1_H1_R1

open OMA.S_mo_306760

private lemma nu_ne_100 : nonunitaryDivisorSum 100 ≠ 100 := by decide
private lemma nu_ne_196 : nonunitaryDivisorSum 196 ≠ 196 := by decide
private lemma nu_ne_200 : nonunitaryDivisorSum 200 ≠ 200 := by decide
private lemma nu_ne_300 : nonunitaryDivisorSum 300 ≠ 300 := by decide

theorem OMA.solution : OMA.R_mo_306760_R1_H2_R1_H1_R1.H1 := by
  intro n hpos hle h4 hex hfact hsum
  rcases hex with ⟨p, hp, hp2, hpp⟩
  have h2le : 2 ≤ n.factorization 2 := by
    have h22 : 2 ^ 2 ∣ n := h4
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos.ne').mp h22
  have h4le : 4 ≤ 2 ^ (n.factorization 2) := by
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (n.factorization 2) := Nat.pow_le_pow_right (by omega) h2le
  have hp_lt : 2 ^ (n.factorization 2) < p := hfact p hp hp2 hpp
  have hp5 : 5 ≤ p := by omega
  have hcop : Nat.Coprime 4 (p * p) := by
    have h2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)
    have h4p : Nat.Coprime 4 p := by
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2p.pow_left 2
    exact h4p.mul_right h4p
  have h4pp : 4 * (p * p) ∣ n := hcop.mul_dvd_of_dvd_of_dvd h4 hpp
  have h4pp_le : 4 * (p * p) ≤ 300 := le_trans (Nat.le_of_dvd hpos h4pp) hle
  have hp8 : p ≤ 8 := by nlinarith
  have hp_cases : p = 5 ∨ p = 7 := by
    have h6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
    have h8 : p ≠ 8 := fun h => by subst h; exact absurd hp (by decide)
    omega
  rcases hp_cases with rfl | rfl
  · rcases h4pp with ⟨m, rfl⟩
    have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm with rfl | rfl | rfl
    · exact absurd hsum nu_ne_100
    · exact absurd hsum nu_ne_200
    · exact absurd hsum nu_ne_300
  · rcases h4pp with ⟨m, rfl⟩
    have hm : m = 1 := by omega
    subst hm
    exact absurd hsum nu_ne_196
