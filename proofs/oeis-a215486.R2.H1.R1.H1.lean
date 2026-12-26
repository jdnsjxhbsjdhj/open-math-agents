import OMAReductions.R_oeis_a215486_R2_H1_R1

/-!
Proof of `oeis-a215486.R2.H1.R1.H1`:
for every odd composite squarefree `n` with `400 < n ≤ 700` and `3 ∣ n`,
`Nat.totient n` does not divide `n - 1`.

Writing `n = 3 * k`, we have `134 ≤ k ≤ 233`, `k` odd, and `¬ 3 ∣ k`
(since `9 ∣ n` contradicts `Squarefree n`). This leaves 33 values of `k`:
2 fail squarefreeness (`k = 169 = 13 ^ 2` and `k = 175 = 5 ^ 2 * 7`),
19 have `k` prime so `n = 3 * p` gives `Nat.totient n = 2 * (p - 1)` which
cannot divide `3 * p - 1` for `p > 3`, and 12 have `k = p * q` with distinct
primes `3 < p < q` checked directly via `Nat.totient n = 2 * (p - 1) * (q - 1)`.
-/

private lemma not_dvd_three_mul_prime {n p : ℕ} (hn : n = 3 * p) (hp : p.Prime) (hp3 : 3 < p) :
    (n - 1) % Nat.totient n ≠ 0 := by
  have hc : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have htot3 : Nat.totient 3 = 2 := by
    rw [Nat.totient_prime Nat.prime_three]
  have htot : Nat.totient n = 2 * (p - 1) := by
    rw [hn, Nat.totient_mul hc, htot3, Nat.totient_prime hp]
  rw [htot, hn]
  intro h
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h
  rcases m with _ | _ | m
  · simp at hm; omega
  · simp at hm; omega
  · have hge : 2 * (p - 1) * 2 ≤ 2 * (p - 1) * (m + 2) :=
      Nat.mul_le_mul_left (2 * (p - 1)) (by omega)
    rw [← hm] at hge
    omega

private lemma not_dvd_three_mul_two_primes {n p q : ℕ} (hn : n = 3 * p * q)
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 < p) (hpq : p < q)
    (hrem : (3 * p * q - 1) % (2 * (p - 1) * (q - 1)) ≠ 0) :
    (n - 1) % Nat.totient n ≠ 0 := by
  have hc3p : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have hc3q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
  have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
  have hc3pq : Nat.Coprime (3 * p) q := Nat.coprime_mul_iff_left.mpr ⟨hc3q, hcpq⟩
  have htot3 : Nat.totient 3 = 2 := by
    rw [Nat.totient_prime Nat.prime_three]
  have htot : Nat.totient n = 2 * (p - 1) * (q - 1) := by
    rw [hn, Nat.totient_mul hc3pq, Nat.totient_mul hc3p,
        htot3, Nat.totient_prime hp, Nat.totient_prime hq]
  rw [htot, hn]
  exact hrem

theorem OMA.solution : OMA.R_oeis_a215486_R2_H1_R1.H1 := by
  intro n hlo hhi hodd _hnp hsq hmod3
  obtain ⟨t, ht⟩ := hodd
  set k := n / 3 with hk_def
  have hnk : n = 3 * k := by omega
  have hk_lo : 134 ≤ k := by omega
  have hk_hi : k ≤ 233 := by omega
  have hk_odd : k % 2 = 1 := by omega
  by_cases h9 : k % 3 = 0
  · exact (Nat.squarefree_iff_prime_squarefree.mp hsq 3 Nat.prime_three ⟨k / 3, by omega⟩).elim
  by_cases h1 : k < 154
  · rcases (by omega : k = 137 ∨ k = 139 ∨ k = 143 ∨ k = 145 ∨ k = 149 ∨ k = 151) with
      hk | hk | hk | hk | hk | hk
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 137) (by norm_num) (by omega)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 139) (by norm_num) (by omega)
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 11 * 13)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 5 * 29)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 149) (by norm_num) (by omega)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 151) (by norm_num) (by omega)
  by_cases h2 : k < 174
  · rcases (by omega : k = 155 ∨ k = 157 ∨ k = 161 ∨ k = 163 ∨ k = 167 ∨ k = 169 ∨ k = 173) with
      hk | hk | hk | hk | hk | hk | hk
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 5 * 31)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 157) (by norm_num) (by omega)
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 7 * 23)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 163) (by norm_num) (by omega)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 167) (by norm_num) (by omega)
    · exact (Nat.squarefree_iff_prime_squarefree.mp hsq 13 (by norm_num) ⟨3, by omega⟩).elim
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 173) (by norm_num) (by omega)
  by_cases h3 : k < 194
  · rcases (by omega : k = 175 ∨ k = 179 ∨ k = 181 ∨ k = 185 ∨ k = 187 ∨ k = 191 ∨ k = 193) with
      hk | hk | hk | hk | hk | hk | hk
    · exact (Nat.squarefree_iff_prime_squarefree.mp hsq 5 (by norm_num) ⟨21, by omega⟩).elim
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 179) (by norm_num) (by omega)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 181) (by norm_num) (by omega)
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 5 * 37)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 11 * 17)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 191) (by norm_num) (by omega)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 193) (by norm_num) (by omega)
  by_cases h4 : k < 214
  · rcases (by omega : k = 197 ∨ k = 199 ∨ k = 203 ∨ k = 205 ∨ k = 209 ∨ k = 211) with
      hk | hk | hk | hk | hk | hk
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 197) (by norm_num) (by omega)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 199) (by norm_num) (by omega)
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 7 * 29)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 5 * 41)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 11 * 19)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 211) (by norm_num) (by omega)
  · rcases (by omega : k = 215 ∨ k = 217 ∨ k = 221 ∨ k = 223 ∨ k = 227 ∨ k = 229 ∨ k = 233) with
      hk | hk | hk | hk | hk | hk | hk
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 5 * 43)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 7 * 31)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_two_primes (by omega : n = 3 * 13 * 17)
        (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 223) (by norm_num) (by omega)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 227) (by norm_num) (by omega)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 229) (by norm_num) (by omega)
    · exact not_dvd_three_mul_prime (by omega : n = 3 * 233) (by norm_num) (by omega)
