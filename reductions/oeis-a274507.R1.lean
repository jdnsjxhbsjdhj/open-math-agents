import OMAStatements.S_oeis_a274507

/-!
Reduction `oeis-a274507.R1` of OEIS A274507 (infinitely many primes
`p = q + (q + 8) + 1 = 2 * q + 9` where `q` and `q + 8` are both prime).

We prove directly:
1. For every prime triple `(q, q + 8, 2 * q + 9)` with `q ≥ 7`,
   `q % 30 = 11 ∨ q % 30 = 29` (since `2 ∤ q`, `3 ∤ q`, `3 ∤ q + 8`,
   `5 ∤ q`, `5 ∤ q + 8`, `5 ∤ 2 * q + 9`).
2. The base witness `q = 11` gives `p = 31` (with `11, 19, 31` all prime),
   discharging `M < 31`.

This splits the remaining conjecture into:
* `H1`: medium range `31 ≤ M < 1000` in the reduced mod-30 triple form;
* `H2`: large range `1000 ≤ M < 10000` in the reduced mod-30 triple form;
* `H3`: asymptotic regime `10000 ≤ M` in the reduced mod-30 triple form.
-/

namespace OMA.R_oeis_a274507_R1

private lemma q_mod_30 {q : ℕ} (hq7 : 7 ≤ q) (h1 : q.Prime) (h2 : (q + 8).Prime)
    (h3 : (2 * q + 9).Prime) : q % 30 = 11 ∨ q % 30 = 29 := by
  have nd2 : ¬ 2 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) h1).mp h; omega
  have nd3a : ¬ 3 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) h1).mp h; omega
  have nd3b : ¬ 3 ∣ q + 8 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) h2).mp h; omega
  have nd5a : ¬ 5 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) h1).mp h; omega
  have nd5b : ¬ 5 ∣ q + 8 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) h2).mp h; omega
  have nd5c : ¬ 5 ∣ 2 * q + 9 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) h3).mp h; omega
  rw [Nat.dvd_iff_mod_eq_zero] at nd2 nd3a nd3b nd5a nd5b nd5c
  have hlt : q % 30 < 30 := Nat.mod_lt q (by norm_num)
  interval_cases h : q % 30 <;> omega

private lemma base_31 :
    Nat.Prime 31 ∧ ∃ q : ℕ, q.Prime ∧ (q + 8).Prime ∧ 31 = q + (q + 8) + 1 :=
  ⟨by norm_num, 11, by norm_num, by norm_num, by norm_num⟩

/-- Medium range `31 ≤ M < 1000` in the reduced mod-30 prime-triple form. -/
def H1 : Prop :=
  ∀ M : ℕ, 31 ≤ M → M < 1000 →
    ∃ q : ℕ, M < 2 * q + 9 ∧ (q % 30 = 11 ∨ q % 30 = 29) ∧
      q.Prime ∧ (q + 8).Prime ∧ (2 * q + 9).Prime

/-- Large range `1000 ≤ M < 10000` in the reduced mod-30 prime-triple form. -/
def H2 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → M < 10000 →
    ∃ q : ℕ, M < 2 * q + 9 ∧ (q % 30 = 11 ∨ q % 30 = 29) ∧
      q.Prime ∧ (q + 8).Prime ∧ (2 * q + 9).Prime

/-- Asymptotic regime `10000 ≤ M` in the reduced mod-30 prime-triple form. -/
def H3 : Prop :=
  ∀ M : ℕ, 10000 ≤ M →
    ∃ q : ℕ, M < 2 * q + 9 ∧ (q % 30 = 11 ∨ q % 30 = 29) ∧
      q.Prime ∧ (q + 8).Prime ∧ (2 * q + 9).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a274507.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt31 : M < 31
  · exact ⟨31, base_31, hlt31⟩
  · by_cases hlt1 : M < 1000
    · rcases h1 M (by omega) hlt1 with ⟨q, hMq, _, hq1, hq2, hq3⟩
      exact ⟨2 * q + 9, ⟨hq3, q, hq1, hq2, by omega⟩, hMq⟩
    · by_cases hlt2 : M < 10000
      · rcases h2 M (by omega) hlt2 with ⟨q, hMq, _, hq1, hq2, hq3⟩
        exact ⟨2 * q + 9, ⟨hq3, q, hq1, hq2, by omega⟩, hMq⟩
      · rcases h3 M (by omega) with ⟨q, hMq, _, hq1, hq2, hq3⟩
        exact ⟨2 * q + 9, ⟨hq3, q, hq1, hq2, by omega⟩, hMq⟩

end OMA.R_oeis_a274507_R1
