import OMAReductions.R_oeis_a070931_R1_H1_R2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Complete proof of `oeis-a070931.R1.H1.R2.H2`

Proves `OMA.R_oeis_a070931_R1_H1_R2.H2` directly by an elementary modulo 4 contradiction:
for any odd `u ≥ 11`, the factor `q = (u - 1)^2 + 3` divides `u^3 + 8 = (u + 2) * ((u - 1)^2 + 3)`
and satisfies `q ≡ 3 (mod 4)`. Every natural number congruent to `3 (mod 4)` has a prime divisor
`p ≡ 3 (mod 4)`, contradicting the hypothesis that every prime divisor `p ∣ u^3 + 8` satisfies
`p = 2 ∨ p % 4 = 1`.
-/

private lemma exists_prime_dvd_mod4_eq_three :
    ∀ n : ℕ, n % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hmod
    have hne1 : n ≠ 1 := by omega
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · rw [h2] at hpdvd; omega
      · exact hodd
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp4 with h1 | h3
    · obtain ⟨k, hk⟩ := hpdvd
      have hk_lt : k < n := by
        have hp_ge2 : 2 ≤ p := hp.two_le
        have hk_pos : 0 < k := by
          by_contra! h0
          rw [Nat.eq_zero_of_le_zero h0, mul_zero] at hk
          omega
        nlinarith
      have hk_mod : k % 4 = 3 := by
        rw [hk, Nat.mul_mod, h1] at hmod
        omega
      obtain ⟨r, hrp, hrk, hrmod⟩ := ih k hk_lt hk_mod
      exact ⟨r, hrp, hrk.trans ⟨p, by rw [hk, mul_comm]⟩, hrmod⟩
    · exact ⟨p, hp, hpdvd, h3⟩

theorem OMA.solution : OMA.R_oeis_a070931_R1_H1_R2.H2 := by
  intro u _z hu hodd hres _heq
  let q := (u - 1) ^ 2 + 3
  have hq_dvd : q ∣ u ^ 3 + 8 := by
    refine ⟨u + 2, ?_⟩
    dsimp only [q]
    have hle : 1 ≤ u := by omega
    zify [hle]
    ring
  have hq_mod : q % 4 = 3 := by
    dsimp [q]
    have heven : (u - 1) % 2 = 0 := by omega
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero heven
    rw [ht]
    have hsq : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    rw [hsq]
    omega
  obtain ⟨p, hp, hpq, hp_mod⟩ := exists_prime_dvd_mod4_eq_three q hq_mod
  have hbad := (hres p hp (hpq.trans hq_dvd)).1
  omega
