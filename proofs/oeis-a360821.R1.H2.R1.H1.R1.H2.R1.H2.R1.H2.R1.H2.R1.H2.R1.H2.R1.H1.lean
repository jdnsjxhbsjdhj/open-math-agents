import OMAReductions.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `oeis-a360821.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`:
for every natural number `a` with `1750 < a` and `a ≤ 1900`, there exists `b > a`
such that `b ^ 2 + 1` is prime. The single witness `b = 1910` suffices for all
such `a`, since `1910 ^ 2 + 1 = 3648101` is prime.
-/

private def noDivRange (n : ℕ) : ℕ → ℕ → Bool
  | start, 0 => n % (2 * start + 3) != 0
  | start, d + 1 =>
    noDivRange n start d && noDivRange n (start + 2 ^ d) d

private theorem noDivRange_sound (n start d k : ℕ)
    (h : noDivRange n start d = true)
    (hlo : start ≤ k) (hhi : k < start + 2 ^ d) :
    n % (2 * k + 3) ≠ 0 := by
  induction d generalizing start with
  | zero =>
    have hk : k = start := by omega
    subst hk
    simpa [noDivRange] using h
  | succ d ih =>
    simp only [noDivRange, Bool.and_eq_true] at h
    rcases lt_or_ge k (start + 2 ^ d) with hlt | hge
    · exact ih start h.1 hlo hlt
    · exact ih (start + 2 ^ d) h.2 hge (by rw [pow_succ] at hhi; omega)

private theorem noDiv_3648101 : noDivRange 3648101 0 10 = true := by
  decide +kernel

private theorem prime_3648101 : Nat.Prime 3648101 := by
  by_contra hnp
  have hmf_prime : Nat.Prime (Nat.minFac 3648101) := Nat.minFac_prime (by decide)
  have hmf_dvd : Nat.minFac 3648101 ∣ 3648101 := Nat.minFac_dvd 3648101
  have hmf_two : 2 ≤ Nat.minFac 3648101 := hmf_prime.two_le
  have hmf_sq : Nat.minFac 3648101 ^ 2 ≤ 3648101 :=
    Nat.minFac_sq_le_self (by decide) hnp
  have hmf_le : Nat.minFac 3648101 ≤ 1910 := by nlinarith
  have hmf_odd : Nat.minFac 3648101 % 2 = 1 := by
    by_contra heven
    have h2 : 2 ∣ Nat.minFac 3648101 := by omega
    have h2n : 2 ∣ 3648101 := dvd_trans h2 hmf_dvd
    omega
  set k := (Nat.minFac 3648101 - 3) / 2
  have hk_eq : Nat.minFac 3648101 = 2 * k + 3 := by omega
  have hnd : 3648101 % (2 * k + 3) ≠ 0 :=
    noDivRange_sound 3648101 0 10 k noDiv_3648101 (Nat.zero_le k) (by omega)
  rw [← hk_eq] at hnd
  exact hnd (Nat.dvd_iff_mod_eq_zero.mp hmf_dvd)

theorem OMA.solution :
    OMA.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a _ hle
  refine ⟨1910, by omega, ?_⟩
  exact prime_3648101
