import OMAReductions.R_oeis_a292794_R1_H2_R1
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Reduction oeis-a292794.R1.H2.R1.H2.R1 of step oeis-a292794.R1.H2.R1.H2
-- Credit: @albertpotter2300

namespace OMA.R_oeis_a292794_R1_H2_R1_H2_R1

open OMA.S_oeis_a292794

/-- Doubling identity: `F_{2p} = F_p * (2 * F_{p-1} + F_p)` for `p ≥ 1`. -/
private lemma fib_two_mul {p : ℕ} (hp : 1 ≤ p) :
    Nat.fib (2 * p) = Nat.fib p * (2 * Nat.fib (p - 1) + Nat.fib p) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have h1 : 2 * (m + 1) = (m + 1) + m + 1 := by omega
  rw [h1, Nat.fib_add, Nat.add_sub_cancel, Nat.fib_add_two]
  ring

/-- Cassini identity for odd `p`: `F_{p-1}^2 + F_{p-1} * F_p + 1 = F_p^2`. -/
private lemma fib_cassini_odd {p : ℕ} (hodd : p % 2 = 1) :
    Nat.fib (p - 1) ^ 2 + Nat.fib (p - 1) * Nat.fib p + 1 = Nat.fib p ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hsub : 2 * (k + 1) + 1 - 1 = 2 * k + 2 := by omega
    have hsub0 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub]
    rw [hsub0] at ih
    have h1 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
    have h2 : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.fib_add_two]
    rw [h2, h1]
    nlinarith [ih (by omega)]

/-- `F_{2p - 1} = F_{p - 1} ^ 2 + F_p ^ 2` for `p ≥ 1`. -/
private lemma fib_two_mul_sub_one_eq_sum_sq {p : ℕ} (hp : 1 ≤ p) :
    Nat.fib (2 * p - 1) = Nat.fib (p - 1) ^ 2 + Nat.fib p ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have h1 : 2 * (m + 1) - 1 = m + m + 1 := by omega
  rw [h1, Nat.fib_add, Nat.add_sub_cancel]
  ring

/-- For odd `p`, `F_{2p - 1} = F_{p - 1} * (2 * F_{p - 1} + F_p) + 1`. -/
private lemma fib_two_mul_sub_one_eq_mul_luc_add_one {p : ℕ} (hodd : p % 2 = 1) :
    Nat.fib (2 * p - 1) = Nat.fib (p - 1) * (2 * Nat.fib (p - 1) + Nat.fib p) + 1 := by
  have hsq := fib_two_mul_sub_one_eq_sum_sq (by omega : 1 ≤ p)
  have hcas := fib_cassini_odd hodd
  nlinarith

/-- For odd `p`, `F_p ∣ F_{2p - 1} + 1`. -/
private lemma fib_dvd_fib_two_mul_sub_one_add_one {p : ℕ} (hodd : p % 2 = 1) :
    Nat.fib p ∣ Nat.fib (2 * p - 1) + 1 := by
  have hsq := fib_two_mul_sub_one_eq_sum_sq (by omega : 1 ≤ p)
  have hcas := fib_cassini_odd hodd
  have hle : Nat.fib (p - 1) ≤ 2 * Nat.fib p := by
    have : Nat.fib (p - 1) ≤ Nat.fib p := Nat.fib_mono (by omega)
    omega
  refine ⟨2 * Nat.fib p - Nat.fib (p - 1), ?_⟩
  have hmul : Nat.fib p * (2 * Nat.fib p - Nat.fib (p - 1)) + Nat.fib p * Nat.fib (p - 1) =
      2 * Nat.fib p ^ 2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    ring
  nlinarith

/-- Parity periodicity of Fibonacci numbers: `F_{k + 3} % 2 = F_k % 2`. -/
private lemma fib_add_three_mod_two (k : ℕ) : Nat.fib (k + 3) % 2 = Nat.fib k % 2 := by
  have h1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  omega

/-- If `¬ 3 ∣ n`, then `F_n % 2 = 1`. -/
private lemma fib_mod_two_eq_one_of_not_dvd_three {n : ℕ} (h3 : ¬ 3 ∣ n) :
    Nat.fib n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 3
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> decide
    · have h3' : ¬ 3 ∣ (n - 3) := by omega
      have hrec := ih (n - 3) (by omega) h3'
      have hper := fib_add_three_mod_two (n - 3)
      have heq : n - 3 + 3 = n := by omega
      rw [heq] at hper
      omega

/-- Consecutive Fibonacci numbers are coprime. -/
private lemma fib_coprime_pred (p : ℕ) (hp : 1 ≤ p) : Nat.Coprime (Nat.fib p) (Nat.fib (p - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact (Nat.fib_coprime_fib_succ m).symm

/-- For prime `p ≥ 5`, `F_p` and `L_p = 2 * F_{p - 1} + F_p` are coprime. -/
private lemma coprime_fib_luc {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.Coprime (Nat.fib p) (2 * Nat.fib (p - 1) + Nat.fib p) := by
  have hnot3 : ¬ 3 ∣ p := by
    intro h3
    rcases (Nat.dvd_prime hp).mp h3 with h1 | h3p <;> omega
  have hodd : Nat.fib p % 2 = 1 := fib_mod_two_eq_one_of_not_dvd_three hnot3
  have hcop2 : Nat.Coprime (Nat.fib p) 2 := by
    rw [Nat.coprime_comm]
    exact Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr (by omega)
  have hcop_pred : Nat.Coprime (Nat.fib p) (Nat.fib (p - 1)) := fib_coprime_pred p (by omega)
  have hcop_mul : Nat.Coprime (Nat.fib p) (2 * Nat.fib (p - 1)) := hcop2.mul_right hcop_pred
  rw [Nat.Coprime, Nat.gcd_add_self_right]
  exact hcop_mul

/-- Exact CRT + Cassini reduction of `fibLcm n ≡ F_{2p-1} [MOD F_{2p}]`. -/
private lemma fibLcm_modEq_iff {n p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    fibLcm n ≡ Nat.fib (2 * p - 1) [MOD Nat.fib (2 * p)] ↔
    (Nat.fib p ∣ fibLcm n + 1 ∧ fibLcm n ≡ 1 [MOD (2 * Nat.fib (p - 1) + Nat.fib p)]) := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h <;> omega
  rw [fib_two_mul (by omega : 1 ≤ p)]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (coprime_fib_luc hp hp5)]
  constructor
  · rintro ⟨hF, hL⟩
    constructor
    · have hadd : fibLcm n + 1 ≡ Nat.fib (2 * p - 1) + 1 [MOD Nat.fib p] := hF.add_right 1
      have hzero : Nat.fib (2 * p - 1) + 1 ≡ 0 [MOD Nat.fib p] :=
        Nat.modEq_zero_iff_dvd.mpr (fib_dvd_fib_two_mul_sub_one_add_one hodd)
      exact Nat.modEq_zero_iff_dvd.mp (hadd.trans hzero)
    · have hL1 : Nat.fib (2 * p - 1) ≡ 1 [MOD (2 * Nat.fib (p - 1) + Nat.fib p)] := by
        rw [fib_two_mul_sub_one_eq_mul_luc_add_one hodd, Nat.ModEq, Nat.mul_add_mod_self_right]
      exact hL.trans hL1
  · rintro ⟨hdvd, hL1⟩
    constructor
    · have h1 : fibLcm n + 1 ≡ Nat.fib (2 * p - 1) + 1 [MOD Nat.fib p] :=
        (Nat.modEq_zero_iff_dvd.mpr hdvd).trans
          (Nat.modEq_zero_iff_dvd.mpr (fib_dvd_fib_two_mul_sub_one_add_one hodd)).symm
      exact Nat.ModEq.add_right_cancel' 1 h1
    · have hL1' : Nat.fib (2 * p - 1) ≡ 1 [MOD (2 * Nat.fib (p - 1) + Nat.fib p)] := by
        rw [fib_two_mul_sub_one_eq_mul_luc_add_one hodd, Nat.ModEq, Nat.mul_add_mod_self_right]
      exact hL1.trans hL1'.symm

/-- CRT-reduced prime case `p ≡ 1 (mod 4)`: refuting `F_p ∣ fibLcm n + 1` and `fibLcm n ≡ 1 [MOD L_p]`
simultaneously. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ p : ℕ, p.Prime → p % 4 = 1 →
    n < p → 2 * p ≤ n * n → Nat.fib (2 * p) ≤ fibLcm n →
    ¬ (Nat.fib p ∣ fibLcm n + 1 ∧ fibLcm n ≡ 1 [MOD (2 * Nat.fib (p - 1) + Nat.fib p)])

/-- CRT-reduced prime case `p ≡ 3 (mod 4)`: refuting `F_p ∣ fibLcm n + 1` and `fibLcm n ≡ 1 [MOD L_p]`
simultaneously. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ p : ℕ, p.Prime → p % 4 = 3 →
    n < p → 2 * p ≤ n * n → Nat.fib (2 * p) ≤ fibLcm n →
    ¬ (Nat.fib p ∣ fibLcm n + 1 ∧ fibLcm n ≡ 1 [MOD (2 * Nat.fib (p - 1) + Nat.fib p)])

theorem main : H1 → H2 → OMA.R_oeis_a292794_R1_H2_R1.H2 := by
  intro h1 h2 n hn p hp hnp h2p hle hcong
  have hp5 : 5 ≤ p := by omega
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h <;> omega
  have hcrt := (fibLcm_modEq_iff hp hp5).mp hcong
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with hm1 | hm3
  · exact h1 n hn p hp hm1 hnp h2p hle hcrt
  · exact h2 n hn p hp hm3 hnp h2p hle hcrt

end OMA.R_oeis_a292794_R1_H2_R1_H2_R1
