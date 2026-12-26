import OMAReductions.R_Dickson_infinite_cousin_primes_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of Dickson.infinite_cousin_primes.R1.H2.R1.H1.R1.H2.R1 at L = 1690.
  For every 1685 < L ≤ 1690, X = 1690 ≥ L has k = 1691 ∈ Ioc 1690 3380 with
  6 * 1691 + 1 = 10147 = 73 * 139 and 6 * 1691 + 5 = 10151, which is prime.
  The leftover is every L > 1690.
-/

namespace OMA.R_Dickson_infinite_cousin_primes_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset

private lemma minFac_10147 : (10147 : ℕ).minFac = 73 := by
  have hdvd : (73 : ℕ) ∣ 10147 := by norm_num
  have hle : (10147 : ℕ).minFac ≤ 73 := Nat.minFac_le_of_dvd (by norm_num) hdvd
  have hp : Nat.Prime (10147 : ℕ).minFac := Nat.minFac_prime (by norm_num)
  have hmd : (10147 : ℕ).minFac ∣ 10147 := Nat.minFac_dvd 10147
  have hge : 73 ≤ (10147 : ℕ).minFac := by
    by_contra hlt
    have hlt' : (10147 : ℕ).minFac < 73 := by omega
    have h2 : 2 ≤ (10147 : ℕ).minFac := hp.two_le
    let m := (10147 : ℕ).minFac
    have hm : m = (10147 : ℕ).minFac := rfl
    have hmlo : 2 ≤ m := h2
    have hmhi : m < 73 := hlt'
    have hmod : 10147 % m = 0 := Nat.dvd_iff_mod_eq_zero.mp (hm ▸ hmd)
    interval_cases m <;> omega
  omega

private lemma minFac_10151 : (10151 : ℕ).minFac = 10151 :=
  (by norm_num : Nat.Prime 10151).minFac_eq

def H1 : Prop :=
  ∀ L : ℕ, 1685 < L → L ≤ 1690 → ∃ X : ℕ, L ≤ X ∧
    ((Ioc X (2 * X)).filter fun k =>
      6 * k + 1 < (6 * k + 1).minFac ^ 3 ∧ 6 * k + 5 < (6 * k + 5).minFac ^ 3).Nonempty

def H2 : Prop :=
  ∀ L : ℕ, 1690 < L → ∃ X : ℕ, L ≤ X ∧
    ((Ioc X (2 * X)).filter fun k =>
      6 * k + 1 < (6 * k + 1).minFac ^ 3 ∧ 6 * k + 5 < (6 * k + 5).minFac ^ 3).Nonempty

theorem H1_holds : H1 := by
  intro L hlo hhi
  refine ⟨1690, by omega, 1691, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩⟩
  · have h1 : 6 * 1691 + 1 = 10147 := by norm_num
    have hm : (10147 : ℕ).minFac = 73 := minFac_10147
    rw [h1, hm]
    norm_num
  · have h2 : 6 * 1691 + 5 = 10151 := by norm_num
    have hm : (10151 : ℕ).minFac = 10151 := minFac_10151
    rw [h2, hm]
    norm_num

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 L hlo
  by_cases hle : L ≤ 1690
  · exact h1 L hlo hle
  · exact h2 L (by omega)

end OMA.R_Dickson_infinite_cousin_primes_R1_H2_R1_H1_R1_H2_R1_H2_R1
