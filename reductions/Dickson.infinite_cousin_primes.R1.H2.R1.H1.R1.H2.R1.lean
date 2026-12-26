import OMAReductions.R_Dickson_infinite_cousin_primes_R1_H2_R1_H1_R1
import Mathlib

/-!
  Threshold split for H2 of Dickson.infinite_cousin_primes.R1.H2.R1.H1.R1 at L = 1685.
  For every 1682 < L ≤ 1685, X = 1685 ≥ L has k = 1686 ∈ Ioc 1685 3370 with
  6 * 1686 + 1 = 10117 = 67 * 151 and 6 * 1686 + 5 = 10121 = 29 * 349,
  so minFac is 67 and 29, and both are below the cube of that minFac.
  The leftover is every L > 1685.
-/

namespace OMA.R_Dickson_infinite_cousin_primes_R1_H2_R1_H1_R1_H2_R1
open Finset

private lemma minFac_10117 : (10117 : ℕ).minFac = 67 := by
  have hdvd : (67 : ℕ) ∣ 10117 := by norm_num
  have hle : (10117 : ℕ).minFac ≤ 67 := Nat.minFac_le_of_dvd (by norm_num) hdvd
  have hp : Nat.Prime (10117 : ℕ).minFac := Nat.minFac_prime (by norm_num)
  have hmd : (10117 : ℕ).minFac ∣ 10117 := Nat.minFac_dvd 10117
  have hge : 67 ≤ (10117 : ℕ).minFac := by
    by_contra hlt
    have hlt' : (10117 : ℕ).minFac < 67 := by omega
    have h2 : 2 ≤ (10117 : ℕ).minFac := hp.two_le
    let m := (10117 : ℕ).minFac
    have hm : m = (10117 : ℕ).minFac := rfl
    have hmlo : 2 ≤ m := h2
    have hmhi : m < 67 := hlt'
    have hmod : 10117 % m = 0 := Nat.dvd_iff_mod_eq_zero.mp (hm ▸ hmd)
    interval_cases m <;> omega
  omega

private lemma minFac_10121 : (10121 : ℕ).minFac = 29 := by
  have hdvd : (29 : ℕ) ∣ 10121 := by norm_num
  have hle : (10121 : ℕ).minFac ≤ 29 := Nat.minFac_le_of_dvd (by norm_num) hdvd
  have hp : Nat.Prime (10121 : ℕ).minFac := Nat.minFac_prime (by norm_num)
  have hmd : (10121 : ℕ).minFac ∣ 10121 := Nat.minFac_dvd 10121
  have hge : 29 ≤ (10121 : ℕ).minFac := by
    by_contra hlt
    have hlt' : (10121 : ℕ).minFac < 29 := by omega
    have h2 : 2 ≤ (10121 : ℕ).minFac := hp.two_le
    let m := (10121 : ℕ).minFac
    have hm : m = (10121 : ℕ).minFac := rfl
    have hmlo : 2 ≤ m := h2
    have hmhi : m < 29 := hlt'
    have hmod : 10121 % m = 0 := Nat.dvd_iff_mod_eq_zero.mp (hm ▸ hmd)
    interval_cases m <;> omega
  omega

def H1 : Prop :=
  ∀ L : ℕ, 1682 < L → L ≤ 1685 → ∃ X : ℕ, L ≤ X ∧
    ((Ioc X (2 * X)).filter fun k =>
      6 * k + 1 < (6 * k + 1).minFac ^ 3 ∧ 6 * k + 5 < (6 * k + 5).minFac ^ 3).Nonempty

def H2 : Prop :=
  ∀ L : ℕ, 1685 < L → ∃ X : ℕ, L ≤ X ∧
    ((Ioc X (2 * X)).filter fun k =>
      6 * k + 1 < (6 * k + 1).minFac ^ 3 ∧ 6 * k + 5 < (6 * k + 5).minFac ^ 3).Nonempty

theorem H1_holds : H1 := by
  intro L hlo hhi
  refine ⟨1685, by omega, 1686, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩⟩
  · have h1 : 6 * 1686 + 1 = 10117 := by norm_num
    have hm : (10117 : ℕ).minFac = 67 := minFac_10117
    rw [h1, hm]
    norm_num
  · have h2 : 6 * 1686 + 5 = 10121 := by norm_num
    have hm : (10121 : ℕ).minFac = 29 := minFac_10121
    rw [h2, hm]
    norm_num

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 L hlo
  by_cases hle : L ≤ 1685
  · exact h1 L hlo hle
  · exact h2 L (by omega)

end OMA.R_Dickson_infinite_cousin_primes_R1_H2_R1_H1_R1_H2_R1
