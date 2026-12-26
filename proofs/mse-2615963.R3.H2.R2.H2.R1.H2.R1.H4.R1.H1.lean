import OMAReductions.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset
open OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H4_R1

namespace OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H4_R1_H1
private theorem prod_dvd_quotient {t : Finset ℕ} {n p q : ℕ}
    (prod_eq : ∏ a ∈ t, a = n) (prime : ∀ a ∈ t, a.Prime)
    (hp : p ∈ t) (hq : q ∈ t) (hne : p ≠ q) : p ∣ n / q := by
  have mul_eq := prod_erase_mul t id hq
  change (∏ a ∈ t.erase q, a) * q = ∏ a ∈ t, a at mul_eq
  rw [prod_eq] at mul_eq
  rw [← mul_eq, Nat.mul_div_cancel _ (prime q hq).pos]
  exact dvd_prod_of_mem id (mem_erase.mpr ⟨hne, hp⟩)

private theorem signed_sum_dvd {t : Finset ℕ} {n : ℕ} (e : ℕ → ℤ)
    (prod_eq : ∏ a ∈ t, a = n) (prime : ∀ a ∈ t, a.Prime)
    (local_sign : ∀ p ∈ t, Int.ModEq p (e p * (n / p : ℕ)) 1) :
    (n : ℤ) ∣ (∑ p ∈ t, e p * (n / p : ℕ)) - 1 := by
  have cast_prod : (∏ p ∈ t, (p : ℤ)) = (n : ℤ) := by
    rw [← Nat.cast_prod, prod_eq]
  rw [← cast_prod]
  apply Finset.prod_dvd_of_coprime (s := fun p : ℕ => (p : ℤ))
  · intro p hp q hq hne
    exact (Nat.coprime_primes (prime p hp) (prime q hq)).mpr hne |>.isCoprime
  · intro p hp
    apply Int.modEq_iff_dvd.mp
    apply Int.ModEq.symm
    exact (Int.sum_modEq_single
      (fun h => (h hp).elim)
      (fun q hq hne => Int.modEq_zero_iff_dvd.mpr
        ((Int.natCast_dvd_natCast.mpr (prod_dvd_quotient prod_eq prime hp hq hne.symm)).mul_left _))).trans
        (local_sign p hp)

private theorem signed_sum_eq_one {t : Finset ℕ} {n : ℕ} (e : ℕ → ℤ)
    (prod_eq : ∏ a ∈ t, a = n) (prime : ∀ a ∈ t, a.Prime)
    (local_sign : ∀ p ∈ t, Int.ModEq p (e p * (n / p : ℕ)) 1)
    (small : (∑ p ∈ t, (n / p : ℕ) : ℤ) + 1 < n)
    (sign : ∀ p ∈ t, e p = 1 ∨ e p = -1) :
    ∑ p ∈ t, e p * (n / p : ℕ) = 1 := by
  let total : ℤ := ∑ p ∈ t, e p * (n / p : ℕ)
  have abs_le : |total| ≤ ∑ p ∈ t, ((n / p : ℕ) : ℤ) := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => by
      rcases sign p hp with h | h <;> simp only [h, one_mul, neg_mul, abs_neg, abs_of_nonneg (Int.natCast_nonneg (n / p)), le_refl])
  have abs_small : |total - 1| < n := by
    linarith [abs_sub total (1 : ℤ), abs_one (α := ℤ)]
  by_contra ne
  exact (not_le_of_gt abs_small) (by
    obtain ⟨k, hk⟩ := signed_sum_dvd e prod_eq prime local_sign
    change total - 1 = (n : ℤ) * k at hk
    have kn : k ≠ 0 := by
      intro kz
      apply ne
      change total = 1
      rw [kz, mul_zero] at hk
      omega
    rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
    simpa using mul_le_mul_of_nonneg_left (Int.one_le_abs kn) (Int.natCast_nonneg n))

private theorem count_odd {t : Finset ℕ} {n : ℕ} {e : ℕ → ℤ}
    (divides : ∀ p ∈ t, p ∣ n) (odd : Odd n)
    (sign : ∀ p ∈ t, e p = 1 ∨ e p = -1)
    (eqn : ∑ p ∈ t, e p * (n / p : ℕ) = 1) : t.card % 2 = 1 := by
  have local_mod : ∀ p ∈ t, Int.ModEq 2 (e p * (n / p : ℕ)) 1 := by
    intro p hp
    have mult := Nat.div_mul_cancel (divides p hp)
    have ho : Odd (n / p) := Nat.Odd.of_mul_left (mult ▸ odd)
    have hmod := Nat.odd_iff.mp ho
    have z : ((n / p : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast hmod
    rcases sign p hp with h | h <;> rw [h] <;> simp only [one_mul, neg_mul, Int.ModEq]
    · omega
    · omega
  have summ := Int.ModEq.sum local_mod
  rw [eqn] at summ
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at summ
  change (1 : ℤ) % 2 = (t.card : ℤ) % 2 at summ
  exact_mod_cast summ.symm

private theorem small_quotients {t : Finset ℕ} {n : ℕ}
    (divides : ∀ p ∈ t, p ∣ n) (prime : ∀ p ∈ t, p.Prime)
    (lower : ∀ p ∈ t, 5 ≤ p) (hn : 50 ≤ n) (size : t.card ≤ 9) :
    (∑ p ∈ t, ((n / p : ℕ) : ℤ)) + 1 < (n : ℤ) := by
  have term : ∀ p ∈ t, 385 * ((n / p : ℕ) : ℤ) ≤
      35 * (n : ℤ) + (if p = 5 then 42 * (n : ℤ) else 0) +
        (if p = 7 then 20 * (n : ℤ) else 0) := by
    intro p hp
    have hq := Nat.div_mul_cancel (divides p hp)
    have bound (m : ℕ) (hm : m ≤ p) : (m : ℤ) * (n / p : ℕ) ≤ n := by
      have h := Nat.mul_le_mul_left (n / p) hm
      rw [hq] at h
      exact_mod_cast (mul_comm (n / p) m ▸ h)
    by_cases h5 : p = 5
    · simp only [h5, if_true, show (5 : ℕ) ≠ 7 by decide, if_false]
      have bb := bound 5 (lower p hp)
      rw [h5] at bb
      norm_num [Int.natCast_ediv] at bb
      omega
    by_cases h7 : p = 7
    · simp [h7]
      have bb := bound 7 (by omega)
      rw [h7] at bb
      norm_num [Int.natCast_ediv] at bb
      linarith only [bb]
    have p11 : 11 ≤ p := by
      by_contra h
      have hu : p ≤ 10 := by omega
      have pp := prime p hp
      have pl := lower p hp
      interval_cases p <;> norm_num at pp <;> omega
    simp [h5, h7]
    have bb := bound 11 p11
    norm_num [Int.natCast_ediv] at bb
    linarith only [bb]
  have sum := Finset.sum_le_sum term
  rw [← Finset.mul_sum] at sum
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_eq'] at sum
  have c : (t.card : ℤ) ≤ 9 := by exact_mod_cast size
  have nz : (50 : ℤ) ≤ n := by exact_mod_cast hn
  have cnt := mul_le_mul_of_nonneg_right c (show 0 ≤ 35 * (n : ℤ) by positivity)
  split at sum <;> split at sum <;> linarith


private theorem count_mod_four {t : Finset ℕ} {n : ℕ} {e : ℕ → ℤ}
    (divides : ∀ p ∈ t, p ∣ n)
    (lower : ∀ p ∈ t, 5 ≤ p)
    (period : ∀ p ∈ t, (e p = 1 ∧ p - 1 ∣ n - 1) ∨ (e p = -1 ∧ p + 1 ∣ n - 1))
    (eqn : ∑ p ∈ t, e p * (n / p : ℕ) = 1) (hn : n % 4 = 3) :
    t.card % 4 = 1 := by
  have local_mod : ∀ p ∈ t, Int.ModEq 4 (e p * (n / p : ℕ)) 1 := by
    intro p hp
    have mult := Nat.div_mul_cancel (divides p hp)
    have prm := lower p hp
    have oddn : Odd n := Nat.odd_iff.mpr (by omega)
    have oddp := Nat.odd_iff.mp (Nat.Odd.of_mul_right (mult ▸ oddn))
    have mp := congrArg (· % 4) mult
    rw [Nat.mul_mod, hn] at mp
    rcases period p hp with ⟨he, per⟩ | ⟨he, per⟩
    · have pr : p % 4 = 3 := by
        by_contra h
        have four : 4 ∣ p - 1 := by omega
        have := four.trans per
        omega
      rw [pr] at mp
      have qr : (n / p) % 4 = 1 := by omega
      rw [he, one_mul]
      change ((n / p : ℕ) : ℤ) % 4 = 1
      exact_mod_cast qr
    · have pr : p % 4 = 1 := by
        by_contra h
        have four : 4 ∣ p + 1 := by omega
        have := four.trans per
        omega
      rw [pr] at mp
      have qr : (n / p) % 4 = 3 := by omega
      have qz : ((n / p : ℕ) : ℤ) % 4 = 3 := by exact_mod_cast qr
      rw [he, neg_mul, one_mul]
      change (-((n / p : ℕ) : ℤ)) % 4 = 1
      omega
  have summ := Int.ModEq.sum local_mod
  rw [eqn] at summ
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at summ
  change (1 : ℤ) % 4 = (t.card : ℤ) % 4 at summ
  exact_mod_cast summ.symm

theorem certificate : H1 := by
  intro t n e hprod hpr hn odd hcard local_conditions
  have prime : ∀ p ∈ t, p.Prime := fun p hp => (hpr p hp).1
  have lower : ∀ p ∈ t, 5 ≤ p := fun p hp => (hpr p hp).2
  have divides : ∀ p ∈ t, p ∣ n := by
    intro p hp
    rw [← hprod]
    exact dvd_prod_of_mem id hp
  have signs : ∀ p ∈ t, e p = 1 ∨ e p = -1 :=
    fun p hp => (local_conditions p hp).imp And.left And.left
  have period : ∀ p ∈ t, (e p = 1 ∧ p - 1 ∣ n - 1) ∨ (e p = -1 ∧ p + 1 ∣ n - 1) :=
    fun p hp => (local_conditions p hp).imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  have mods : ∀ p ∈ t, Int.ModEq p (e p * (n / p : ℕ)) 1 := by
    intro p hp
    rcases local_conditions p hp with ⟨he, _, h⟩ | ⟨he, _, h⟩
    · simpa only [he, one_mul] using h
    · simpa only [he, neg_mul, one_mul, neg_neg] using h.neg
  have eqn := signed_sum_eq_one e hprod prime mods (small_quotients divides prime lower hn hcard) signs
  exact ⟨eqn, count_odd divides odd signs eqn, count_mod_four divides lower period eqn⟩

end OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H4_R1_H1.certificate
