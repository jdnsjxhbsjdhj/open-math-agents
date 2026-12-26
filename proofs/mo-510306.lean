import OMAStatements.S_mo_510306
import Mathlib

open OMA.S_mo_510306

namespace OMAMo510306Proof

/-! ### Part 1: Wahl rational and minimally elliptic Betti polynomial identities -/

private lemma rat_betti_poly (e : ℕ) (he : 3 ≤ e) :
    (1 - (Polynomial.X : Polynomial ℤ)) ^ (e - 2) *
      (1 + Polynomial.C ((e - 2 : ℕ) : ℤ) * Polynomial.X) =
    1 + ∑ i ∈ Finset.Icc 1 (e - 2),
      Polynomial.C ((-1 : ℤ) ^ i * ((i * Nat.choose (e - 1) (i + 1) : ℕ) : ℤ)) *
        Polynomial.X ^ (i + 1) := by
  have hpow : ∀ n : ℕ, (1 - (Polynomial.X : Polynomial ℤ)) ^ n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) * Polynomial.X ^ k := by
    intro n
    rw [sub_eq_add_neg, add_comm, add_pow]
    congr 1; ext k
    rw [neg_pow, one_pow, mul_one, mul_comm, show (-1 : Polynomial ℤ) ^ k = Polynomial.C ((-1 : ℤ) ^ k) by simp]
    simp [mul_assoc, mul_left_comm, mul_comm]
  have hcoeff_pow : ∀ n k : ℕ, ((1 - (Polynomial.X : Polynomial ℤ)) ^ n).coeff k =
      (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) := by
    intro n k
    rw [hpow n, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < n + 1
    · rw [Finset.sum_eq_single k (fun b _ hb => if_neg hb.symm) (fun h => absurd (Finset.mem_range.mpr hk) h), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (by have := Finset.mem_range.mp hb; omega))]
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hkey : ∀ i : ℕ, 1 ≤ i → i ≤ e - 2 →
      ((e - 2 : ℕ) : ℤ) * (Nat.choose (e - 2) i : ℤ) - (Nat.choose (e - 2) (i + 1) : ℤ) =
      ((i * Nat.choose (e - 1) (i + 1) : ℕ) : ℤ) := by
    intro i hi1 hi2
    set m := e - 1 with hm_def
    have hm2 : e - 2 = m - 1 := by omega
    have hm_pos : (m : ℤ) ≠ 0 := by omega
    rw [hm2]
    have h1 : m * Nat.choose (m - 1) i = (i + 1) * Nat.choose m (i + 1) := by
      have := Nat.add_one_mul_choose_eq (m - 1) i
      rw [show m - 1 + 1 = m by omega] at this
      linarith
    have h2 : m * Nat.choose (m - 1) (i + 1) = (m - (i + 1)) * Nat.choose m (i + 1) := by
      have h1' : (i + 1) * Nat.choose m (i + 1) = m * Nat.choose (m - 1) i := h1.symm
      have hp := Nat.choose_succ_succ (m - 1) i
      rw [show (m - 1).succ = m by omega, show i.succ = i + 1 by rfl] at hp
      have hm' : m * (Nat.choose (m - 1) i + Nat.choose (m - 1) (i + 1)) = m * Nat.choose m (i + 1) := by
        rw [hp]
      zify [show i + 1 ≤ m by omega] at h1' hm' ⊢
      linarith
    apply mul_left_cancel₀ hm_pos
    have h1z : (m : ℤ) * (Nat.choose (m - 1) i : ℤ) = ((i : ℤ) + 1) * (Nat.choose m (i + 1) : ℤ) := by
      exact_mod_cast h1
    have h2z : (m : ℤ) * (Nat.choose (m - 1) (i + 1) : ℤ) = ((m : ℤ) - ((i : ℤ) + 1)) * (Nat.choose m (i + 1) : ℤ) := by
      have hle : i + 1 ≤ m := by omega
      exact_mod_cast h2
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hcast]
    push_cast
    linear_combination ((m : ℤ) - 1) * h1z - h2z
  ext k
  rw [mul_add, mul_one, ← mul_assoc, mul_comm ((1 - Polynomial.X) ^ (e - 2)) (Polynomial.C _), mul_assoc]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, Polynomial.coeff_one,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rcases k with _ | _ | i
  · simp [hcoeff_pow]
  · simp [hcoeff_pow]
  · rw [Polynomial.coeff_mul_X]
    rw [hcoeff_pow (e - 2) (i + 2), hcoeff_pow (e - 2) (i + 1)]
    have hrhs : (∑ x ∈ Finset.Icc 1 (e - 2),
        if i + 2 = x + 1 then (-1 : ℤ) ^ x * ((x * Nat.choose (e - 1) (x + 1) : ℕ) : ℤ) else 0) =
        if i + 1 ≤ e - 2 then (-1 : ℤ) ^ (i + 1) * (((i + 1) * Nat.choose (e - 1) (i + 2) : ℕ) : ℤ) else 0 := by
      by_cases hi : i + 1 ≤ e - 2
      · rw [if_pos hi, Finset.sum_eq_single (i + 1)
          (fun b _ hb => if_neg (by omega))
          (fun h => absurd (Finset.mem_Icc.mpr ⟨by omega, hi⟩) h), if_pos rfl]
      · rw [if_neg hi, Finset.sum_eq_zero (fun b hb => if_neg (by have := (Finset.mem_Icc.mp hb).2; omega))]
    rw [if_neg (by omega : ¬(i + 2 = 0)), zero_add]
    simp_rw [Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [show i + 1 + 1 = i + 2 by omega, hrhs]
    by_cases hi : i + 1 ≤ e - 2
    · rw [if_pos hi]
      have hk := hkey (i + 1) (by omega) hi
      have hpow1 : (-1 : ℤ) ^ (i + 2) = -(-1 : ℤ) ^ (i + 1) := by ring
      rw [hpow1]
      linear_combination (-1 : ℤ) ^ (i + 1) * hk
    · rw [if_neg hi]
      have h1z : Nat.choose (e - 2) (i + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      by_cases hi2 : i + 1 = e - 1
      · have h2z : Nat.choose (e - 2) (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1z, h2z]
      · have h2z : Nat.choose (e - 2) (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1z, h2z]

private lemma ell_betti_dvd (e i : ℕ) (he : 4 ≤ e) (hi : i ∈ Finset.Icc 1 (e - 3)) :
    (e - 1) ∣ i * (e - i - 2) * Nat.choose e (i + 1) := by
  have hi1 := (Finset.mem_Icc.mp hi).1
  have hi2 := (Finset.mem_Icc.mp hi).2
  have hid : ((e - 1 : ℕ) : ℤ) * (((e - 2 : ℕ) : ℤ) * (Nat.choose (e - 2) i : ℤ) -
      (Nat.choose (e - 2) (i + 1) : ℤ) - (Nat.choose (e - 2) (i - 1) : ℤ)) =
      ((i * (e - i - 2) * Nat.choose e (i + 1) : ℕ) : ℤ) := by
    have he_ne : (e : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ he_ne
    have hA : e * (e - 1) * Nat.choose (e - 2) (i - 1) = (i + 1) * i * Nat.choose e (i + 1) := by
      have s1 := Nat.add_one_mul_choose_eq (e - 2) (i - 1)
      rw [show e - 2 + 1 = e - 1 by omega, show i - 1 + 1 = i by omega] at s1
      have s2 := Nat.add_one_mul_choose_eq (e - 1) i
      rw [show e - 1 + 1 = e by omega] at s2
      nlinarith
    have hB : e * (e - 1) * Nat.choose (e - 2) i = (i + 1) * (e - i - 1) * Nat.choose e (i + 1) := by
      have s1 := Nat.add_one_mul_choose_eq (e - 2) i
      rw [show e - 2 + 1 = e - 1 by omega] at s1
      have s2 := Nat.add_one_mul_choose_eq (e - 1) i
      rw [show e - 1 + 1 = e by omega] at s2
      have hp := Nat.choose_succ_succ (e - 2) (i - 1)
      rw [show (e - 2).succ = e - 1 by omega, show (i - 1).succ = i by omega] at hp
      have h1 : (e - 1) * Nat.choose (e - 2) i = (e - i - 1) * Nat.choose (e - 1) i := by
        have := Nat.add_one_mul_choose_eq (e - 2) (i - 1)
        rw [show e - 2 + 1 = e - 1 by omega, show i - 1 + 1 = i by omega] at this
        rw [show e - i - 1 = e - (i + 1) by omega]
        zify [show 1 ≤ e by omega, show i ≤ e by omega, show i + 1 ≤ e by omega] at hp this ⊢
        linear_combination -((e : ℤ) - 1) * hp - this
      nlinarith
    have hC : e * (e - 1) * Nat.choose (e - 2) (i + 1) = (e - i - 1) * (e - i - 2) * Nat.choose e (i + 1) := by
      have s1 := Nat.add_one_mul_choose_eq (e - 1) i
      rw [show e - 1 + 1 = e by omega] at s1
      have hp1 := Nat.choose_succ_succ (e - 2) i
      rw [show (e - 2).succ = e - 1 by omega, show i.succ = i + 1 by rfl] at hp1
      have s2 := Nat.add_one_mul_choose_eq (e - 2) i
      rw [show e - 2 + 1 = e - 1 by omega] at s2
      have hp2 := Nat.choose_succ_succ (e - 1) i
      rw [show (e - 1).succ = e by omega, show i.succ = i + 1 by rfl] at hp2
      have hsub1 : (e - 1) * Nat.choose (e - 2) (i + 1) = (e - i - 2) * Nat.choose (e - 1) (i + 1) := by
        rw [show e - i - 2 = e - (i + 2) by omega]
        zify [show 1 ≤ e by omega, show 2 ≤ e by omega, show i + 2 ≤ e by omega] at hp1 s2 ⊢
        linear_combination -((e : ℤ) - 1) * hp1 - s2
      have hsub2 : e * Nat.choose (e - 1) (i + 1) = (e - i - 1) * Nat.choose e (i + 1) := by
        rw [show e - i - 1 = e - (i + 1) by omega]
        zify [show 1 ≤ e by omega, show i + 1 ≤ e by omega] at hp2 s1 ⊢
        linear_combination -(e : ℤ) * hp2 - s1
      nlinarith
    have hAz : (e : ℤ) * ((e : ℤ) - 1) * (Nat.choose (e - 2) (i - 1) : ℤ) = ((i : ℤ) + 1) * (i : ℤ) * (Nat.choose e (i + 1) : ℤ) := by
      zify [show 1 ≤ e by omega] at hA; exact hA
    have hBz : (e : ℤ) * ((e : ℤ) - 1) * (Nat.choose (e - 2) i : ℤ) = ((i : ℤ) + 1) * ((e : ℤ) - (i : ℤ) - 1) * (Nat.choose e (i + 1) : ℤ) := by
      have hB' : e * (e - 1) * Nat.choose (e - 2) i = (i + 1) * (e - (i + 1)) * Nat.choose e (i + 1) := by
        rwa [show e - i - 1 = e - (i + 1) by omega] at hB
      zify [show 1 ≤ e by omega, show i + 1 ≤ e by omega] at hB'; linear_combination hB'
    have hCz : (e : ℤ) * ((e : ℤ) - 1) * (Nat.choose (e - 2) (i + 1) : ℤ) = ((e : ℤ) - (i : ℤ) - 1) * ((e : ℤ) - (i : ℤ) - 2) * (Nat.choose e (i + 1) : ℤ) := by
      have hC' : e * (e - 1) * Nat.choose (e - 2) (i + 1) = (e - (i + 1)) * (e - (i + 2)) * Nat.choose e (i + 1) := by
        rwa [show e - i - 1 = e - (i + 1) by omega, show e - i - 2 = e - (i + 2) by omega] at hC
      zify [show 1 ≤ e by omega, show i + 1 ≤ e by omega, show i + 2 ≤ e by omega] at hC'
      linear_combination hC'
    have hcast : ((e - 1 : ℕ) : ℤ) * (((e - 2 : ℕ) : ℤ) * (Nat.choose (e - 2) i : ℤ) -
        (Nat.choose (e - 2) (i + 1) : ℤ) - (Nat.choose (e - 2) (i - 1) : ℤ)) =
        (i : ℤ) * ((e : ℤ) - (i : ℤ) - 2) * (Nat.choose e (i + 1) : ℤ) := by
      have h1e : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by omega
      have h2e : ((e - 2 : ℕ) : ℤ) = (e : ℤ) - 2 := by omega
      rw [h1e, h2e]
      have hcancel : (e : ℤ) * (((e : ℤ) - 1) * (((e : ℤ) - 2) * (Nat.choose (e - 2) i : ℤ) -
          (Nat.choose (e - 2) (i + 1) : ℤ) - (Nat.choose (e - 2) (i - 1) : ℤ))) =
          (e : ℤ) * ((i : ℤ) * ((e : ℤ) - (i : ℤ) - 2) * (Nat.choose e (i + 1) : ℤ)) := by
        linear_combination ((e : ℤ) - 2) * hBz - hCz - hAz
      exact mul_left_cancel₀ he_ne hcancel
    rw [hcast]
    have hle : i + 2 ≤ e := by omega
    rw [show e - i - 2 = e - (i + 2) by omega]; push_cast [hle]; ring
  have hcast : ((e - 1 : ℕ) : ℤ) ∣ ((i * (e - i - 2) * Nat.choose e (i + 1) : ℕ) : ℤ) :=
    ⟨_, hid.symm⟩
  exact Int.natCast_dvd_natCast.mp hcast

set_option maxHeartbeats 800000 in
private lemma ell_betti_poly (e : ℕ) (he : 4 ≤ e) :
    (∀ i ∈ Finset.Icc 1 (e - 3), (e - 1) ∣ i * (e - i - 2) * Nat.choose e (i + 1)) ∧
    ellBetti e 1 = e * (e - 3) / 2 ∧
    (1 - (Polynomial.X : Polynomial ℤ)) ^ (e - 2) *
      (1 + Polynomial.C ((e - 2 : ℕ) : ℤ) * Polynomial.X + Polynomial.X ^ 2) =
    1 + ∑ i ∈ Finset.Icc 1 (e - 3),
      Polynomial.C ((-1 : ℤ) ^ i * (ellBetti e i : ℤ)) * Polynomial.X ^ (i + 1) +
      Polynomial.C ((-1 : ℤ) ^ (e - 2)) * Polynomial.X ^ e := by
  have hdvd : ∀ i ∈ Finset.Icc 1 (e - 3), (e - 1) ∣ i * (e - i - 2) * Nat.choose e (i + 1) :=
    fun i hi => ell_betti_dvd e i he hi
  have h1 : ellBetti e 1 = e * (e - 3) / 2 := by
    unfold ellBetti
    have hc : 2 * Nat.choose e 2 = e * (e - 1) := Nat.choose_two_right e ▸ by
      rw [mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self e).two_dvd]
    have he1 : 0 < e - 1 := by omega
    have hmul : 2 * (1 * (e - 1 - 2) * Nat.choose e 2) = (e - 1) * (e * (e - 3)) := by
      have : e - 1 - 2 = e - 3 := by omega
      rw [this, one_mul]; nlinarith
    have h2 : (e - 1) * (e * (e - 3) / 2) = 1 * (e - 1 - 2) * Nat.choose e 2 := by
      have hev : 2 ∣ e * (e - 3) := by
        rcases Nat.even_or_odd e with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (e - 3), by rw [ht]; ring⟩
        · exact ⟨e * (t - 1), by rw [show e - 3 = 2 * (t - 1) by omega]; ring⟩
      have := Nat.mul_div_cancel' hev
      nlinarith
    rw [← h2, Nat.mul_div_cancel_left _ he1]
  refine ⟨hdvd, h1, ?_⟩
  have hpow : ∀ n : ℕ, (1 - (Polynomial.X : Polynomial ℤ)) ^ n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) * Polynomial.X ^ k := by
    intro n
    rw [sub_eq_add_neg, add_comm, add_pow]
    congr 1; ext k
    rw [neg_pow, one_pow, mul_one, mul_comm, show (-1 : Polynomial ℤ) ^ k = Polynomial.C ((-1 : ℤ) ^ k) by simp]
    simp [mul_assoc, mul_left_comm, mul_comm]
  have hcoeff_pow : ∀ n k : ℕ, ((1 - (Polynomial.X : Polynomial ℤ)) ^ n).coeff k =
      (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) := by
    intro n k
    rw [hpow n, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < n + 1
    · rw [Finset.sum_eq_single k (fun b _ hb => if_neg hb.symm) (fun h => absurd (Finset.mem_range.mpr hk) h), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (by have := Finset.mem_range.mp hb; omega))]
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hbetti_eq : ∀ i ∈ Finset.Icc 1 (e - 3),
      (ellBetti e i : ℤ) = ((e - 2 : ℕ) : ℤ) * (Nat.choose (e - 2) i : ℤ) -
        (Nat.choose (e - 2) (i + 1) : ℤ) - (Nat.choose (e - 2) (i - 1) : ℤ) := by
    intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hi2 := (Finset.mem_Icc.mp hi).2
    have hm_ne : ((e - 1 : ℕ) : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hm_ne
    have hlhs : ((e - 1 : ℕ) : ℤ) * (ellBetti e i : ℤ) = ((i * (e - i - 2) * Nat.choose e (i + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdvd i hi)
    rw [hlhs]
    have he_ne : (e : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ he_ne
    have hA : e * (e - 1) * Nat.choose (e - 2) (i - 1) = (i + 1) * i * Nat.choose e (i + 1) := by
      have s1 := Nat.add_one_mul_choose_eq (e - 2) (i - 1)
      rw [show e - 2 + 1 = e - 1 by omega, show i - 1 + 1 = i by omega] at s1
      have s2 := Nat.add_one_mul_choose_eq (e - 1) i
      rw [show e - 1 + 1 = e by omega] at s2
      nlinarith
    have hB : e * (e - 1) * Nat.choose (e - 2) i = (i + 1) * (e - i - 1) * Nat.choose e (i + 1) := by
      have hp := Nat.choose_succ_succ (e - 2) (i - 1)
      rw [show (e - 2).succ = e - 1 by omega, show (i - 1).succ = i by omega] at hp
      have s1 := Nat.add_one_mul_choose_eq (e - 2) (i - 1)
      rw [show e - 2 + 1 = e - 1 by omega, show i - 1 + 1 = i by omega] at s1
      have s2 := Nat.add_one_mul_choose_eq (e - 1) i
      rw [show e - 1 + 1 = e by omega] at s2
      have h1' : (e - 1) * Nat.choose (e - 2) i = (e - i - 1) * Nat.choose (e - 1) i := by
        rw [show e - i - 1 = e - (i + 1) by omega]
        zify [show 1 ≤ e by omega, show i + 1 ≤ e by omega] at hp s1 ⊢
        linear_combination -((e : ℤ) - 1) * hp - s1
      nlinarith
    have hC : e * (e - 1) * Nat.choose (e - 2) (i + 1) = (e - i - 1) * (e - i - 2) * Nat.choose e (i + 1) := by
      have s1 := Nat.add_one_mul_choose_eq (e - 1) i
      rw [show e - 1 + 1 = e by omega] at s1
      have hp1 := Nat.choose_succ_succ (e - 2) i
      rw [show (e - 2).succ = e - 1 by omega, show i.succ = i + 1 by rfl] at hp1
      have s2 := Nat.add_one_mul_choose_eq (e - 2) i
      rw [show e - 2 + 1 = e - 1 by omega] at s2
      have hp2 := Nat.choose_succ_succ (e - 1) i
      rw [show (e - 1).succ = e by omega, show i.succ = i + 1 by rfl] at hp2
      have hsub1 : (e - 1) * Nat.choose (e - 2) (i + 1) = (e - i - 2) * Nat.choose (e - 1) (i + 1) := by
        rw [show e - i - 2 = e - (i + 2) by omega]
        zify [show 1 ≤ e by omega, show 2 ≤ e by omega, show i + 2 ≤ e by omega] at hp1 s2 ⊢
        linear_combination -((e : ℤ) - 1) * hp1 - s2
      have hsub2 : e * Nat.choose (e - 1) (i + 1) = (e - i - 1) * Nat.choose e (i + 1) := by
        rw [show e - i - 1 = e - (i + 1) by omega]
        zify [show 1 ≤ e by omega, show i + 1 ≤ e by omega] at hp2 s1 ⊢
        linear_combination -(e : ℤ) * hp2 - s1
      nlinarith
    have hAz : (e : ℤ) * ((e : ℤ) - 1) * (Nat.choose (e - 2) (i - 1) : ℤ) = ((i : ℤ) + 1) * (i : ℤ) * (Nat.choose e (i + 1) : ℤ) := by
      zify [show 1 ≤ e by omega] at hA; exact hA
    have hBz : (e : ℤ) * ((e : ℤ) - 1) * (Nat.choose (e - 2) i : ℤ) = ((i : ℤ) + 1) * ((e : ℤ) - (i : ℤ) - 1) * (Nat.choose e (i + 1) : ℤ) := by
      have hB' : e * (e - 1) * Nat.choose (e - 2) i = (i + 1) * (e - (i + 1)) * Nat.choose e (i + 1) := by
        rwa [show e - i - 1 = e - (i + 1) by omega] at hB
      zify [show 1 ≤ e by omega, show i + 1 ≤ e by omega] at hB'; linear_combination hB'
    have hCz : (e : ℤ) * ((e : ℤ) - 1) * (Nat.choose (e - 2) (i + 1) : ℤ) = ((e : ℤ) - (i : ℤ) - 1) * ((e : ℤ) - (i : ℤ) - 2) * (Nat.choose e (i + 1) : ℤ) := by
      have hC' : e * (e - 1) * Nat.choose (e - 2) (i + 1) = (e - (i + 1)) * (e - (i + 2)) * Nat.choose e (i + 1) := by
        rwa [show e - i - 1 = e - (i + 1) by omega, show e - i - 2 = e - (i + 2) by omega] at hC
      zify [show 1 ≤ e by omega, show i + 1 ≤ e by omega, show i + 2 ≤ e by omega] at hC'; linear_combination hC'
    have h1e : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by omega
    have h2e : ((e - 2 : ℕ) : ℤ) = (e : ℤ) - 2 := by omega
    rw [show e - i - 2 = e - (i + 2) by omega]; push_cast [show i + 2 ≤ e by omega]; rw [h1e, h2e]
    linear_combination -((e : ℤ) - 2) * hBz + hCz + hAz
  ext k
  rw [mul_add, mul_add, mul_one, mul_left_comm ((1 - Polynomial.X) ^ (e - 2)) (Polynomial.C _)]
  rw [mul_comm ((1 - Polynomial.X) ^ (e - 2)) Polynomial.X,
      mul_comm ((1 - Polynomial.X) ^ (e - 2)) (Polynomial.X ^ 2)]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rcases k with _ | _ | i
  · rw [if_pos rfl, Polynomial.coeff_X_mul_zero, mul_zero, add_zero, if_neg (by omega : ¬(2 ≤ 0)), add_zero, hcoeff_pow,
      Finset.sum_eq_zero (fun x hx => by rw [Polynomial.coeff_X_pow, if_neg (by omega), mul_zero])]
    rw [Polynomial.coeff_X_pow, if_neg (by omega : ¬(0 = e)), mul_zero, add_zero]; simp
  · rw [if_neg (by omega : ¬(1 = 0)), zero_add, if_neg (by omega : ¬(2 ≤ 1)), add_zero, hcoeff_pow,
      Finset.sum_eq_zero (fun x hx => by have := (Finset.mem_Icc.mp hx).1; rw [Polynomial.coeff_X_pow, if_neg (by omega), mul_zero])]
    simp only [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow, if_neg (by omega : ¬(1 = e)), mul_zero, pow_one,
      Nat.choose_one_right, add_zero, zero_add, hcoeff_pow, pow_zero, Nat.choose_zero_right, mul_one]
    zify [show 2 ≤ e by omega]; ring
  · simp only [show i + 2 - 2 = i by omega, if_pos (by omega : 2 ≤ i + 2),
      show i + 2 = (i + 1) + 1 by omega, Polynomial.coeff_X_mul, hcoeff_pow,
      if_neg (by omega : ¬(i + 2 = 0)), zero_add, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    have hsum : (∑ x ∈ Finset.Icc 1 (e - 3),
        if i + 2 = x + 1 then (-1 : ℤ) ^ x * (ellBetti e x : ℤ) else 0) =
        if i + 1 ≤ e - 3 then (-1 : ℤ) ^ (i + 1) * (ellBetti e (i + 1) : ℤ) else 0 := by
      by_cases hi : i + 1 ≤ e - 3
      · rw [if_pos hi, Finset.sum_eq_single (i + 1)
          (fun b _ hb => if_neg (by omega))
          (fun h => absurd (Finset.mem_Icc.mpr ⟨by omega, hi⟩) h), if_pos rfl]
      · rw [if_neg hi, Finset.sum_eq_zero (fun b hb => if_neg (by have := (Finset.mem_Icc.mp hb).2; omega))]
    rw [hsum]
    by_cases hi : i + 1 ≤ e - 3
    · rw [if_pos hi, if_neg (by omega : ¬(i + 2 = e)), add_zero]
      have hb := hbetti_eq (i + 1) (Finset.mem_Icc.mpr ⟨by omega, hi⟩)
      have hp1 : (-1 : ℤ) ^ (i + 2) = -(-1 : ℤ) ^ (i + 1) := by ring
      have hp2 : (-1 : ℤ) ^ i = -(-1 : ℤ) ^ (i + 1) := by ring
      simp only [show i + 1 - 1 = i by omega] at hb
      rw [hp1, hp2]; linear_combination (-1 : ℤ) ^ i * hb
    · rw [if_neg hi, zero_add]
      by_cases htop : i + 2 = e
      · rw [if_pos htop]
        have hi_eq : i = e - 2 := by omega
        subst hi_eq
        have h1z : Nat.choose (e - 2) (e - 2 + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2z : Nat.choose (e - 2) (e - 2 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h3z : Nat.choose (e - 2) (e - 2) = 1 := Nat.choose_self _
        simp [h1z, h2z, h3z]
      · rw [if_neg htop]
        by_cases hpen : i + 2 = e - 1
        · have hi_eq : i = e - 3 := by omega
          subst hi_eq
          have h1z : Nat.choose (e - 2) (e - 3 + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h2z : Nat.choose (e - 2) (e - 3 + 1) = 1 := by
            rw [show e - 3 + 1 = e - 2 by omega, Nat.choose_self]
          have h3z : Nat.choose (e - 2) (e - 3) = e - 2 := by
            rw [show e - 3 = (e - 2) - 1 by omega, Nat.choose_symm (by omega),
              Nat.choose_one_right]
          have hp : (-1 : ℤ) ^ (e - 3 + 1) = -(-1 : ℤ) ^ (e - 3) := by ring
          simp only [h1z, h2z, h3z, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, mul_one, hp]
          ring
        · have h1z : Nat.choose (e - 2) (i + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h2z : Nat.choose (e - 2) (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h3z : Nat.choose (e - 2) i = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h1z, h2z, h3z]

/-! ### Part 2: Invariant subalgebra characterization for `diagAct k ζ a b` -/

private lemma diagAct_monomial {k : Type} [Field k] (ζ : k) (a b : ℕ) (d : Fin 2 →₀ ℕ) (c : k) :
    diagAct k ζ a b (MvPolynomial.monomial d c) =
      MvPolynomial.monomial d (c * ζ ^ (a * d 0 + b * d 1)) := by
  unfold diagAct
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_two, Fin.isValue, ite_true, ite_false, Fin.reduceEq,
    mul_pow, ← pow_mul, ← map_pow, MvPolynomial.algebraMap_eq]
  rw [show (MvPolynomial.C c : MvPolynomial (Fin 2) k) *
      (MvPolynomial.C (ζ ^ (a * d 0)) * MvPolynomial.X 0 ^ d 0 *
        (MvPolynomial.C (ζ ^ (b * d 1)) * MvPolynomial.X 1 ^ d 1)) =
      MvPolynomial.C (c * ζ ^ (a * d 0 + b * d 1)) * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) by
    rw [pow_add, map_mul, map_mul]; ring]
  rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ d 0 * MvPolynomial.X 1 ^ d 1 =
      MvPolynomial.monomial d 1 by
    have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext i; fin_cases i <;> simp
    conv_rhs => rw [hd]
    rw [MvPolynomial.monomial_add_single, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]]
  rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private lemma mem_invSub_iff {k : Type} [Field k] {m : ℕ} {ζ : k} (hζ : IsPrimitiveRoot ζ m)
    (a b : ℕ) (p : MvPolynomial (Fin 2) k) :
    p ∈ invSub k ζ a b ↔ ∀ d ∈ p.support, m ∣ (a * d 0 + b * d 1) := by
  change diagAct k ζ a b p = p ↔ _
  have hcoeff : ∀ d : Fin 2 →₀ ℕ,
      (diagAct k ζ a b p).coeff d = p.coeff d * ζ ^ (a * d 0 + b * d 1) := by
    intro d
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
    rw [map_sum, MvPolynomial.coeff_sum]
    simp_rw [diagAct_monomial, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ p.support
    · rw [Finset.sum_eq_single d (fun x _ hx => if_neg hx) (fun h => absurd hd h), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun x hx => if_neg (fun h => hd (by rwa [h] at hx)))]
      have h0 : p.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      simp [h0]
  constructor
  · intro h d hd
    have hcd := congrArg (MvPolynomial.coeff d) h
    rw [hcoeff d] at hcd
    have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hpow : ζ ^ (a * d 0 + b * d 1) = 1 :=
      mul_left_cancel₀ hne (by simpa using hcd)
    exact hζ.dvd_of_pow_eq_one _ hpow
  · intro h
    ext d; rw [hcoeff d]
    by_cases hd : d ∈ p.support
    · obtain ⟨q, hq⟩ := h d hd
      rw [hq, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    · simp [MvPolynomial.notMem_support_iff.mp hd]

private lemma mon_eq_Xpow {k : Type} [Field k] (d : Fin 2 →₀ ℕ) :
    MvPolynomial.monomial d (1 : k) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
  have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hd]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]

private lemma mon_eq_Xpow' {k : Type} [Field k] (a b : ℕ) :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) (1 : k) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a * MvPolynomial.X 1 ^ b := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]

private lemma veronese_monomial {k : Type} [Field k] (m : ℕ) (d : Fin (m + 1) →₀ ℕ) (c : k) :
    veroneseMap k m (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (Finsupp.single 0 (∑ i : Fin (m + 1), d i * (m - i.val)) +
        Finsupp.single 1 (∑ i : Fin (m + 1), d i * i.val)) c := by
  unfold veroneseMap
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 : (∑ i : Fin (m + 1), (m - i.val) * d i) = ∑ i : Fin (m + 1), d i * (m - i.val) := by
    congr 1; ext i; ring
  have h2 : (∑ i : Fin (m + 1), i.val * d i) = ∑ i : Fin (m + 1), d i * i.val := by
    congr 1; ext i; ring
  rw [h1, h2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.algebraMap_eq, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 2000000 in
private lemma veronese_part (k : Type) [Field k] (m : ℕ) (ζ : k) (hm : 2 ≤ m) (hζ : IsPrimitiveRoot ζ m) :
    (veroneseMap k m).range = invSub k ζ 1 1 ∧
    Module.finrank k (invMax k ζ 1 1).Cotangent = m + 1 ∧
    (hankelGen k m).card = m * (m - 1) / 2 ∧
    Ideal.span (hankelGen k m : Set (MvPolynomial (Fin (m + 1)) k)) = RingHom.ker (veroneseMap k m).toRingHom ∧
    Module.finrank k ((RingHom.ker (veroneseMap k m).toRingHom) ⧸ ((polyMax k m) • (⊤ : Submodule (MvPolynomial (Fin (m + 1)) k) (RingHom.ker (veroneseMap k m).toRingHom)))) = m * (m - 1) / 2 ∧
    (∀ s : Finset (MvPolynomial (Fin (m + 1)) k), Ideal.span (s : Set (MvPolynomial (Fin (m + 1)) k)) = RingHom.ker (veroneseMap k m).toRingHom → m * (m - 1) / 2 ≤ s.card) := by
  classical
  -- (1) range = invSub 1 1
  have hmon_in : ∀ q u v : ℕ, u + v = m * q →
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ u * MvPolynomial.X 1 ^ v ∈ (veroneseMap k m).range := by
    intro q
    induction q with
    | zero =>
      intro u v huv
      have hu : u = 0 := by omega
      have hv : v = 0 := by omega
      subst hu hv; simp only [pow_zero, mul_one]; exact one_mem _
    | succ q ih =>
      intro u v huv
      let i : ℕ := min v m
      have hi_le : i ≤ m := Nat.min_le_right _ _
      have hiv : i ≤ v := Nat.min_le_left _ _
      have hmu : m - i ≤ u := by
        by_cases hvm : m ≤ v
        · simp [i, Nat.min_eq_right hvm]
        · have hi_eq : i = v := Nat.min_eq_left (by omega : v ≤ m)
          rw [hi_eq]; rw [mul_add, mul_one] at huv; omega
      have hfac : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ u * MvPolynomial.X 1 ^ v =
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m - i) * MvPolynomial.X 1 ^ i) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (u - (m - i)) * MvPolynomial.X 1 ^ (v - i)) := by
        have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m - i) * MvPolynomial.X 0 ^ (u - (m - i)) = MvPolynomial.X 0 ^ u := by
          rw [← pow_add, Nat.add_sub_cancel' hmu]
        have h2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ i * MvPolynomial.X 1 ^ (v - i) = MvPolynomial.X 1 ^ v := by
          rw [← pow_add, Nat.add_sub_cancel' hiv]
        rw [← h1, ← h2]; ring
      rw [hfac]
      apply mul_mem
      · exact ⟨MvPolynomial.X ⟨i, by omega⟩, by simp [veroneseMap]⟩
      · exact ih (u - (m - i)) (v - i) (by rw [show u - (m - i) + (v - i) = u + v - m by omega, huv, mul_add, mul_one, Nat.add_sub_cancel])
  have hrange : (veroneseMap k m).range = invSub k ζ 1 1 := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      rw [← MvPolynomial.support_sum_monomial_coeff p, map_sum]
      refine Subalgebra.sum_mem _ fun d _ => ?_
      change veroneseMap k m (MvPolynomial.monomial d (p.coeff d)) ∈ invSub k ζ 1 1
      rw [veronese_monomial, mem_invSub_iff hζ]
      intro d' hd'
      have hsupp : d' = Finsupp.single 0 (∑ i : Fin (m + 1), d i * (m - i.val)) +
          Finsupp.single 1 (∑ i : Fin (m + 1), d i * i.val) :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
      subst hsupp
      have hsum : (∑ i : Fin (m + 1), d i * (m - i.val)) + (∑ i : Fin (m + 1), d i * i.val) =
          m * ∑ i : Fin (m + 1), d i := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; congr 1; ext i
        have := i.isLt; zify [show i.val ≤ m by omega]; ring
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add, one_mul]
      rw [hsum]; exact dvd_mul_right m _
    · intro p hp
      rw [mem_invSub_iff hζ] at hp
      rw [← MvPolynomial.support_sum_monomial_coeff p]
      refine Subalgebra.sum_mem _ fun d hd => ?_
      obtain ⟨q, hq⟩ := hp d hd
      simp only [one_mul] at hq
      rw [show MvPolynomial.monomial d (p.coeff d) = p.coeff d • MvPolynomial.monomial d 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], mon_eq_Xpow]
      exact Subalgebra.smul_mem _ (hmon_in q (d 0) (d 1) hq) _
  -- (2) embedding dimension = m + 1
  let R : Subalgebra k (MvPolynomial (Fin 2) k) := invSub k ζ 1 1
  let mR : Ideal R := invMax k ζ 1 1
  let mR2 : Submodule R mR := mR • (⊤ : Submodule R mR)
  have hmem_mR : ∀ p : R, p ∈ mR ↔ ∀ d ∈ p.1.support, 0 < d 0 + d 1 := by
    intro p
    change MvPolynomial.eval (fun _ : Fin 2 => (0 : k)) p.1 = 0 ↔ _
    rw [MvPolynomial.eval_zero']
    constructor
    · intro h0 d hd
      by_contra h
      have h0d : d = 0 := by ext i; fin_cases i <;> simp <;> omega
      subst h0d; exact MvPolynomial.mem_support_iff.mp hd h0
    · intro h
      by_contra hne
      have := h 0 (MvPolynomial.mem_support_iff.mpr hne)
      simp at this
  have hdeg_ge : ∀ p : R, p ∈ mR → ∀ d ∈ p.1.support, m ≤ d 0 + d 1 := by
    intro p hp d hd
    have hpos := (hmem_mR p).mp hp d hd
    have hdvd := (mem_invSub_iff hζ 1 1 p.1).mp p.2 d hd
    simp only [one_mul] at hdvd
    exact Nat.le_of_dvd hpos hdvd
  let eBasis : Fin (m + 1) → mR := fun i =>
    ⟨⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m - i.val) * MvPolynomial.X 1 ^ i.val,
      show _ ∈ invSub k ζ 1 1 by rw [← hrange]; exact ⟨MvPolynomial.X i, by simp [veroneseMap]⟩⟩,
     (hmem_mR _).mpr fun d hd => by
      change d ∈ ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m - i.val) * MvPolynomial.X 1 ^ i.val).support at hd
      rw [← mon_eq_Xpow' (m - i.val) i.val] at hd
      have : d = Finsupp.single 0 (m - i.val) + Finsupp.single 1 i.val := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      subst this; have := i.isLt
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]; omega⟩
  let degM_lin : mR →ₗ[k] (Fin (m + 1) → k) :=
    { toFun := fun p i => p.1.1.coeff (Finsupp.single 0 (m - i.val) + Finsupp.single 1 i.val)
      map_add' := fun p q => by funext i; simp
      map_smul' := fun c p => by funext i; simp [Pi.smul_apply, smul_eq_mul] }
  have hvan : ∀ x ∈ mR2, degM_lin x = 0 := by
    have hsm : ∀ (a : R) (b : mR), a ∈ mR → degM_lin (a • b) = 0 := fun a b ha => by
      funext i
      show (a.1 * b.1.1).coeff (Finsupp.single 0 (m - i.val) + Finsupp.single 1 i.val) = 0
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      by_cases h1 : p.1 ∈ a.1.support
      · by_cases h2 : p.2 ∈ b.1.1.support
        · have hd1 := hdeg_ge a ha p.1 h1
          have hd2 := hdeg_ge b.1 b.2 p.2 h2
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum
          have h1c := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1c
          have := i.isLt; omega
        · simp [MvPolynomial.notMem_support_iff.mp h2]
      · simp [MvPolynomial.notMem_support_iff.mp h1]
    intro x hx
    exact Submodule.smul_induction_on hx
      (fun a ha b _ => hsm a b ha)
      (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
  let φQ : mR.Cotangent →ₗ[k] (Fin (m + 1) → k) :=
    { toFun := fun x => Quotient.liftOn' x degM_lin fun a b hab => by
        have h := hvan (-a + b) (QuotientAddGroup.leftRel_apply.mp hab)
        funext i
        have hi := congrFun h i
        simp only [degM_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply] at hi ⊢
        rw [show (↑↑(-a + b) : MvPolynomial (Fin 2) k) = -(↑↑a) + ↑↑b from rfl, MvPolynomial.coeff_add, MvPolynomial.coeff_neg] at hi
        exact neg_add_eq_zero.mp hi
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := mR.toCotangent_surjective x
        obtain ⟨b, rfl⟩ := mR.toCotangent_surjective y
        exact map_add degM_lin a b
      map_smul' := fun c x => by
        obtain ⟨a, rfl⟩ := mR.toCotangent_surjective x
        exact map_smul degM_lin c a }
  have hbijQ : Function.Bijective φQ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨p, rfl⟩ := mR.toCotangent_surjective x
      rw [LinearMap.mem_ker] at hx
      change degM_lin p = 0 at hx
      have hmR2_le : ∀ z ∈ mR2, z.1 ∈ mR ^ 2 := fun z hz =>
        Submodule.smul_induction_on hz
          (fun a ha b _ => by rw [pow_two]; exact Ideal.mul_mem_mul ha b.2)
          (fun y w hy hw => Submodule.add_mem _ hy hw)
      rw [Ideal.toCotangent_eq_zero]; apply hmR2_le
      have hdecomp : p.1.1 = ∑ d ∈ p.1.1.support, MvPolynomial.monomial d (p.1.1.coeff d) :=
        (MvPolynomial.support_sum_monomial_coeff p.1.1).symm
      have hmon_mR2 : ∀ d ∈ p.1.1.support,
          ∃ q : mR, q.1.1 = MvPolynomial.monomial d (p.1.1.coeff d) ∧ q ∈ mR2 := by
        intro d hd
        have hd_ge := hdeg_ge p.1 p.2 d hd
        obtain ⟨q, hq⟩ := (mem_invSub_iff hζ 1 1 p.1.1).mp p.1.2 d hd
        simp only [one_mul] at hq
        by_cases hq1 : q = 1
        · exfalso
          have hdm : d 0 + d 1 = m := by rw [hq, hq1, mul_one]
          let idx : Fin (m + 1) := ⟨d 1, by omega⟩
          have hdeq : d = Finsupp.single 0 (m - idx.val) + Finsupp.single 1 idx.val := by
            ext t; fin_cases t <;> simp [idx] <;> omega
          have h0 := congrFun hx idx
          simp only [degM_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
          rw [← hdeq] at h0
          exact MvPolynomial.mem_support_iff.mp hd h0
        · have hq2 : 2 ≤ q := by
            rcases q with _ | _ | q'
            · simp at hq; have := (hmem_mR p.1).mp p.2 d hd; omega
            · exact absurd rfl hq1
            · omega
          have hd_eq_uv : ∀ u v : ℕ, MvPolynomial.monomial (Finsupp.single 0 u + Finsupp.single 1 v) (1 : k) =
              (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ u * MvPolynomial.X 1 ^ v := fun u v => by
            rw [mon_eq_Xpow]; simp
          let i : ℕ := min (d 1) m
          have hi_le : i ≤ m := Nat.min_le_right _ _
          have hi1 : i ≤ d 1 := Nat.min_le_left _ _
          have hm0 : m - i ≤ d 0 := by
            have hm2q : 2 * m ≤ m * q := by nlinarith
            by_cases hdm : m ≤ d 1
            · simp [i, Nat.min_eq_right hdm]
            · simp [i, Nat.min_eq_left (by omega : d 1 ≤ m)]; omega
          let a1 : R := ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m - i) * MvPolynomial.X 1 ^ i, by
            change _ ∈ invSub k ζ 1 1; rw [← hrange]
            exact ⟨MvPolynomial.X ⟨i, by omega⟩, by simp [veroneseMap]⟩⟩
          let b1 : R := ⟨p.1.1.coeff d • ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (d 0 - (m - i)) * MvPolynomial.X 1 ^ (d 1 - i)), by
            change _ ∈ invSub k ζ 1 1
            refine Subalgebra.smul_mem _ ?_ _
            rw [← hrange]
            exact hmon_in (q - 1) (d 0 - (m - i)) (d 1 - i) (by
              have hmq : m * (q - 1) + m = m * q := by
                rw [Nat.mul_sub_one, Nat.sub_add_cancel (by nlinarith : m ≤ m * q)]
              omega)⟩
          have ha_m : a1 ∈ mR := (eBasis ⟨i, by omega⟩).2
          have hb_m : b1 ∈ mR := (hmem_mR b1).mpr fun d' hd' => by
            have := MvPolynomial.support_smul hd'
            rw [← hd_eq_uv (d 0 - (m - i)) (d 1 - i)] at this
            have hde := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset this)
            subst hde; simp [Finsupp.single_eq_same]
            have hm2q : 2 * m ≤ m * q := by nlinarith
            omega
          refine ⟨a1 • ⟨b1, hb_m⟩, ?_, Submodule.smul_mem_smul ha_m trivial⟩
          show a1.1 * b1.1 = MvPolynomial.monomial d (p.1.1.coeff d)
          show ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m - i) * MvPolynomial.X 1 ^ i) *
              (p.1.1.coeff d • (MvPolynomial.X 0 ^ (d 0 - (m - i)) * MvPolynomial.X 1 ^ (d 1 - i))) = _
          rw [mul_smul_comm]
          have hprod : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m - i) * MvPolynomial.X 1 ^ i) *
              (MvPolynomial.X 0 ^ (d 0 - (m - i)) * MvPolynomial.X 1 ^ (d 1 - i)) =
              MvPolynomial.monomial d (1 : k) := by
            rw [mon_eq_Xpow]
            have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m - i) * MvPolynomial.X 0 ^ (d 0 - (m - i)) = MvPolynomial.X 0 ^ d 0 := by
              rw [← pow_add, Nat.add_sub_cancel' hm0]
            have h2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ i * MvPolynomial.X 1 ^ (d 1 - i) = MvPolynomial.X 1 ^ d 1 := by
              rw [← pow_add, Nat.add_sub_cancel' hi1]
            rw [← h1, ← h2]; ring
          rw [hprod, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      classical
      choose f hf_eq hf_mem using hmon_mR2
      have hpeq : p = ∑ d : p.1.1.support, f d.1 d.2 := by
        apply Subtype.ext; apply Subtype.ext; ext u
        trans (∑ d ∈ p.1.1.support, MvPolynomial.monomial d (p.1.1.coeff d)).coeff u
        · exact congrArg (MvPolynomial.coeff u) hdecomp
        · simp only [AddSubmonoidClass.coe_finset_sum, MvPolynomial.coeff_sum]
          rw [← Finset.sum_attach p.1.1.support]
          exact Finset.sum_congr rfl fun d _ => congrArg (MvPolynomial.coeff u) (hf_eq d.1 d.2).symm
      rw [hpeq]
      exact Submodule.sum_mem mR2 fun d _ => hf_mem d.1 d.2
    · intro w
      refine ⟨mR.toCotangent (∑ i : Fin (m + 1), w i • eBasis i), ?_⟩
      change degM_lin (∑ i : Fin (m + 1), w i • eBasis i) = w
      rw [map_sum]
      funext j
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, degM_lin, LinearMap.coe_mk, AddHom.coe_mk]
      have hcoeff_e : ∀ i : Fin (m + 1),
          (eBasis i).1.1.coeff (Finsupp.single 0 (m - j.val) + Finsupp.single 1 j.val) = if i = j then 1 else 0 := by
        intro i
        show ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m - i.val) * MvPolynomial.X 1 ^ i.val).coeff
          (Finsupp.single 0 (m - j.val) + Finsupp.single 1 j.val) = _
        have hd_eq : ∀ u v : ℕ, MvPolynomial.monomial (Finsupp.single 0 u + Finsupp.single 1 v) (1 : k) =
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ u * MvPolynomial.X 1 ^ v := fun u v => by
          rw [mon_eq_Xpow]; simp
        rw [← hd_eq, MvPolynomial.coeff_monomial]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij, if_neg]; intro heq
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
          exact hij (Fin.ext h1)
      simp_rw [hcoeff_e]; simp
  have hfin_m : Module.finrank k mR.Cotangent = m + 1 := by
    have heq := (LinearEquiv.ofBijective φQ hbijQ).finrank_eq
    simpa [Module.finrank_fin_fun] using heq
  -- (3) card (hankelGen k m) = m * (m - 1) / 2
  let idxType := {p : Fin (m + 1) × Fin (m + 1) // p.1.val + 2 ≤ p.2.val}
  let genFn : idxType → MvPolynomial (Fin (m + 1)) k := fun q =>
    let ip : Fin (m + 1) := ⟨q.val.1.val + 1, by have := q.property; have := q.val.2.isLt; omega⟩
    let jm : Fin (m + 1) := ⟨q.val.2.val - 1, by have := q.property; have := q.val.2.isLt; omega⟩
    MvPolynomial.X q.val.1 * MvPolynomial.X q.val.2 - MvPolynomial.X ip * MvPolynomial.X jm
  have hgen_inj : Function.Injective genFn := by
    intro q1 q2 heq
    let d1 : Fin (m + 1) →₀ ℕ := Finsupp.single q1.val.1 1 + Finsupp.single q1.val.2 1
    have hcoeff_gen : ∀ (q : idxType) (d : Fin (m + 1) →₀ ℕ),
        (genFn q).coeff d =
          (if Finsupp.single q.val.1 1 + Finsupp.single q.val.2 1 = d then (1 : k) else 0) -
          (if Finsupp.single ⟨q.val.1.val + 1, by have := q.property; have := q.val.2.isLt; omega⟩ 1 +
              Finsupp.single ⟨q.val.2.val - 1, by have := q.property; have := q.val.2.isLt; omega⟩ 1 = d then (1 : k) else 0) := by
      intro q d
      simp only [genFn, MvPolynomial.coeff_sub, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        MvPolynomial.coeff_monomial]
    have hne_pair : ∀ q : idxType,
        Finsupp.single q.val.1 1 + Finsupp.single q.val.2 1 ≠
        Finsupp.single (⟨q.val.1.val + 1, by have := q.property; have := q.val.2.isLt; omega⟩ : Fin (m + 1)) 1 +
        Finsupp.single (⟨q.val.2.val - 1, by have := q.property; have := q.val.2.isLt; omega⟩ : Fin (m + 1)) 1 := by
      intro q h
      have hval := congrArg (fun f : Fin (m + 1) →₀ ℕ => f q.val.1) h
      have hlt1 : q.val.1.val + 1 ≠ q.val.1.val := by omega
      have hlt2 : q.val.2.val - 1 ≠ q.val.1.val := by have := q.property; omega
      have hlt3 : q.val.2.val ≠ q.val.1.val := by have := q.property; omega
      simp [Finsupp.single_apply, Fin.ext_iff, hlt1, hlt2, hlt3] at hval
    have hc := congrArg (MvPolynomial.coeff d1) heq
    rw [hcoeff_gen q1 d1, hcoeff_gen q2 d1, if_pos rfl, if_neg (hne_pair q1).symm, sub_zero] at hc
    have hcases : (Finsupp.single q2.val.1 1 + Finsupp.single q2.val.2 1 = d1) ∨
        (Finsupp.single (⟨q2.val.1.val + 1, by have := q2.property; have := q2.val.2.isLt; omega⟩ : Fin (m + 1)) 1 +
         Finsupp.single (⟨q2.val.2.val - 1, by have := q2.property; have := q2.val.2.isLt; omega⟩ : Fin (m + 1)) 1 = d1) := by
      by_contra h; push Not at h
      rw [if_neg h.1, if_neg h.2, sub_self] at hc; exact one_ne_zero hc
    have hpair_eq : ∀ a b c d : Fin (m + 1), a.val ≤ b.val → c.val ≤ d.val →
        Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single c 1 + Finsupp.single d 1 →
        a = c ∧ b = d := by
      intro a b c d hab hcd he
      have ha : 0 < (Finsupp.single c 1 + Finsupp.single d 1 : Fin (m + 1) →₀ ℕ) a := by
        rw [← he]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true]; omega
      have hb : 0 < (Finsupp.single c 1 + Finsupp.single d 1 : Fin (m + 1) →₀ ℕ) b := by
        rw [← he]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true]; omega
      have hc' : 0 < (Finsupp.single a 1 + Finsupp.single b 1 : Fin (m + 1) →₀ ℕ) c := by
        rw [he]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true]; omega
      have hd' : 0 < (Finsupp.single a 1 + Finsupp.single b 1 : Fin (m + 1) →₀ ℕ) d := by
        rw [he]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true]; omega
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.ext_iff] at ha hb hc' hd'
      constructor <;> apply Fin.ext <;> (split_ifs at ha hb hc' hd' <;> omega)
    rcases hcases with h1 | h2
    · have hp := hpair_eq q2.val.1 q2.val.2 q1.val.1 q1.val.2
        (by have := q2.property; omega) (by have := q1.property; omega) h1
      exact Subtype.ext (Prod.ext hp.1.symm hp.2.symm)
    · have hp := hpair_eq ⟨q2.val.1.val + 1, _⟩ ⟨q2.val.2.val - 1, _⟩ q1.val.1 q1.val.2
        (by dsimp only; have := q2.property; omega) (by have := q1.property; omega) h2
      have hmid : (q2.val.1.val + 1 = q1.val.1.val) ∧ (q2.val.2.val - 1 = q1.val.2.val) :=
        ⟨congrArg Fin.val hp.1, congrArg Fin.val hp.2⟩
      -- Look at d2 := single q2.val.1 1 + single q2.val.2 1:
      let d2 : Fin (m + 1) →₀ ℕ := Finsupp.single q2.val.1 1 + Finsupp.single q2.val.2 1
      have hc2 := congrArg (MvPolynomial.coeff d2) heq
      rw [hcoeff_gen q1 d2, hcoeff_gen q2 d2, if_pos rfl, if_neg (hne_pair q2).symm, sub_zero] at hc2
      have hcases2 : (Finsupp.single q1.val.1 1 + Finsupp.single q1.val.2 1 = d2) ∨
          (Finsupp.single (⟨q1.val.1.val + 1, by have := q1.property; have := q1.val.2.isLt; omega⟩ : Fin (m + 1)) 1 +
           Finsupp.single (⟨q1.val.2.val - 1, by have := q1.property; have := q1.val.2.isLt; omega⟩ : Fin (m + 1)) 1 = d2) := by
        by_contra h; push Not at h
        rw [if_neg h.1, if_neg h.2, sub_self] at hc2; exact one_ne_zero hc2.symm
      rcases hcases2 with h1' | h2'
      · have hp' := hpair_eq q1.val.1 q1.val.2 q2.val.1 q2.val.2
          (by have := q1.property; omega) (by have := q2.property; omega) h1'
        exact Subtype.ext (Prod.ext hp'.1 hp'.2)
      · have hp' := hpair_eq ⟨q1.val.1.val + 1, _⟩ ⟨q1.val.2.val - 1, _⟩ q2.val.1 q2.val.2
          (by dsimp only; have := q1.property; omega) (by have := q2.property; omega) h2'
        have := congrArg Fin.val hp'.1; dsimp only at this; omega
  have hcard_idx : Fintype.card idxType = m * (m - 1) / 2 := by
    have hbij : Fintype.card idxType = Fintype.card {p : Fin m × Fin m // p.1.val < p.2.val} := by
      refine Fintype.card_congr ⟨
        fun q => ⟨(⟨q.val.1.val, by have := q.property; have := q.val.2.isLt; omega⟩,
                   ⟨q.val.2.val - 1, by have := q.property; have := q.val.2.isLt; omega⟩), by dsimp only; have := q.property; omega⟩,
        fun q => ⟨(⟨q.val.1.val, by omega⟩, ⟨q.val.2.val + 1, by omega⟩), by dsimp only; have := q.property; omega⟩,
        fun q => Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp only; have := q.property; omega))),
        fun q => Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp only; omega)))⟩
    rw [hbij]
    have hsum : Fintype.card {p : Fin m × Fin m // p.1.val < p.2.val} = Nat.choose m 2 := by
      have : Fintype.card {p : Fin m × Fin m // p.1.val < p.2.val} =
          ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun (p : {p : Fin m × Fin m // p.1.val < p.2.val}) _ => ({p.val.1, p.val.2} : Finset (Fin m)))
          (fun p _ => by
            rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_pair (fun h => by have := congrArg Fin.val h; have := p.property; omega)])
          (fun p1 _ p2 _ h => by
            have h1 : p1.val.1 ∈ ({p2.val.1, p2.val.2} : Finset (Fin m)) := by rw [← h]; simp
            have h2 : p1.val.2 ∈ ({p2.val.1, p2.val.2} : Finset (Fin m)) := by rw [← h]; simp
            have h3 : p2.val.1 ∈ ({p1.val.1, p1.val.2} : Finset (Fin m)) := by rw [h]; simp
            have h4 : p2.val.2 ∈ ({p1.val.1, p1.val.2} : Finset (Fin m)) := by rw [h]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
            apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;>
              (rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
               have := p1.property <;> have := p2.property <;>
               simp_all [Fin.ext_iff] <;> omega))
          (fun s hs => by
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
            · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
            · exact ⟨⟨(b, a), hgt⟩, Finset.mem_univ _, Finset.pair_comm b a⟩)
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hsum, Nat.choose_two_right]
  have hH : ∀ f, f ∈ hankelGen k m ↔ ∃ q : idxType, genFn q = f := fun f => by
    unfold hankelGen
    simp only [Finset.mem_image, Finset.mem_univ, true_and]; rfl
  have hcard : (hankelGen k m).card = m * (m - 1) / 2 := by
    symm
    calc m * (m - 1) / 2 = Fintype.card idxType := hcard_idx.symm
      _ = (Finset.univ : Finset idxType).card := Finset.card_univ.symm
      _ = (hankelGen k m).card :=
        Finset.card_bij (fun (q : idxType) _ => genFn q)
          (fun q _ => (hH _).mpr ⟨q, rfl⟩)
          (fun _ _ _ _ h => hgen_inj h)
          (fun f hf => let ⟨q, hq⟩ := (hH f).mp hf; ⟨q, Finset.mem_univ q, hq⟩)
  -- (4) Ideal.span (hankelGen k m) = ker (veroneseMap k m)
  let I := Ideal.span (hankelGen k m : Set (MvPolynomial (Fin (m + 1)) k))
  let K := RingHom.ker (veroneseMap k m).toRingHom
  have hIK : I ≤ K := by
    rw [Ideal.span_le]
    rintro _ hmem
    obtain ⟨q, rfl⟩ := (hH _).mp (Finset.mem_coe.mp hmem)
    show veroneseMap k m (genFn q) = 0
    simp only [genFn, map_sub, map_mul, veroneseMap, MvPolynomial.aeval_X]
    have hq := q.property; have hlt := q.val.2.isLt
    have h0 : (m - q.val.1.val) + (m - q.val.2.val) = (m - (q.val.1.val + 1)) + (m - (q.val.2.val - 1)) := by omega
    have h1 : q.val.1.val + q.val.2.val = (q.val.1.val + 1) + (q.val.2.val - 1) := by omega
    have hmul : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m - q.val.1.val) * MvPolynomial.X 1 ^ q.val.1.val) *
        (MvPolynomial.X 0 ^ (m - q.val.2.val) * MvPolynomial.X 1 ^ q.val.2.val) =
        (MvPolynomial.X 0 ^ (m - (q.val.1.val + 1)) * MvPolynomial.X 1 ^ (q.val.1.val + 1)) *
        (MvPolynomial.X 0 ^ (m - (q.val.2.val - 1)) * MvPolynomial.X 1 ^ (q.val.2.val - 1)) := by
      trans (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ ((m - q.val.1.val) + (m - q.val.2.val)) * MvPolynomial.X 1 ^ (q.val.1.val + q.val.2.val)
      · simp only [pow_add]; ring
      · rw [h0, h1]; simp only [pow_add]; ring
    exact sub_eq_zero.mpr hmul
  -- Straightening: every monomial is congruent mod I to a unique normal form with support in {r, r+1}
  let degD : (Fin (m + 1) →₀ ℕ) → ℕ := fun d => ∑ i : Fin (m + 1), d i
  let wtW : (Fin (m + 1) →₀ ℕ) → ℕ := fun d => ∑ i : Fin (m + 1), d i * i.val
  let potΦ : (Fin (m + 1) →₀ ℕ) → ℕ := fun d => ∑ i : Fin (m + 1), d i * (i.val * i.val)
  have hstraight : ∀ d : Fin (m + 1) →₀ ℕ,
      ∃ d' : Fin (m + 1) →₀ ℕ, degD d' = degD d ∧ wtW d' = wtW d ∧
        (∀ i j : Fin (m + 1), d' i ≠ 0 → d' j ≠ 0 → j.val ≤ i.val + 1) ∧
        MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial d' (1 : k) ∈ I := by
    intro d
    suffices h : ∀ n : ℕ, ∀ d : Fin (m + 1) →₀ ℕ, potΦ d = n →
        ∃ d' : Fin (m + 1) →₀ ℕ, degD d' = degD d ∧ wtW d' = wtW d ∧
          (∀ i j : Fin (m + 1), d' i ≠ 0 → d' j ≠ 0 → j.val ≤ i.val + 1) ∧
          MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial d' (1 : k) ∈ I from h (potΦ d) d rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro d hd
      by_cases hex : ∃ i j : Fin (m + 1), d i ≠ 0 ∧ d j ≠ 0 ∧ i.val + 2 ≤ j.val
      · obtain ⟨i, j, hi, hj, hij⟩ := hex
        let ip : Fin (m + 1) := ⟨i.val + 1, by have := j.isLt; omega⟩
        let jm : Fin (m + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
        have hne : i ≠ j := fun h => by subst h; omega
        let base : Fin (m + 1) →₀ ℕ := d - Finsupp.single i 1 - Finsupp.single j 1
        let d1 : Fin (m + 1) →₀ ℕ := base + Finsupp.single ip 1 + Finsupp.single jm 1
        have hd_eq : d = base + Finsupp.single i 1 + Finsupp.single j 1 := by
          ext t; simp only [base, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
          by_cases h1 : i = t
          · subst h1; simp [hne.symm]; omega
          · by_cases h2 : j = t
            · subst h2; simp [h1]; omega
            · simp [h1, h2]
        have hD : degD d1 = degD d := by
          simp only [degD, d1]; rw [hd_eq]
          simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finsupp.single_apply, Finset.mem_univ, ite_true]
        have hW : wtW d1 = wtW d := by
          simp only [wtW, d1]; rw [hd_eq]
          simp only [Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          have : ip.val + jm.val = i.val + j.val := by simp [ip, jm]; omega
          omega
        have hΦ : potΦ d1 < potΦ d := by
          simp only [potΦ, d1]; rw [hd_eq]
          simp only [Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          have hlt : ip.val * ip.val + jm.val * jm.val < i.val * i.val + j.val * j.val := by
            simp only [ip, jm]; zify [show 1 ≤ j.val by omega]; nlinarith
          omega
        have hstep : MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial d1 (1 : k) ∈ I := by
          have heq : MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial d1 (1 : k) =
              MvPolynomial.monomial base (1 : k) * genFn ⟨(i, j), hij⟩ := by
            simp only [genFn, mul_sub, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, mul_one, d1, ← add_assoc]
            rw [hd_eq]
          rw [heq]
          exact Ideal.mul_mem_left I _ (Ideal.subset_span (Finset.mem_coe.mpr ((hH _).mpr ⟨⟨(i, j), hij⟩, rfl⟩)))
        obtain ⟨d', hdD, hdW, hdn, hdm⟩ := ih (potΦ d1) (hd ▸ hΦ) d1 rfl
        refine ⟨d', hdD.trans hD, hdW.trans hW, hdn, ?_⟩
        rw [show MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial d' (1 : k) =
            (MvPolynomial.monomial d 1 - MvPolynomial.monomial d1 1) +
            (MvPolynomial.monomial d1 1 - MvPolynomial.monomial d' 1) by ring]
        exact I.add_mem hstep hdm
      · push Not at hex
        exact ⟨d, rfl, rfl, fun i j hi hj => by have := hex i j hi hj; omega, by rw [sub_self]; exact I.zero_mem⟩
  have hnf_uniq : ∀ d1 d2 : Fin (m + 1) →₀ ℕ,
      degD d1 = degD d2 → wtW d1 = wtW d2 →
      (∀ i j : Fin (m + 1), d1 i ≠ 0 → d1 j ≠ 0 → j.val ≤ i.val + 1) →
      (∀ i j : Fin (m + 1), d2 i ≠ 0 → d2 j ≠ 0 → j.val ≤ i.val + 1) →
      d1 = d2 := by
    intro d1 d2 hD hW h1 h2
    have hshape : ∀ d : Fin (m + 1) →₀ ℕ,
        (∀ i j : Fin (m + 1), d i ≠ 0 → d j ≠ 0 → j.val ≤ i.val + 1) →
        ∀ i : Fin (m + 1), d i =
          if degD d = 0 then 0
          else if i.val = wtW d / degD d then degD d - wtW d % degD d
          else if i.val = wtW d / degD d + 1 then wtW d % degD d
          else 0 := by
      intro d hd i
      by_cases hD0 : degD d = 0
      · rw [if_pos hD0]
        have := Finset.sum_eq_zero_iff.mp hD0 i (Finset.mem_univ i)
        exact this
      · rw [if_neg hD0]
        -- Let r be the minimum index with d r ≠ 0
        have hne : d.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hD0; unfold degD
          exact Finset.sum_eq_zero fun x _ => by
            by_contra hx; exact Finset.notMem_empty x (hempty ▸ Finsupp.mem_support_iff.mpr hx)
        let r : Fin (m + 1) := d.support.min' hne
        have hr_mem : d r ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)
        have hsupp : ∀ x : Fin (m + 1), d x ≠ 0 → x.val = r.val ∨ x.val = r.val + 1 := fun x hx => by
          have hge : r.val ≤ x.val := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hx)
          have hle : x.val ≤ r.val + 1 := hd r x hr_mem hx
          omega
        have hD_eq : degD d = d r + if h : r.val + 1 < m + 1 then d ⟨r.val + 1, h⟩ else 0 := by
          unfold degD
          by_cases h : r.val + 1 < m + 1
          · rw [dif_pos h]
            have hsub : ∀ x : Fin (m + 1), x ≠ r → x ≠ ⟨r.val + 1, h⟩ → d x = 0 := by
              intro x hx1 hx2; by_contra hx0
              rcases hsupp x hx0 with h' | h'
              · exact hx1 (Fin.ext h')
              · exact hx2 (Fin.ext h')
            have := Finset.sum_eq_add r ⟨r.val + 1, h⟩ (fun he => by have := congrArg Fin.val he; dsimp only at this; omega)
              (fun x _ hx => hsub x hx.1 hx.2) (fun h' => absurd (Finset.mem_univ _) h') (fun h' => absurd (Finset.mem_univ _) h')
            exact this
          · rw [dif_neg h, add_zero]
            refine Finset.sum_eq_single r (fun x _ hx => ?_) (fun h' => absurd (Finset.mem_univ _) h')
            by_contra hx0; rcases hsupp x hx0 with h' | h'
            · exact hx (Fin.ext h')
            · have := x.isLt; omega
        have hW_eq : wtW d = r.val * degD d + if h : r.val + 1 < m + 1 then d ⟨r.val + 1, h⟩ else 0 := by
          unfold wtW
          by_cases h : r.val + 1 < m + 1
          · rw [dif_pos h, hD_eq, dif_pos h]
            have hsum_w : wtW d = d r * r.val + d ⟨r.val + 1, h⟩ * (r.val + 1) :=
              Finset.sum_eq_add r ⟨r.val + 1, h⟩ (fun he => by have := congrArg Fin.val he; dsimp only at this; omega)
                (fun x _ hx => by
                  have hx0 : d x = 0 := by
                    by_contra hx0; rcases hsupp x hx0 with h' | h'
                    · exact hx.1 (Fin.ext h')
                    · exact hx.2 (Fin.ext h')
                  rw [hx0, zero_mul])
                (fun h' => absurd (Finset.mem_univ _) h') (fun h' => absurd (Finset.mem_univ _) h')
            change wtW d = _; rw [hsum_w]; ring
          · rw [dif_neg h, hD_eq, dif_neg h, add_zero, add_zero]
            have hsum_w : wtW d = d r * r.val :=
              Finset.sum_eq_single r (fun x _ hx => by
                have hx0 : d x = 0 := by
                  by_contra hx0; rcases hsupp x hx0 with h' | h'
                  · exact hx (Fin.ext h')
                  · have := x.isLt; omega
                rw [hx0, zero_mul]) (fun h' => absurd (Finset.mem_univ _) h')
            change wtW d = _; rw [hsum_w]; ring
        by_cases h : r.val + 1 < m + 1
        · rw [dif_pos h] at hD_eq hW_eq
          have hdr : 0 < d r := Nat.pos_of_ne_zero hr_mem
          have hlt : d ⟨r.val + 1, h⟩ < degD d := by omega
          have hq : wtW d / degD d = r.val := by
            rw [hW_eq, mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hD0), Nat.div_eq_of_lt hlt, add_zero]
          have hrem : wtW d % degD d = d ⟨r.val + 1, h⟩ := by
            rw [hW_eq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          rw [hq, hrem]
          by_cases h1i : i.val = r.val
          · rw [if_pos h1i, show i = r from Fin.ext h1i]; omega
          · rw [if_neg h1i]
            by_cases h2i : i.val = r.val + 1
            · rw [if_pos h2i, show i = ⟨r.val + 1, h⟩ from Fin.ext h2i]
            · rw [if_neg h2i]; by_contra hx0; rcases hsupp i hx0 with h' | h'
              · exact h1i h'
              · exact h2i h'
        · rw [dif_neg h, add_zero] at hD_eq hW_eq
          have hq : wtW d / degD d = r.val := by
            rw [hW_eq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hD0)]
          have hrem : wtW d % degD d = 0 := by rw [hW_eq, mul_comm, Nat.mul_mod_right]
          rw [hq, hrem]
          by_cases h1i : i.val = r.val
          · rw [if_pos h1i, show i = r from Fin.ext h1i]; omega
          · rw [if_neg h1i]
            by_cases h2i : i.val = r.val + 1
            · rw [if_pos h2i]; have := i.isLt; omega
            · rw [if_neg h2i]; by_contra hx0; rcases hsupp i hx0 with h' | h'
              · exact h1i h'
              · exact h2i h'
    ext i; rw [hshape d1 h1 i, hshape d2 h2 i, hD, hW]
  have hIK_eq : I = K := by
    apply le_antisymm hIK
    intro p hp
    choose nf hnfD hnfW hnfS hnfM using hstraight
    let r := ∑ d ∈ p.support, p.coeff d • MvPolynomial.monomial (nf d) (1 : k)
    have hpr : p - r ∈ I := by
      have : p - r = ∑ d ∈ p.support, p.coeff d • (MvPolynomial.monomial d 1 - MvPolynomial.monomial (nf d) 1) := by
        conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
        simp only [r, ← Finset.sum_sub_distrib, smul_sub, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [this]; exact I.sum_mem fun d _ => by
        rw [Algebra.smul_def]; exact I.mul_mem_left _ (hnfM d)
    have hrK : veroneseMap k m r = 0 := by
      have : r = p - (p - r) := by ring
      rw [this, map_sub, show veroneseMap k m p = 0 from hp, show veroneseMap k m (p - r) = 0 from hIK hpr, sub_self]
    have hr0 : r = 0 := by
      ext d0
      by_cases hd0 : d0 ∈ r.support
      · exfalso
        have ⟨d_src, hd_src, hdeq⟩ : ∃ d ∈ p.support, nf d = d0 := by
          by_contra h; push Not at h
          have : r.coeff d0 = 0 := by
            simp only [r, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
            exact Finset.sum_eq_zero fun d hd => by simp [h d hd]
          exact MvPolynomial.mem_support_iff.mp hd0 this
        let target : Fin 2 →₀ ℕ := Finsupp.single 0 (m * degD d0 - wtW d0) + Finsupp.single 1 (wtW d0)
        have hwt_eq : ∀ d : Fin (m + 1) →₀ ℕ,
            (Finsupp.single (0 : Fin 2) (∑ i : Fin (m + 1), d i * (m - i.val)) + Finsupp.single (1 : Fin 2) (∑ i : Fin (m + 1), d i * i.val)) =
            Finsupp.single (0 : Fin 2) (m * degD d - wtW d) + Finsupp.single (1 : Fin 2) (wtW d) := by
          intro d
          have hadd : (∑ i : Fin (m + 1), d i * (m - i.val)) + wtW d = m * degD d := by
            simp only [wtW, degD, ← Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; ext i; have := i.isLt; zify [show i.val ≤ m by omega]; ring
          congr 1; congr 1; omega
        have hcoef := congrArg (MvPolynomial.coeff target) hrK
        rw [MvPolynomial.coeff_zero] at hcoef
        simp only [r, map_sum, map_smul, veronese_monomial, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial] at hcoef
        have hrc : r.coeff d0 = ∑ d ∈ p.support, if nf d = d0 then p.coeff d else 0 := by
          simp only [r, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
          congr 1; ext d; split_ifs <;> simp
        have hiff : ∀ d : Fin (m + 1) →₀ ℕ,
            (Finsupp.single 0 (m * degD (nf d) - wtW (nf d)) + Finsupp.single 1 (wtW (nf d)) = target) ↔ nf d = d0 := by
          intro d; constructor
          · intro he
            have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) he
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) he
            simp only [target, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
            have hle1 : wtW (nf d) ≤ m * degD (nf d) := by
              calc wtW (nf d) = ∑ i : Fin (m + 1), nf d i * i.val := rfl
                _ ≤ ∑ i : Fin (m + 1), nf d i * m := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by have := i.isLt; omega)
                _ = m * degD (nf d) := by rw [← Finset.sum_mul, mul_comm]
            have hle2 : wtW d0 ≤ m * degD d0 := by
              calc wtW d0 = ∑ i : Fin (m + 1), d0 i * i.val := rfl
                _ ≤ ∑ i : Fin (m + 1), d0 i * m := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by have := i.isLt; omega)
                _ = m * degD d0 := by rw [← Finset.sum_mul, mul_comm]
            have hD : degD (nf d) = degD d0 := by
              have : m * degD (nf d) = m * degD d0 := by omega
              exact Nat.eq_of_mul_eq_mul_left (by omega) this
            exact hnf_uniq (nf d) d0 hD h1 (hnfS d) (hdeq ▸ hnfS d_src)
          · intro he; rw [he]
        have hcoef' : ∑ d ∈ p.support, p.coeff d * (if nf d = d0 then (1 : k) else 0) = 0 := by
          trans ∑ d ∈ p.support, p.coeff d *
              (if Finsupp.single 0 (∑ i : Fin (m + 1), nf d i * (m - i.val)) +
                  Finsupp.single 1 (∑ i : Fin (m + 1), nf d i * i.val) = target then (1 : k) else 0)
          · refine Finset.sum_congr rfl fun d _ => ?_
            congr 1; refine if_congr ?_ rfl rfl
            exact ⟨fun h => (hwt_eq (nf d)).trans ((hiff d).mpr h), fun h => (hiff d).mp ((hwt_eq (nf d)).symm.trans h)⟩
          · exact hcoef
        have : r.coeff d0 = 0 := by rw [hrc]; simpa [mul_ite, mul_one, mul_zero] using hcoef'
        exact MvPolynomial.mem_support_iff.mp hd0 this
      · exact MvPolynomial.notMem_support_iff.mp hd0
    rw [hr0, sub_zero] at hpr; exact hpr
  -- (5) dim_k(K / polyMax * K) = m * (m - 1) / 2 and (6) minimal generating set lower bound
  let mP := polyMax k m
  let mPK : Submodule (MvPolynomial (Fin (m + 1)) k) K := mP • (⊤ : Submodule (MvPolynomial (Fin (m + 1)) k) K)
  let Q := K ⧸ (mPK.restrictScalars k)
  let mkQ : K →ₗ[k] Q := Submodule.mkQ (mPK.restrictScalars k)
  have hg_mem : ∀ q : idxType, genFn q ∈ K := fun q =>
    hIK (Ideal.subset_span (Finset.mem_coe.mpr ((hH _).mpr ⟨q, rfl⟩)))
  let gbar : idxType → Q := fun q => mkQ ⟨genFn q, hg_mem q⟩
  have hli : LinearIndependent k gbar := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne; push Not at hne
    have hsup : ((Finset.univ : Finset idxType).filter (fun q => c q ≠ 0)).Nonempty := by
      obtain ⟨q, hq⟩ := hne; exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
    -- Pick q0 maximizing gap = q.val.2.val - q.val.1.val
    obtain ⟨q0, hq0_mem, hq0_max⟩ := Finset.exists_max_image ((Finset.univ : Finset idxType).filter (fun q => c q ≠ 0))
      (fun q => q.val.2.val - q.val.1.val) hsup
    have hc0 : c q0 ≠ 0 := (Finset.mem_filter.mp hq0_mem).2
    have hmem_mPK : (⟨∑ q : idxType, c q • genFn q, K.sum_mem fun q _ => by rw [Algebra.smul_def]; exact K.mul_mem_left _ (hg_mem q)⟩ : K) ∈ mPK := by
      have : mkQ ⟨∑ q : idxType, c q • genFn q, K.sum_mem fun q _ => by rw [Algebra.smul_def]; exact K.mul_mem_left _ (hg_mem q)⟩ = 0 := by
        have hsum_eq : (⟨∑ q : idxType, c q • genFn q, K.sum_mem fun q _ => by rw [Algebra.smul_def]; exact K.mul_mem_left _ (hg_mem q)⟩ : K) =
            ∑ q : idxType, c q • ⟨genFn q, hg_mem q⟩ := by
          apply Subtype.ext; simp [AddSubmonoidClass.coe_finsetSum]
        rw [hsum_eq, map_sum]
        rw [Finset.sum_congr rfl fun q _ => map_smul mkQ (c q) ⟨genFn q, hg_mem q⟩]
        exact hc
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    -- Show coeff at d0 = single q0.1 1 + single q0.2 1 vanishes on mPK!
    have hK_deg2 : ∀ f : MvPolynomial (Fin (m + 1)) k, f ∈ K → ∀ d ∈ f.support, 2 ≤ degD d := by
      intro f hf d hd
      by_contra hlt
      have hd1 : degD d = 0 ∨ degD d = 1 := by omega
      have hf0 := congrArg (MvPolynomial.coeff (Finsupp.single 0 (∑ i : Fin (m + 1), d i * (m - i.val)) +
        Finsupp.single 1 (∑ i : Fin (m + 1), d i * i.val))) (show veroneseMap k m f = 0 from hf)
      rw [MvPolynomial.coeff_zero, ← MvPolynomial.support_sum_monomial_coeff f, map_sum, MvPolynomial.coeff_sum] at hf0
      simp_rw [veronese_monomial, MvPolynomial.coeff_monomial] at hf0
      have huniq : ∀ d' : Fin (m + 1) →₀ ℕ,
          ((Finsupp.single 0 (∑ i : Fin (m + 1), d' i * (m - i.val)) + Finsupp.single 1 (∑ i : Fin (m + 1), d' i * i.val) : Fin 2 →₀ ℕ) =
           Finsupp.single 0 (∑ i : Fin (m + 1), d i * (m - i.val)) + Finsupp.single 1 (∑ i : Fin (m + 1), d i * i.val)) →
          d' = d := by
        intro d' heq
        have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq
        have h1 := congrArg (fun x : Fin 2 →₀ ℕ => x 1) heq
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
        have hD' : m * degD d' = m * degD d := by
          have s1 : (∑ i : Fin (m + 1), d' i * (m - i.val)) + wtW d' = m * degD d' := by
            simp only [wtW, degD, ← Finset.sum_add_distrib, Finset.mul_sum]; congr 1; ext i; have := i.isLt; zify [show i.val ≤ m by omega]; ring
          have s2 : (∑ i : Fin (m + 1), d i * (m - i.val)) + wtW d = m * degD d := by
            simp only [wtW, degD, ← Finset.sum_add_distrib, Finset.mul_sum]; congr 1; ext i; have := i.isLt; zify [show i.val ≤ m by omega]; ring
          simp only [wtW] at s1 s2; omega
        have hDeq : degD d' = degD d := Nat.eq_of_mul_eq_mul_left (by omega) hD'
        rcases hd1 with h0d | h1d
        · ext i; have := Finset.sum_eq_zero_iff.mp (hDeq.trans h0d) i (Finset.mem_univ _)
          have := Finset.sum_eq_zero_iff.mp h0d i (Finset.mem_univ _); omega
        · obtain ⟨r, hr⟩ : ∃ r : Fin (m + 1), d = Finsupp.single r 1 := by
            obtain ⟨r, hr0⟩ : ∃ r : Fin (m + 1), d r ≠ 0 := by
              by_contra h; push Not at h; have : degD d = 0 := Finset.sum_eq_zero fun x _ => h x; omega
            refine ⟨r, ?_⟩; ext x
            have hle : d r ≤ degD d := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            by_cases hxr : x = r
            · subst hxr; simp; omega
            · have : d r + d x ≤ degD d := by
                have := Finset.add_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r) (Finset.mem_univ x) (Ne.symm hxr)
                exact this
              simp [Finsupp.single_eq_of_ne hxr]; omega
          obtain ⟨r', hr'⟩ : ∃ r' : Fin (m + 1), d' = Finsupp.single r' 1 := by
            obtain ⟨r', hr0'⟩ : ∃ r' : Fin (m + 1), d' r' ≠ 0 := by
              by_contra h; push Not at h; have : degD d' = 0 := Finset.sum_eq_zero fun x _ => h x; omega
            refine ⟨r', ?_⟩; ext x
            have hle : d' r' ≤ degD d' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r')
            by_cases hxr : x = r'
            · subst hxr; simp; omega
            · have hle2 : d' r' + d' x ≤ degD d' :=
                Finset.add_le_sum (f := fun i => d' i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r') (Finset.mem_univ x) (Ne.symm hxr)
              have hle2' : d' r' + d' x ≤ 1 := hle2.trans (hDeq.trans h1d).le
              rw [Finsupp.single_eq_of_ne hxr]; omega
          rw [hr, hr'] at h1 ⊢
          simp only [Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
          rw [Fin.ext h1]
      have : f.coeff d = 0 := by
        have hstep := Finset.sum_eq_single d
          (f := fun d' => if (Finsupp.single 0 (∑ i : Fin (m + 1), d' i * (m - i.val)) +
              Finsupp.single 1 (∑ i : Fin (m + 1), d' i * i.val) : Fin 2 →₀ ℕ) =
              Finsupp.single 0 (∑ i : Fin (m + 1), d i * (m - i.val)) +
              Finsupp.single 1 (∑ i : Fin (m + 1), d i * i.val) then f.coeff d' else 0)
          (fun d' _ hd' => if_neg (fun h => hd' (huniq d' h)))
          (fun h => absurd hd h)
        simp only [if_pos rfl] at hstep
        exact hstep.symm.trans hf0
      exact MvPolynomial.mem_support_iff.mp hd this
    let d0 : Fin (m + 1) →₀ ℕ := Finsupp.single q0.val.1 1 + Finsupp.single q0.val.2 1
    have hmPK_zero : ∀ x : K, x ∈ mPK → x.1.coeff d0 = 0 := by
      have hsm : ∀ (a : MvPolynomial (Fin (m + 1)) k) (b : K), a ∈ mP → (a • b).1.coeff d0 = 0 := by
        intro a b ha
        show (a * b.1).coeff d0 = 0
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        by_cases h1 : p.1 ∈ a.support
        · by_cases h2 : p.2 ∈ b.1.support
          · have hp1 : 1 ≤ degD p.1 := by
              by_contra hlt; have h0 : degD p.1 = 0 := by omega
              have hp10 : p.1 = 0 := by ext i; exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ _)
              rw [hp10] at h1
              have ha0 : a.coeff 0 = 0 := by
                have : MvPolynomial.eval (fun _ : Fin (m + 1) => (0 : k)) a = 0 := ha
                rwa [MvPolynomial.eval_zero'] at this
              exact MvPolynomial.mem_support_iff.mp h1 ha0
            have hp2 : 2 ≤ degD p.2 := hK_deg2 b.1 b.2 p.2 h2
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have hDsum : degD (p.1 + p.2) = degD d0 := congrArg degD hsum
            have hadd : degD (p.1 + p.2) = degD p.1 + degD p.2 := by
              simp only [degD, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
            have hd0D : degD d0 = 2 := by
              simp only [degD, d0, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
                Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
            omega
          · simp [MvPolynomial.notMem_support_iff.mp h2]
        · simp [MvPolynomial.notMem_support_iff.mp h1]
      intro x hx
      exact Submodule.smul_induction_on hx (fun a ha b _ => hsm a b ha)
        (fun y z hy hz => by rw [Submodule.coe_add, MvPolynomial.coeff_add, hy, hz, add_zero])
    have hc_zero := hmPK_zero _ hmem_mPK
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] at hc_zero
    have hq_hit : ∀ q : idxType, c q * (genFn q).coeff d0 = if q = q0 then c q0 else 0 := by
      intro q
      by_cases hcq : c q = 0
      · by_cases hqq : q = q0
        · subst hqq; exact absurd hcq hc0
        · simp [hcq, hqq]
      · have hgap : q.val.2.val - q.val.1.val ≤ q0.val.2.val - q0.val.1.val :=
          hq0_max q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hcq⟩)
        let ip : Fin (m + 1) := ⟨q.val.1.val + 1, by have := q.property; have := q.val.2.isLt; omega⟩
        let jm : Fin (m + 1) := ⟨q.val.2.val - 1, by have := q.property; have := q.val.2.isLt; omega⟩
        have hno2 : Finsupp.single ip 1 + Finsupp.single jm 1 ≠ d0 := by
          intro h
          have ha : 0 < (Finsupp.single q0.val.1 1 + Finsupp.single q0.val.2 1 : Fin (m + 1) →₀ ℕ) ip := by
            rw [show (Finsupp.single q0.val.1 1 + Finsupp.single q0.val.2 1 : Fin (m + 1) →₀ ℕ) = d0 from rfl, ← h]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true]; omega
          have hb : 0 < (Finsupp.single q0.val.1 1 + Finsupp.single q0.val.2 1 : Fin (m + 1) →₀ ℕ) jm := by
            rw [show (Finsupp.single q0.val.1 1 + Finsupp.single q0.val.2 1 : Fin (m + 1) →₀ ℕ) = d0 from rfl, ← h]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true]; omega
          have hwt : wtW (Finsupp.single ip 1 + Finsupp.single jm 1) = wtW d0 := congrArg wtW h
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.ext_iff] at ha hb
          have hq0p := q0.property; have hqp := q.property
          simp only [wtW, d0, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
            Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hwt
          dsimp only [ip, jm] at ha hb hwt
          split_ifs at ha hb <;> omega
        simp only [genFn, MvPolynomial.coeff_sub, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          MvPolynomial.coeff_monomial]
        have hno2' : (Finsupp.single (⟨q.val.1.val + 1, by have := q.property; have := q.val.2.isLt; omega⟩ : Fin (m + 1)) 1 +
            Finsupp.single (⟨q.val.2.val - 1, by have := q.property; have := q.val.2.isLt; omega⟩ : Fin (m + 1)) 1) ≠ d0 := hno2
        rw [if_neg hno2', sub_zero]
        by_cases hqq : q = q0
        · subst hqq; simp [d0]
        · rw [if_neg hqq, if_neg]; · simp
          intro he
          apply hqq
          have h1 : 0 < (Finsupp.single q0.val.1 1 + Finsupp.single q0.val.2 1 : Fin (m + 1) →₀ ℕ) q.val.1 := by
            rw [show (Finsupp.single q0.val.1 1 + Finsupp.single q0.val.2 1 : Fin (m + 1) →₀ ℕ) = d0 from rfl, ← he]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true]; omega
          have h2 : 0 < (Finsupp.single q0.val.1 1 + Finsupp.single q0.val.2 1 : Fin (m + 1) →₀ ℕ) q.val.2 := by
            rw [show (Finsupp.single q0.val.1 1 + Finsupp.single q0.val.2 1 : Fin (m + 1) →₀ ℕ) = d0 from rfl, ← he]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true]; omega
          have h3 : 0 < (Finsupp.single q.val.1 1 + Finsupp.single q.val.2 1 : Fin (m + 1) →₀ ℕ) q0.val.1 := by
            rw [he]; dsimp only [d0]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true]; omega
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.ext_iff] at h1 h2 h3
          have hq0p := q0.property; have hqp := q.property
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;>
            (split_ifs at h1 h2 h3 <;> omega)
    rw [Finset.sum_eq_single q0 (fun q _ hq => by rw [hq_hit q, if_neg hq]) (fun h => absurd (Finset.mem_univ q0) h),
      hq_hit q0, if_pos rfl] at hc_zero
    exact hc0 hc_zero
  -- Clean direct version of hspan_fn!
  have hspan_clean : ∀ (s : Finset (MvPolynomial (Fin (m + 1)) k)),
      Ideal.span (s : Set (MvPolynomial (Fin (m + 1)) k)) = K →
      Submodule.span k ((fun f => if h : f ∈ K then mkQ ⟨f, h⟩ else 0) '' (s : Set (MvPolynomial (Fin (m + 1)) k))) = ⊤ := by
    intro s hs
    let S := Submodule.span k ((fun f => if h : f ∈ K then mkQ ⟨f, h⟩ else 0) '' (s : Set (MvPolynomial (Fin (m + 1)) k)))
    have hmem : ∀ f : MvPolynomial (Fin (m + 1)) k, f ∈ Ideal.span (s : Set (MvPolynomial (Fin (m + 1)) k)) →
        ∀ hfK : f ∈ K, mkQ ⟨f, hfK⟩ ∈ S := by
      intro f hf
      refine Submodule.span_induction (p := fun f _ => ∀ hfK : f ∈ K, mkQ ⟨f, hfK⟩ ∈ S) ?_ ?_ ?_ ?_ hf
      · intro g hg hgK
        exact Submodule.subset_span ⟨g, hg, dif_pos hgK⟩
      · intro h0; change mkQ 0 ∈ S; rw [map_zero]; exact S.zero_mem
      · intro a b ha hb iha ihb habK
        have haK : a ∈ K := hs ▸ ha; have hbK : b ∈ K := hs ▸ hb
        change mkQ (⟨a, haK⟩ + ⟨b, hbK⟩) ∈ S
        rw [map_add]; exact S.add_mem (iha haK) (ihb hbK)
      · intro r g hg ihg hrgK
        have hgK : g ∈ K := hs ▸ hg
        let c : k := MvPolynomial.eval (fun _ : Fin (m + 1) => (0 : k)) r
        let r0 := r - MvPolynomial.C c
        have hr0 : r0 ∈ mP := by
          show MvPolynomial.eval (fun _ : Fin (m + 1) => (0 : k)) (r - MvPolynomial.C c) = 0
          simp [c]
        have heq : mkQ ⟨r * g, hrgK⟩ = c • mkQ ⟨g, hgK⟩ := by
          have hdiff : (⟨r * g, hrgK⟩ : K) - c • ⟨g, hgK⟩ = r0 • ⟨g, hgK⟩ := by
            apply Subtype.ext; simp [r0, Algebra.smul_def, sub_mul]
          have hzero : mkQ (⟨r * g, hrgK⟩ - c • ⟨g, hgK⟩) = 0 := by
            rw [hdiff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            change r0 • ⟨g, hgK⟩ ∈ mPK
            exact Submodule.smul_mem_smul hr0 Submodule.mem_top
          rw [map_sub, map_smul, sub_eq_zero] at hzero
          exact hzero
        change mkQ ⟨r * g, hrgK⟩ ∈ S
        rw [heq]; exact S.smul_mem c (ihg hgK)
    rw [eq_top_iff]; intro x _
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (mPK.restrictScalars k) x
    exact hmem y.1 (hs.symm.le y.2) y.2
  have hsp : Submodule.span k (Set.range gbar) = ⊤ := by
    have hsub : ((fun f => if h : f ∈ K then mkQ ⟨f, h⟩ else 0) '' (hankelGen k m : Set (MvPolynomial (Fin (m + 1)) k))) ⊆ Set.range gbar := by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨q, rfl⟩ := (hH _).mp (Finset.mem_coe.mp hf)
      exact ⟨q, by dsimp only; rw [dif_pos (hg_mem q)]⟩
    exact top_unique (by rw [← hspan_clean (hankelGen k m) hIK_eq]; exact Submodule.span_mono hsub)
  have hfinK : Module.finrank k Q = m * (m - 1) / 2 := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge), hcard_idx]
  have hmin : ∀ s : Finset (MvPolynomial (Fin (m + 1)) k),
      Ideal.span (s : Set (MvPolynomial (Fin (m + 1)) k)) = K → m * (m - 1) / 2 ≤ s.card := by
    intro s hs
    classical
    let img := s.image (fun f => if h : f ∈ K then mkQ ⟨f, h⟩ else 0)
    have hsp_s : Submodule.span k (img : Set Q) = ⊤ := by
      rw [Finset.coe_image]; exact hspan_clean s hs
    calc m * (m - 1) / 2 = Module.finrank k Q := hfinK.symm
      _ ≤ img.card := by
        have h := finrank_span_le_card (R := k) (s := (img : Set Q))
        rw [hsp_s, finrank_top] at h; simpa using h
      _ ≤ s.card := Finset.card_image_le
  exact ⟨hrange, hfin_m, hcard, hIK_eq, hfinK, hmin⟩

/-! ### Part 3: `A_{m-1}` cyclic quotient singularity `k[u, v, w]/(uv - w^m) ≃ₐ[k] k[X_0, X_1]^{(1, m-1)}` -/

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
private lemma am_part (k : Type) [Field k] (m : ℕ) (ζ : k) (hm : 2 ≤ m) (hζ : IsPrimitiveRoot ζ m) :
    Nonempty ((MvPolynomial (Fin 3) k ⧸ amIdeal k m) ≃ₐ[k] invSub k ζ 1 (m - 1)) ∧
    Module.finrank k (invMax k ζ 1 (m - 1)).Cotangent = 3 ∧
    Module.finrank k (amIdeal k m ⧸ ((polyMax k 2) • (⊤ : Submodule (MvPolynomial (Fin 3) k) (amIdeal k m)))) = 1 := by
  let R : Subalgebra k (MvPolynomial (Fin 2) k) := invSub k ζ 1 (m - 1)
  have hmemR : ∀ p : MvPolynomial (Fin 2) k, p ∈ R ↔ ∀ d ∈ p.support, m ∣ (d 0 + (m - 1) * d 1) := by
    intro p; simpa only [one_mul] using mem_invSub_iff hζ 1 (m - 1) p
  have hmod : ∀ a b : ℕ, m ∣ (a + (m - 1) * b) ↔ m ∣ a - b ∧ b ≤ a ∨ m ∣ b - a ∧ a ≤ b := by
    intro a b
    have hmul : (a + (m - 1) * b : ℤ) ≡ (a : ℤ) - (b : ℤ) [ZMOD m] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-(b : ℤ), by ring⟩
    constructor
    · intro ⟨q, hq⟩
      have hdvd : (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
        refine ⟨q - b, ?_⟩; zify [show 1 ≤ m by omega] at hq; linarith
      rcases le_or_gt b a with hba | hab
      · left; exact ⟨Int.natCast_dvd_natCast.mp (by rwa [Int.ofNat_sub hba]), hba⟩
      · right; obtain ⟨c, hc⟩ := hdvd
        exact ⟨Int.natCast_dvd_natCast.mp ⟨-c, by rw [Int.ofNat_sub hab.le]; linarith⟩, hab.le⟩
    · rintro (⟨⟨q, hq⟩, hba⟩ | ⟨⟨q, hq⟩, hab⟩)
      · exact ⟨q + b, by zify [show 1 ≤ m by omega, hba] at hq ⊢; linarith⟩
      · refine ⟨b - q, ?_⟩; zify [show 1 ≤ m by omega, hab] at hq
        have hqb : q ≤ b := by nlinarith
        zify [show 1 ≤ m by omega, hqb]; linarith
  let φ0 : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval ![
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m,
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ m,
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * MvPolynomial.X 1]
  have hφ0_mon : ∀ d : Fin 3 →₀ ℕ, φ0 (MvPolynomial.monomial d (1 : k)) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m * d 0 + d 2) * MvPolynomial.X 1 ^ (m * d 1 + d 2) := by
    intro d
    rw [show φ0 = MvPolynomial.aeval _ from rfl, MvPolynomial.aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      mul_pow, ← pow_mul]
    simp only [pow_add]; ring
  have hφ0_mem : ∀ p : MvPolynomial (Fin 3) k, φ0 p ∈ R := fun p => by
    rw [← MvPolynomial.support_sum_monomial_coeff p, map_sum]
    refine Subalgebra.sum_mem _ fun d _ => ?_
    rw [show MvPolynomial.monomial d (p.coeff d) = p.coeff d • MvPolynomial.monomial d 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hφ0_mon]
    refine Subalgebra.smul_mem _ ?_ _
    rw [hmemR]; intro d' hd'
    rw [← mon_eq_Xpow' (m * d 0 + d 2) (m * d 1 + d 2)] at hd'
    have hde := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
    rw [hde]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
    exact ⟨d 0 + (m - 1) * d 1 + d 2, by zify [show 1 ≤ m by omega]; ring⟩
  let φR : MvPolynomial (Fin 3) k →ₐ[k] R :=
    { toFun := fun p => ⟨φ0 p, hφ0_mem p⟩
      map_one' := Subtype.ext (map_one φ0)
      map_mul' := fun a b => Subtype.ext (map_mul φ0 a b)
      map_zero' := Subtype.ext (map_zero φ0)
      map_add' := fun a b => Subtype.ext (map_add φ0 a b)
      commutes' := fun c => Subtype.ext (φ0.commutes c) }
  have hvan : amIdeal k m ≤ RingHom.ker φR.toRingHom := by
    rw [amIdeal, Ideal.span_le]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
    apply Subtype.ext; change φ0 _ = 0
    simp only [φ0, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, mul_pow]
    ring
  let ψ : (MvPolynomial (Fin 3) k ⧸ amIdeal k m) →ₐ[k] R :=
    Ideal.Quotient.liftₐ (amIdeal k m) φR hvan
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · -- Injectivity via straightening uv ↦ w^m
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hp0 : φ0 p = 0 := congrArg Subtype.val hx
      let mkQ := Ideal.Quotient.mkₐ k (amIdeal k m)
      have huv : mkQ (MvPolynomial.X 0 * MvPolynomial.X 1) = mkQ (MvPolynomial.X 2 ^ m) := by
        rw [← sub_eq_zero, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hst : ∀ d : Fin 3 →₀ ℕ,
          ∃ q r : ℕ, (d 0 ≤ d 1 ∧ mkQ (MvPolynomial.monomial d 1) = mkQ (MvPolynomial.X 1 ^ q * MvPolynomial.X 2 ^ r) ∧
            q = d 1 - d 0 ∧ r = m * d 0 + d 2) ∨
          (d 1 ≤ d 0 ∧ mkQ (MvPolynomial.monomial d 1) = mkQ (MvPolynomial.X 0 ^ q * MvPolynomial.X 2 ^ r) ∧
            q = d 0 - d 1 ∧ r = m * d 1 + d 2) := by
        intro d
        have hd : MvPolynomial.monomial d (1 : k) = MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 := by
          have : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) := by
            ext i; fin_cases i <;> simp
          conv_lhs => rw [this]
          simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
        rcases le_or_gt (d 0) (d 1) with h01 | h10
        · refine ⟨d 1 - d 0, m * d 0 + d 2, Or.inl ⟨h01, ?_, rfl, rfl⟩⟩
          rw [hd, show (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ^ d 1 = MvPolynomial.X 1 ^ d 0 * MvPolynomial.X 1 ^ (d 1 - d 0) by
            rw [← pow_add, Nat.add_sub_cancel' h01]]
          simp only [map_mul, map_pow]
          rw [show mkQ (MvPolynomial.X 0) ^ d 0 * (mkQ (MvPolynomial.X 1) ^ d 0 * mkQ (MvPolynomial.X 1) ^ (d 1 - d 0)) * mkQ (MvPolynomial.X 2) ^ d 2 =
            (mkQ (MvPolynomial.X 0 * MvPolynomial.X 1)) ^ d 0 * mkQ (MvPolynomial.X 1) ^ (d 1 - d 0) * mkQ (MvPolynomial.X 2) ^ d 2 by
            rw [map_mul, mul_pow]; ring]
          rw [huv, map_pow, ← pow_mul]; ring
        · refine ⟨d 0 - d 1, m * d 1 + d 2, Or.inr ⟨h10.le, ?_, rfl, rfl⟩⟩
          rw [hd, show (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ^ d 0 = MvPolynomial.X 0 ^ d 1 * MvPolynomial.X 0 ^ (d 0 - d 1) by
            rw [← pow_add, Nat.add_sub_cancel' h10.le]]
          simp only [map_mul, map_pow]
          rw [show mkQ (MvPolynomial.X 0) ^ d 1 * mkQ (MvPolynomial.X 0) ^ (d 0 - d 1) * mkQ (MvPolynomial.X 1) ^ d 1 * mkQ (MvPolynomial.X 2) ^ d 2 =
            (mkQ (MvPolynomial.X 0 * MvPolynomial.X 1)) ^ d 1 * mkQ (MvPolynomial.X 0) ^ (d 0 - d 1) * mkQ (MvPolynomial.X 2) ^ d 2 by
            rw [map_mul, mul_pow]; ring]
          rw [huv, map_pow, ← pow_mul]; ring
      let nf : (Fin 3 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun d =>
        Finsupp.single 0 (m * d 0 + d 2) + Finsupp.single 1 (m * d 1 + d 2)
      let c_of : (Fin 2 →₀ ℕ) → k := fun e => ∑ d ∈ p.support, if nf d = e then p.coeff d else 0
      have hc0 : ∀ e : Fin 2 →₀ ℕ, c_of e = 0 := fun e => by
        have := congrArg (MvPolynomial.coeff e) hp0
        rw [MvPolynomial.coeff_zero, ← MvPolynomial.support_sum_monomial_coeff p, map_sum, MvPolynomial.coeff_sum] at this
        have hterm : ∀ d : Fin 3 →₀ ℕ, (φ0 (MvPolynomial.monomial d (p.coeff d))).coeff e =
            if nf d = e then p.coeff d else 0 := fun d => by
          rw [show MvPolynomial.monomial d (p.coeff d) = p.coeff d • MvPolynomial.monomial d 1 by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hφ0_mon,
            ← mon_eq_Xpow' (m * d 0 + d 2) (m * d 1 + d 2), MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
          split_ifs <;> simp
        simp_rw [hterm] at this; exact this
      let mon_of : (Fin 2 →₀ ℕ) → (MvPolynomial (Fin 3) k ⧸ amIdeal k m) := fun e =>
        if e 1 ≤ e 0 then mkQ (MvPolynomial.X 0 ^ ((e 0 - e 1) / m) * MvPolynomial.X 2 ^ e 1)
        else mkQ (MvPolynomial.X 1 ^ ((e 1 - e 0) / m) * MvPolynomial.X 2 ^ e 0)
      have hmk_eq : ∀ d : Fin 3 →₀ ℕ, mkQ (MvPolynomial.monomial d 1) = mon_of (nf d) := fun d => by
        have h0 : nf d 0 = m * d 0 + d 2 := by simp [nf, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]
        have h1 : nf d 1 = m * d 1 + d 2 := by simp [nf, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]
        obtain ⟨q, r, ⟨h01, heq, hq, hr⟩ | ⟨h10, heq, hq, hr⟩⟩ := hst d
        · rw [heq]; unfold mon_of; rw [h0, h1]
          by_cases h0eq : d 0 = d 1
          · rw [if_pos (by rw [h0eq]), show m * d 0 + d 2 - (m * d 1 + d 2) = 0 by rw [h0eq]; simp,
              Nat.zero_div, show q = 0 by omega]; simp [hr, h0eq]
          · have hlt : d 0 < d 1 := lt_of_le_of_ne h01 h0eq
            have hle_mul : m * d 0 + d 2 < m * d 1 + d 2 := by nlinarith
            rw [if_neg (not_le_of_gt hle_mul), show m * d 1 + d 2 - (m * d 0 + d 2) = m * (d 1 - d 0) by zify [h01, hle_mul.le]; ring,
              Nat.mul_div_cancel_left _ (by omega), hq, hr]
        · rw [heq]; unfold mon_of; rw [h0, h1]
          have hle_mul : m * d 1 + d 2 ≤ m * d 0 + d 2 := by nlinarith
          rw [if_pos hle_mul, show m * d 0 + d 2 - (m * d 1 + d 2) = m * (d 0 - d 1) by zify [h10, hle_mul]; ring,
            Nat.mul_div_cancel_left _ (by omega), hq, hr]
      have hcalc : mkQ p = ∑ e ∈ p.support.image nf, c_of e • mon_of e := by
        conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p, map_sum]
        have : ∑ d ∈ p.support, mkQ (MvPolynomial.monomial d (p.coeff d)) =
            ∑ d ∈ p.support, p.coeff d • mon_of (nf d) := by
          congr 1; ext d
          rw [show MvPolynomial.monomial d (p.coeff d) = p.coeff d • MvPolynomial.monomial d 1 by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hmk_eq]
        rw [this]
        have hfib := Finset.sum_fiberwise_of_maps_to (g := nf) (s := p.support)
          (t := p.support.image nf) (fun d hd => Finset.mem_image_of_mem nf hd)
          (f := fun d => p.coeff d • mon_of (nf d))
        rw [← hfib]; congr 1; ext e
        simp only [c_of, Finset.sum_smul]
        rw [Finset.sum_filter]; congr 1; ext d
        split_ifs with h <;> simp [h]
      change mkQ p = 0
      rw [hcalc]
      exact Finset.sum_eq_zero fun e _ => by rw [hc0 e, zero_smul]
    · -- Surjectivity
      rintro ⟨p, hp⟩
      rw [hmemR] at hp
      have hmon : ∀ d ∈ p.support, ∃ q : MvPolynomial (Fin 3) k, φ0 q = MvPolynomial.monomial d (p.coeff d) := by
        intro d hd
        have hdv := (hmod (d 0) (d 1)).mp (by simpa using hp d hd)
        rcases hdv with ⟨⟨t, ht⟩, hba⟩ | ⟨⟨t, ht⟩, hab⟩
        · refine ⟨p.coeff d • (MvPolynomial.X 0 ^ t * MvPolynomial.X 2 ^ d 1), ?_⟩
          rw [map_smul, map_mul, map_pow, map_pow]
          simp only [φ0, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, mul_pow, ← pow_mul]
          rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m * t) * (MvPolynomial.X 0 ^ d 1 * MvPolynomial.X 1 ^ d 1) =
              MvPolynomial.X 0 ^ (m * t + d 1) * MvPolynomial.X 1 ^ d 1 by rw [pow_add]; ring,
            show m * t + d 1 = d 0 by omega, ← mon_eq_Xpow' (d 0) (d 1)]
          have hd_eq : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1) = d := by
            ext i; fin_cases i <;> simp
          rw [hd_eq, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        · refine ⟨p.coeff d • (MvPolynomial.X 1 ^ t * MvPolynomial.X 2 ^ d 0), ?_⟩
          rw [map_smul, map_mul, map_pow, map_pow]
          simp only [φ0, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, mul_pow, ← pow_mul]
          rw [show (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (m * t) * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 0) =
              MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ (m * t + d 0) by rw [pow_add]; ring,
            show m * t + d 0 = d 1 by omega, ← mon_eq_Xpow' (d 0) (d 1)]
          have hd_eq : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1) = d := by
            ext i; fin_cases i <;> simp
          rw [hd_eq, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      choose f hf using hmon
      refine ⟨Ideal.Quotient.mk (amIdeal k m) (∑ d : p.support, f d.1 d.2), ?_⟩
      apply Subtype.ext; change φ0 _ = p
      rw [map_sum]
      calc ∑ d : p.support, φ0 (f d.1 d.2)
          = ∑ d : p.support, MvPolynomial.monomial d.1 (p.coeff d.1) := Finset.sum_congr rfl fun d _ => hf d.1 d.2
        _ = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) :=
            Finset.sum_coe_sort p.support (fun d => MvPolynomial.monomial d (p.coeff d))
        _ = p := MvPolynomial.support_sum_monomial_coeff p
  -- (2) embedding dimension of R = 3
  let mR : Ideal R := invMax k ζ 1 (m - 1)
  let mR2 : Submodule R mR := mR • (⊤ : Submodule R mR)
  let dU : Fin 2 →₀ ℕ := Finsupp.single 0 m
  let dV : Fin 2 →₀ ℕ := Finsupp.single 1 m
  let dW : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hmem_mR : ∀ p : R, p ∈ mR ↔ ∀ d ∈ p.1.support, 0 < d 0 + d 1 := by
    intro p
    change MvPolynomial.eval (fun _ : Fin 2 => (0 : k)) p.1 = 0 ↔ _
    rw [MvPolynomial.eval_zero']
    constructor
    · intro h0 d hd; by_contra h
      have : d = 0 := by ext i; fin_cases i <;> simp <;> omega
      subst this; exact MvPolynomial.mem_support_iff.mp hd h0
    · intro h; by_contra hne; have := h 0 (MvPolynomial.mem_support_iff.mpr hne); simp at this
  have hsplit : ∀ d : Fin 2 →₀ ℕ, m ∣ (d 0 + (m - 1) * d 1) → 0 < d 0 + d 1 →
      d = dU ∨ d = dV ∨ d = dW ∨
      ∃ a b : Fin 2 →₀ ℕ, a + b = d ∧ m ∣ (a 0 + (m - 1) * a 1) ∧ m ∣ (b 0 + (m - 1) * b 1) ∧
        0 < a 0 + a 1 ∧ 0 < b 0 + b 1 := by
    intro d hd hpos
    rcases (hmod (d 0) (d 1)).mp hd with ⟨⟨t, ht⟩, hba⟩ | ⟨⟨t, ht⟩, hab⟩
    · by_cases ht0 : t = 0
      · rw [ht0, mul_zero] at ht
        have h01 : d 0 = d 1 := by omega
        by_cases h1 : d 1 = 1
        · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [dW] <;> omega)))
        · refine Or.inr (Or.inr (Or.inr ⟨dW, Finsupp.single 0 (d 0 - 1) + Finsupp.single 1 (d 1 - 1), ?_, ?_, ?_, ?_, ?_⟩))
          · ext i; fin_cases i <;> simp [dW] <;> omega
          · simp [dW]; exact ⟨1, by omega⟩
          · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
            refine ⟨d 1 - 1, ?_⟩
            rw [h01, show (d 1 - 1) + (m - 1) * (d 1 - 1) = (1 + (m - 1)) * (d 1 - 1) by ring,
              show 1 + (m - 1) = m by omega]
          · simp [dW]
          · simp; omega
      · by_cases h10 : t = 1 ∧ d 1 = 0
        · have ht1 : d 0 = m := by rw [h10.1, mul_one, h10.2] at ht; omega
          exact Or.inl (by ext i; fin_cases i <;> simp [dU] <;> omega)
        · have hmd0 : m ≤ d 0 := by
            have ht1 : 1 ≤ t := by omega
            rw [show d 0 = m * t + d 1 by omega]; nlinarith
          refine Or.inr (Or.inr (Or.inr ⟨dU, Finsupp.single 0 (d 0 - m) + Finsupp.single 1 (d 1), ?_, ?_, ?_, ?_, ?_⟩))
          · ext i; fin_cases i <;> simp [dU, Finsupp.single_eq_same, Finsupp.single_eq_of_ne] <;> omega
          · simp [dU]
          · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
            refine ⟨t - 1 + d 1, ?_⟩
            have h1t : 1 ≤ t := by omega
            zify [show 1 ≤ m by omega, h1t, hmd0]; zify [hba] at ht; nlinarith
          · simp [dU, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]; omega
          · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
            by_contra hc; push Not at hc
            have h10' : d 1 = 0 := by omega
            have hd0m : d 0 = m := by omega
            have ht1' : t = 1 := by rw [hd0m, h10', Nat.sub_zero] at ht; nlinarith
            exact h10 ⟨ht1', h10'⟩
    · by_cases ht0 : t = 0
      · rw [ht0, mul_zero] at ht
        have h01 : d 0 = d 1 := by omega
        by_cases h0 : d 0 = 1
        · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [dW] <;> omega)))
        · refine Or.inr (Or.inr (Or.inr ⟨dW, Finsupp.single 0 (d 0 - 1) + Finsupp.single 1 (d 1 - 1), ?_, ?_, ?_, ?_, ?_⟩))
          · ext i; fin_cases i <;> simp [dW] <;> omega
          · simp [dW]; exact ⟨1, by omega⟩
          · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
            refine ⟨d 0 - 1, ?_⟩
            zify [show 1 ≤ m by omega, show 1 ≤ d 0 by omega, show 1 ≤ d 1 by omega]; rw [h01]; ring
          · simp [dW]
          · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]; omega
      · by_cases h10 : t = 1 ∧ d 0 = 0
        · have hd1m : d 1 = m := by rw [h10.1, h10.2, mul_one, Nat.sub_zero] at ht; exact ht
          exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [dV, h10.2, hd1m]))
        · have hmd1 : m ≤ d 1 := by
            have ht1 : 1 ≤ t := by omega
            rw [show d 1 = m * t + d 0 by omega]; nlinarith
          refine Or.inr (Or.inr (Or.inr ⟨dV, Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1 - m), ?_, ?_, ?_, ?_, ?_⟩))
          · ext i; fin_cases i <;> simp [dV] <;> omega
          · simp [dV]
          · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
            exact ⟨d 0 + (m - 1) * (t - 1), by zify [show 1 ≤ m by omega, show 1 ≤ t by omega, hmd1]; zify [hab] at ht; nlinarith⟩
          · simp [dV]; omega
          · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
            by_contra hc; push Not at hc
            have h0z : d 0 = 0 := by omega
            have hd1m : d 1 = m := by omega
            have ht1' : t = 1 := by rw [hd1m, h0z, Nat.sub_zero] at ht; nlinarith
            exact h10 ⟨ht1', h0z⟩
  let lin3 : mR →ₗ[k] (Fin 3 → k) :=
    { toFun := fun p i => match i with | 0 => p.1.1.coeff dU | 1 => p.1.1.coeff dV | 2 => p.1.1.coeff dW
      map_add' := fun p q => by funext i; fin_cases i <;> simp
      map_smul' := fun c p => by funext i; fin_cases i <;> simp }
  have hvan3 : ∀ x ∈ mR2, lin3 x = 0 := by
    have hmin_deg : ∀ a : R, a ∈ mR → ∀ d ∈ a.1.support, (d 0 = 0 ∧ m ≤ d 1) ∨ (d 1 = 0 ∧ m ≤ d 0) ∨ (1 ≤ d 0 ∧ 1 ≤ d 1) := by
      intro a ha d hd
      have hpos := (hmem_mR a).mp ha d hd
      rcases (hmod (d 0) (d 1)).mp ((hmemR a.1).mp a.2 d hd) with ⟨⟨t, ht⟩, hba⟩ | ⟨⟨t, ht⟩, hab⟩
      · by_cases h1 : d 1 = 0
        · right; left; exact ⟨h1, by
            have htne : t ≠ 0 := fun h0 => by rw [h0, mul_zero, h1, Nat.sub_zero] at ht; omega
            have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr htne
            rw [h1, Nat.sub_zero] at ht; rw [ht]; nlinarith⟩
        · right; right; exact ⟨by omega, by omega⟩
      · by_cases h0 : d 0 = 0
        · left; exact ⟨h0, by
            have htne : t ≠ 0 := fun h0' => by rw [h0', mul_zero, h0, Nat.sub_zero] at ht; omega
            have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr htne
            rw [h0, Nat.sub_zero] at ht; rw [ht]; nlinarith⟩
        · right; right; exact ⟨by omega, by omega⟩
    have hsm : ∀ (a : R) (b : mR), a ∈ mR → lin3 (a • b) = 0 := fun a b ha => by
      have hzero_at : ∀ target : Fin 2 →₀ ℕ,
          target = dU ∨ target = dV ∨ target = dW → (a.1 * b.1.1).coeff target = 0 := by
        intro target ht; rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        by_cases h1 : p.1 ∈ a.1.support
        · by_cases h2 : p.2 ∈ b.1.1.support
          · have ha' := hmin_deg a ha p.1 h1
            have hb' := hmin_deg b.1 b.2 p.2 h2
            have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hs
            have h1c := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hs
            simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1c
            rcases ht with rfl | rfl | rfl <;>
              (simp only [dU, dV, dW, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1c;
               rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
          · simp [MvPolynomial.notMem_support_iff.mp h2]
        · simp [MvPolynomial.notMem_support_iff.mp h1]
      funext i; fin_cases i
      · exact hzero_at dU (Or.inl rfl)
      · exact hzero_at dV (Or.inr (Or.inl rfl))
      · exact hzero_at dW (Or.inr (Or.inr rfl))
    intro x hx
    exact Submodule.smul_induction_on hx (fun a ha b _ => hsm a b ha)
      (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
  let φ3 : mR.Cotangent →ₗ[k] (Fin 3 → k) :=
    { toFun := fun x => Quotient.liftOn' x lin3 fun a b hab => by
        have h := hvan3 (-a + b) (QuotientAddGroup.leftRel_apply.mp hab)
        funext i
        have hi := congrFun h i
        fin_cases i <;> (
          simp only [lin3, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi ⊢
          rw [show (↑↑(-a + b) : MvPolynomial (Fin 2) k) = -(↑↑a) + ↑↑b from rfl, MvPolynomial.coeff_add, MvPolynomial.coeff_neg] at hi
          exact neg_add_eq_zero.mp hi)
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := mR.toCotangent_surjective x
        obtain ⟨b, rfl⟩ := mR.toCotangent_surjective y
        exact map_add lin3 a b
      map_smul' := fun c x => by
        obtain ⟨a, rfl⟩ := mR.toCotangent_surjective x
        exact map_smul lin3 c a }
  have hbij3 : Function.Bijective φ3 := by
    have hUVWm : ∀ (e : Fin 2 →₀ ℕ), e = dU ∨ e = dV ∨ e = dW →
        ∃ x : mR, x.1.1 = MvPolynomial.monomial e (1 : k) := by
      rintro e (rfl | rfl | rfl)
      · refine ⟨⟨⟨MvPolynomial.monomial dU 1, (hmemR _).mpr fun d hd => by
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]; simp [dU]⟩,
          (hmem_mR _).mpr fun d hd => by rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]; simp [dU]; omega⟩, rfl⟩
      · refine ⟨⟨⟨MvPolynomial.monomial dV 1, (hmemR _).mpr fun d hd => by
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]; simp [dV]⟩,
          (hmem_mR _).mpr fun d hd => by rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]; simp [dV]; omega⟩, rfl⟩
      · refine ⟨⟨⟨MvPolynomial.monomial dW 1, (hmemR _).mpr fun d hd => by
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]; simp [dW]; exact ⟨1, by omega⟩⟩,
          (hmem_mR _).mpr fun d hd => by rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]; simp [dW]⟩, rfl⟩
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨p, rfl⟩ := mR.toCotangent_surjective x
      rw [LinearMap.mem_ker] at hx
      change lin3 p = 0 at hx
      have hmR2_le : ∀ z ∈ mR2, z.1 ∈ mR ^ 2 := fun z hz =>
        Submodule.smul_induction_on hz
          (fun a ha b _ => by rw [pow_two]; exact Ideal.mul_mem_mul ha b.2)
          (fun y w hy hw => Submodule.add_mem _ hy hw)
      rw [Ideal.toCotangent_eq_zero]; apply hmR2_le
      have hterm : ∀ d ∈ p.1.1.support, ∃ q : mR, q.1.1 = MvPolynomial.monomial d (p.1.1.coeff d) ∧ q ∈ mR2 := by
        intro d hd
        rcases hsplit d ((hmemR p.1.1).mp p.1.2 d hd) ((hmem_mR p.1).mp p.2 d hd) with rfl | rfl | rfl | ⟨a, b, hab, ha, hb, hpa, hpb⟩
        · exact absurd (congrFun hx 0) (MvPolynomial.mem_support_iff.mp hd)
        · exact absurd (congrFun hx 1) (MvPolynomial.mem_support_iff.mp hd)
        · exact absurd (congrFun hx 2) (MvPolynomial.mem_support_iff.mp hd)
        · let aR : R := ⟨MvPolynomial.monomial a 1, (hmemR _).mpr fun d' hd' => by rwa [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')]⟩
          let bR : R := ⟨MvPolynomial.monomial b (p.1.1.coeff d), (hmemR _).mpr fun d' hd' => by rwa [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')]⟩
          have haM : aR ∈ mR := (hmem_mR aR).mpr fun d' hd' => by rwa [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')]
          have hbM : bR ∈ mR := (hmem_mR bR).mpr fun d' hd' => by rwa [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')]
          refine ⟨aR • ⟨bR, hbM⟩, ?_, Submodule.smul_mem_smul haM trivial⟩
          show MvPolynomial.monomial a 1 * MvPolynomial.monomial b (p.1.1.coeff d) = _
          rw [MvPolynomial.monomial_mul, one_mul, hab]
      classical
      choose f hf_eq hf_mem using hterm
      have hpeq : p = ∑ d : p.1.1.support, f d.1 d.2 := by
        apply Subtype.ext; apply Subtype.ext; ext u
        trans (∑ d ∈ p.1.1.support, MvPolynomial.monomial d (p.1.1.coeff d)).coeff u
        · exact congrArg (MvPolynomial.coeff u) (MvPolynomial.support_sum_monomial_coeff p.1.1).symm
        · simp only [AddSubmonoidClass.coe_finset_sum, MvPolynomial.coeff_sum]
          rw [← Finset.sum_attach p.1.1.support]
          exact Finset.sum_congr rfl fun d _ => congrArg (MvPolynomial.coeff u) (hf_eq d.1 d.2).symm
      rw [hpeq]; exact Submodule.sum_mem mR2 fun d _ => hf_mem d.1 d.2
    · intro w
      obtain ⟨uR, huR⟩ := hUVWm dU (Or.inl rfl)
      obtain ⟨vR, hvR⟩ := hUVWm dV (Or.inr (Or.inl rfl))
      obtain ⟨wR, hwR⟩ := hUVWm dW (Or.inr (Or.inr rfl))
      refine ⟨mR.toCotangent (w 0 • uR + w 1 • vR + w 2 • wR), ?_⟩
      change lin3 (w 0 • uR + w 1 • vR + w 2 • wR) = w
      funext i
      have hUV : dU ≠ dV := fun h => by have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [dU, dV] at this; omega
      have hUW : dU ≠ dW := fun h => by have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [dU, dW] at this
      have hVW : dV ≠ dW := fun h => by have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [dV, dW] at this
      fin_cases i <;> simp [lin3, huR, hvR, hwR, MvPolynomial.coeff_monomial, hUV, hUV.symm, hUW, hUW.symm, hVW, hVW.symm]
  have hfin3 : Module.finrank k mR.Cotangent = 3 := by
    simpa [Module.finrank_fin_fun] using (LinearEquiv.ofBijective φ3 hbij3).finrank_eq
  -- (3) dim_k (amIdeal / polyMax 2 * amIdeal) = 1
  let gA : MvPolynomial (Fin 3) k := MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ m
  have hgA_mem : gA ∈ amIdeal k m := Ideal.subset_span rfl
  let mA := polyMax k 2
  let mAA : Submodule (MvPolynomial (Fin 3) k) (amIdeal k m) := mA • (⊤ : Submodule (MvPolynomial (Fin 3) k) (amIdeal k m))
  let QA := amIdeal k m ⧸ (mAA.restrictScalars k)
  let mkQA : amIdeal k m →ₗ[k] QA := Submodule.mkQ (mAA.restrictScalars k)
  let f1 : Fin 1 → QA := fun _ => mkQA ⟨gA, hgA_mem⟩
  have hli1 : LinearIndependent k f1 := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    simp only [Fin.sum_univ_one, f1] at hc
    have hmem : c 0 • (⟨gA, hgA_mem⟩ : amIdeal k m) ∈ mAA := by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
      exact hc
    let d01 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hvanA : ∀ x : amIdeal k m, x ∈ mAA → x.1.coeff d01 = 0 := by
      have hsm : ∀ (r : MvPolynomial (Fin 3) k) (b : amIdeal k m), r ∈ mA → (r • b).1.coeff d01 = 0 := by
        intro r b hr
        have hb_deg : ∀ d ∈ b.1.support, 2 ≤ ∑ j : Fin 3, d j := by
          intro d hd
          obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp b.2
          have hsub : b.1 = s * gA := hs.symm
          rw [hsub] at hd
          obtain ⟨p1, _, p2, hp2, hsum⟩ := Finset.mem_add.mp (MvPolynomial.support_mul s gA hd)
          have hp2_ge : 2 ≤ ∑ j : Fin 3, p2 j := by
            have h2 := Finset.mem_union.mp (Finsupp.support_sub hp2)
            rcases h2 with hx | hz
            · have : p2 = Finsupp.single 0 1 + Finsupp.single 1 1 := by
                change p2 ∈ (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) k).support at hx
                rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) * MvPolynomial.X 1 = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : k) by
                  simp [MvPolynomial.X, MvPolynomial.monomial_mul]] at hx
                exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx)
              subst this; simp [Fin.sum_univ_three]
            · have : p2 = Finsupp.single 2 m := by
                rw [MvPolynomial.X_pow_eq_monomial] at hz
                exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hz)
              subst this; simp [Fin.sum_univ_three]; omega
          calc 2 ≤ ∑ j : Fin 3, p2 j := hp2_ge
            _ ≤ ∑ j : Fin 3, (p1 j + p2 j) := Finset.sum_le_sum fun j _ => Nat.le_add_left _ _
            _ = ∑ j : Fin 3, d j := by congr 1; ext j; exact congrArg (fun f : Fin 3 →₀ ℕ => f j) hsum
        show (r * b.1).coeff d01 = 0
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        by_cases h1 : p.1 ∈ r.support
        · by_cases h2 : p.2 ∈ b.1.support
          · have hr1 : 1 ≤ ∑ j : Fin 3, p.1 j := by
              by_contra hlt; have h0 : ∑ j : Fin 3, p.1 j = 0 := by omega
              have hp0 : p.1 = 0 := by ext j; exact Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ _)
              rw [hp0] at h1
              have : MvPolynomial.eval (fun _ : Fin 3 => (0 : k)) r = 0 := hr
              rw [MvPolynomial.eval_zero'] at this
              exact MvPolynomial.mem_support_iff.mp h1 this
            have hb2 := hb_deg p.2 h2
            have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have htot : (∑ j : Fin 3, p.1 j) + (∑ j : Fin 3, p.2 j) = 2 := by
              rw [← Finset.sum_add_distrib]
              trans ∑ j : Fin 3, d01 j
              · congr 1; ext j; exact congrArg (fun f : Fin 3 →₀ ℕ => f j) hs
              · simp [d01, Fin.sum_univ_three]
            omega
          · simp [MvPolynomial.notMem_support_iff.mp h2]
        · simp [MvPolynomial.notMem_support_iff.mp h1]
      intro x hx
      exact Submodule.smul_induction_on hx (fun r hr b _ => hsm r b hr)
        (fun y z hy hz => by rw [Submodule.coe_add, MvPolynomial.coeff_add, hy, hz, add_zero])
    have hc0 := hvanA _ hmem
    have hcoeff_gA : gA.coeff d01 = 1 := by
      simp only [gA, MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial,
        show (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) * MvPolynomial.X 1 = MvPolynomial.monomial d01 1 by
          simp [d01, MvPolynomial.X, MvPolynomial.monomial_mul],
        MvPolynomial.coeff_monomial]
      simp only [ite_true]
      rw [if_neg (by intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp [d01] at this)]; ring
    simpa [hcoeff_gA] using hc0
  have hsp1 : Submodule.span k (Set.range f1) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (mAA.restrictScalars k) x
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp y.2
    let c0 : k := MvPolynomial.eval (fun _ : Fin 3 => (0 : k)) s
    have hdiff : y - c0 • ⟨gA, hgA_mem⟩ = (s - MvPolynomial.C c0) • ⟨gA, hgA_mem⟩ := by
      apply Subtype.ext; change y.1 - c0 • gA = (s - MvPolynomial.C c0) * gA
      rw [← hs, sub_mul, MvPolynomial.smul_eq_C_mul]
    have hs0 : s - MvPolynomial.C c0 ∈ mA := by
      show MvPolynomial.eval (fun _ : Fin 3 => (0 : k)) (s - MvPolynomial.C c0) = 0; simp [c0]
    have heq : mkQA y = c0 • f1 0 := by
      have : mkQA (y - c0 • ⟨gA, hgA_mem⟩) = 0 := by
        rw [hdiff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change (s - MvPolynomial.C c0) • ⟨gA, hgA_mem⟩ ∈ mAA
        exact Submodule.smul_mem_smul hs0 Submodule.mem_top
      rw [map_sub, map_smul, sub_eq_zero] at this; exact this
    rw [heq]; exact Submodule.smul_mem _ c0 (Submodule.subset_span ⟨0, rfl⟩)
  have hfin1 : Module.finrank k QA = 1 := by
    simpa using Module.finrank_eq_card_basis (Module.Basis.mk hli1 hsp1.ge)
  exact ⟨⟨AlgEquiv.ofBijective ψ hψ_bij⟩, hfin3, hfin1⟩

end OMAMo510306Proof

theorem OMA.solution : type_of% @OMA.S_mo_510306.main :=
  ⟨fun k _ m ζ hm hζ => OMAMo510306Proof.veronese_part k m ζ hm hζ,
   fun k _ m ζ hm hζ => by
     obtain ⟨⟨e⟩, h3, h1⟩ := OMAMo510306Proof.am_part k m ζ hm hζ
     exact ⟨⟨e⟩, h3, h1⟩,
   fun e he =>
     ⟨OMAMo510306Proof.rat_betti_poly e he,
      by rw [one_mul, Nat.choose_two_right]; congr 2⟩,
   fun e he => OMAMo510306Proof.ell_betti_poly e he⟩
