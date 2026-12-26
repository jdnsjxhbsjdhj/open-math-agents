import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of the minor-arc short-interval L1 bound for the Liouville function.
Uses dualization to a Lipschitz weight W, Turan-Kubilius prime-factor replacement,
dyadic block Cauchy-Schwarz, and geometric series bounds on minor arcs.
-/

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H1

open Finset Filter
open scoped ComplexConjugate

noncomputable def efn (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

lemma norm_efn (t : ℝ) : ‖efn t‖ = 1 := by
  simpa [efn] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

lemma efn_add (t₁ t₂ : ℝ) : efn (t₁ + t₂) = efn t₁ * efn t₂ := by
  simp only [efn, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma efn_nat_mul (t : ℝ) (k : ℕ) : efn (t * k) = (efn t) ^ k := by
  simp only [efn, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma efn_sub_int (t : ℝ) (a : ℤ) : efn (t - a) = efn t := by
  rw [sub_eq_add_neg, efn_add]
  have h1 : efn (-a) = 1 := by
    simp only [efn]
    have h := Complex.exp_int_mul_two_pi_mul_I (-a)
    convert h using 2
    push_cast
    ring
  rw [h1, mul_one]

lemma norm_liouville_le_one (n : ℕ) : ‖(ArithmeticFunction.liouville n : ℂ)‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n) with h | h <;> simp [h]

lemma liouville_prime_mul (p k : ℕ) (hp : p.Prime) :
    (ArithmeticFunction.liouville (p * k) : ℂ) = -(ArithmeticFunction.liouville k : ℂ) := by
  rw [ArithmeticFunction.liouville_apply_mul,
    ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]
  norm_num

lemma sqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

lemma ico_primes_biUnion (J : ℕ) :
    (Ico 2 (2 ^ J * 2)).filter Nat.Prime =
      (range J).biUnion (fun j => (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime) := by
  ext p
  simp only [mem_biUnion, mem_range, mem_filter, mem_Ico]
  constructor
  · intro hp
    have h2p : 2 ≤ p := hp.1.1
    have hp2 : p < 2 ^ J * 2 := hp.1.2
    have hex : ∃ j < J, 2 ^ j * 2 ≤ p ∧ p < 2 * (2 ^ j * 2) := by
      clear hp2
      induction J with
      | zero => omega
      | succ J' ih =>
        by_cases hlt : p < 2 ^ J' * 2
        · obtain ⟨j, hj1, hj2⟩ := ih ⟨⟨h2p, hlt⟩, hp.2⟩
          exact ⟨j, Nat.lt_succ_of_lt hj1, hj2⟩
        · refine ⟨J', Nat.lt_succ_self J', ?_, ?_⟩
          · omega
          · have hpow : 2 ^ (J' + 1) * 2 = 2 * (2 ^ J' * 2) := by ring
            omega
    obtain ⟨j, hj1, hj2, hj3⟩ := hex
    exact ⟨j, hj1, ⟨⟨hj2, hj3⟩, hp.2⟩⟩
  · rintro ⟨j, hj, ⟨hj1, hj2⟩, hp⟩
    refine ⟨⟨?_, ?_⟩, hp⟩
    · have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
      have hpow : 2 * (2 ^ j * 2) = 2 ^ (j + 1) * 2 := by ring
      omega

lemma ico_primes_disjoint (J : ℕ) :
    Set.PairwiseDisjoint (↑(range J) : Set ℕ)
      (fun j => (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_filter, mem_Ico] at hp₁ hp₂
  rcases lt_or_gt_of_ne hne with h | h
  · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) h
    omega
  · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) h
    omega

lemma exists_dyadic_primes_sum_ge (B : ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ B ≤ ∑ p ∈ (Ico 2 (2 ^ J * 2)).filter Nat.Prime, (1 : ℝ) / p := by
  by_contra hcon
  push Not at hcon
  have hbound : ∀ N : ℕ,
      ∑ n ∈ range N, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n ≤ max B 0 := by
    intro N
    have hJ : N ≤ 2 ^ (max N 1) * 2 := by
      have h1 : N ≤ 2 ^ (max N 1) :=
        (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left N 1))
      omega
    have hsub : (range N).filter Nat.Prime ⊆ (Ico 2 (2 ^ (max N 1) * 2)).filter Nat.Prime := by
      intro p hp
      rw [mem_filter, mem_range] at hp
      rw [mem_filter, mem_Ico]
      exact ⟨⟨hp.2.two_le, hp.1.trans_le hJ⟩, hp.2⟩
    have hsum_eq :
        ∑ n ∈ range N, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n =
          ∑ p ∈ (range N).filter Nat.Prime, (1 : ℝ) / p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n.Prime <;> simp [Set.indicator, hn]
    rw [hsum_eq]
    calc
      ∑ p ∈ (range N).filter Nat.Prime, (1 : ℝ) / p
          ≤ ∑ p ∈ (Ico 2 (2 ^ (max N 1) * 2)).filter Nat.Prime, (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ B := (hcon (max N 1) (le_max_right N 1)).le
      _ ≤ max B 0 := le_max_left B 0
  have hsum := summable_of_sum_range_le
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n) hbound
  exact not_summable_one_div_on_primes hsum

lemma sum_Ioc_dvd_count (M p : ℕ) (hp : 0 < p) :
    (∑ n ∈ Ioc 0 M, if p ∣ n then (1 : ℝ) else 0) = ((M / p : ℕ) : ℝ) := by
  have hfilter :
      (∑ n ∈ Ioc 0 M, if p ∣ n then (1 : ℝ) else 0) =
        (((Ioc 0 M).filter (fun n => p ∣ n)).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hfilter]
  congr 1
  rw [show M / p = (Ioc 0 (M / p)).card by simp]
  symm
  refine Finset.card_bij (fun k _ => p * k) ?_ ?_ ?_
  · intro k hk
    rw [mem_Ioc] at hk
    rw [mem_filter, mem_Ioc]
    refine ⟨⟨Nat.mul_pos hp hk.1, (Nat.mul_le_mul_left p hk.2).trans (Nat.mul_div_le M p)⟩,
      dvd_mul_right p k⟩
  · intro k₁ _ k₂ _ h
    exact mul_left_cancel₀ hp.ne' h
  · intro n hn
    rw [mem_filter, mem_Ioc] at hn
    rcases hn.2 with ⟨k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    rw [mem_Ioc]
    refine ⟨?_, (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_comm p k ▸ hn.1.2)⟩
    by_contra hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hn

lemma sum_Ioc_mul_dvd_count (M p₁ p₂ : ℕ) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    (∑ n ∈ Ioc 0 M, (if p₁ ∣ n then (1 : ℝ) else 0) * (if p₂ ∣ n then (1 : ℝ) else 0)) =
      ((M / (p₁ * p₂) : ℕ) : ℝ) := by
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have heq :
      (∑ n ∈ Ioc 0 M, (if p₁ ∣ n then (1 : ℝ) else 0) * (if p₂ ∣ n then (1 : ℝ) else 0)) =
        ∑ n ∈ Ioc 0 M, if (p₁ * p₂) ∣ n then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro n _
    by_cases h1 : p₁ ∣ n <;> by_cases h2 : p₂ ∣ n
    · have h12 : (p₁ * p₂) ∣ n := hcop.mul_dvd_of_dvd_of_dvd h1 h2
      simp [h1, h2, h12]
    · have h12 : ¬ ((p₁ * p₂) ∣ n) := fun h => h2 ((dvd_mul_left p₂ p₁).trans h)
      simp [h1, h2, h12]
    · have h12 : ¬ ((p₁ * p₂) ∣ n) := fun h => h1 ((dvd_mul_right p₁ p₂).trans h)
      simp [h1, h2, h12]
    · have h12 : ¬ ((p₁ * p₂) ∣ n) := fun h => h1 ((dvd_mul_right p₁ p₂).trans h)
      simp [h1, h2, h12]
  rw [heq]
  exact sum_Ioc_dvd_count M (p₁ * p₂) (Nat.mul_pos hp₁.pos hp₂.pos)

lemma turan_kubilius_primes (Pset : Finset ℕ) (hPset : ∀ p ∈ Pset, p.Prime)
    (M_N : ℕ) (hM : 2 * Pset.card ≤ M_N) (hpos : 0 < M_N) :
    let S : ℝ := ∑ p ∈ Pset, (1 : ℝ) / p
    ∑ n ∈ Ioc 0 M_N, |S - ∑ p ∈ Pset, (if p ∣ n then (1 : ℝ) else 0)| ≤
      (M_N : ℝ) * Real.sqrt (2 * S) := by
  intro S
  let ω (n : ℕ) : ℝ := ∑ p ∈ Pset, if p ∣ n then (1 : ℝ) else 0
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
  have h1 : (M_N : ℝ) * S - (Pset.card : ℝ) ≤ ∑ n ∈ Ioc 0 M_N, ω n := by
    calc
      (M_N : ℝ) * S - (Pset.card : ℝ) = ∑ p ∈ Pset, ((M_N : ℝ) / (p : ℝ) - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ ∑ p ∈ Pset, ((M_N / p : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hPset p hp).pos
        have hlt : (M_N : ℝ) / (p : ℝ) < ((M_N / p : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hp_pos]
          have hmod : M_N < (M_N / p + 1) * p := by
            have := Nat.div_add_mod M_N p
            have := Nat.mod_lt M_N (hPset p hp).pos
            nlinarith
          exact_mod_cast hmod
        linarith
      _ = ∑ p ∈ Pset, ∑ n ∈ Ioc 0 M_N, if p ∣ n then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        exact (sum_Ioc_dvd_count M_N p (hPset p hp).pos).symm
      _ = ∑ n ∈ Ioc 0 M_N, ω n := Finset.sum_comm
  have h2 : ∑ n ∈ Ioc 0 M_N, ω n ^ 2 ≤ (M_N : ℝ) * S + (M_N : ℝ) * S ^ 2 := by
    have hsq_eq : ∀ n : ℕ, ω n ^ 2 =
        (∑ p ∈ Pset, if p ∣ n then (1 : ℝ) else 0) +
          ∑ p₁ ∈ Pset, ∑ p₂ ∈ Pset.erase p₁,
            (if p₁ ∣ n then (1 : ℝ) else 0) * (if p₂ ∣ n then (1 : ℝ) else 0) := by
      intro n
      rw [pow_two, Finset.sum_mul]
      have hsplit : ∀ p₁ ∈ Pset,
          (if p₁ ∣ n then (1 : ℝ) else 0) * (∑ p₂ ∈ Pset, if p₂ ∣ n then (1 : ℝ) else 0) =
            (if p₁ ∣ n then (1 : ℝ) else 0) +
              ∑ p₂ ∈ Pset.erase p₁,
                (if p₁ ∣ n then (1 : ℝ) else 0) * (if p₂ ∣ n then (1 : ℝ) else 0) := by
        intro p₁ hp₁
        rw [Finset.mul_sum, ← Finset.add_sum_erase Pset _ hp₁]
        congr 1
        by_cases hd : p₁ ∣ n <;> simp [hd]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp_rw [hsq_eq, Finset.sum_add_distrib]
    have hdiag : ∑ n ∈ Ioc 0 M_N, ∑ p ∈ Pset, (if p ∣ n then (1 : ℝ) else 0) ≤ (M_N : ℝ) * S := by
      rw [Finset.sum_comm]
      calc
        ∑ p ∈ Pset, ∑ n ∈ Ioc 0 M_N, (if p ∣ n then (1 : ℝ) else 0)
            = ∑ p ∈ Pset, ((M_N / p : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact sum_Ioc_dvd_count M_N p (hPset p hp).pos
        _ ≤ ∑ p ∈ Pset, (M_N : ℝ) / (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact Nat.cast_div_le
        _ = (M_N : ℝ) * S := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          ring
    have hoff :
        ∑ n ∈ Ioc 0 M_N, ∑ p₁ ∈ Pset, ∑ p₂ ∈ Pset.erase p₁,
          (if p₁ ∣ n then (1 : ℝ) else 0) * (if p₂ ∣ n then (1 : ℝ) else 0) ≤
            (M_N : ℝ) * S ^ 2 := by
      rw [Finset.sum_comm]
      have hswap :
          (∑ p₁ ∈ Pset, ∑ n ∈ Ioc 0 M_N, ∑ p₂ ∈ Pset.erase p₁,
            (if p₁ ∣ n then (1 : ℝ) else 0) * (if p₂ ∣ n then (1 : ℝ) else 0)) =
            ∑ p₁ ∈ Pset, ∑ p₂ ∈ Pset.erase p₁, ∑ n ∈ Ioc 0 M_N,
              (if p₁ ∣ n then (1 : ℝ) else 0) * (if p₂ ∣ n then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro p₁ _
        exact Finset.sum_comm
      rw [hswap]
      calc
        ∑ p₁ ∈ Pset, ∑ p₂ ∈ Pset.erase p₁, ∑ n ∈ Ioc 0 M_N,
            (if p₁ ∣ n then (1 : ℝ) else 0) * (if p₂ ∣ n then (1 : ℝ) else 0)
            = ∑ p₁ ∈ Pset, ∑ p₂ ∈ Pset.erase p₁, ((M_N / (p₁ * p₂) : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro p₁ hp₁
          apply Finset.sum_congr rfl
          intro p₂ hp₂
          have hne : p₁ ≠ p₂ := (Finset.mem_erase.mp hp₂).1.symm
          exact sum_Ioc_mul_dvd_count M_N p₁ p₂ (hPset p₁ hp₁) (hPset p₂ (Finset.mem_of_mem_erase hp₂)) hne
        _ ≤ ∑ p₁ ∈ Pset, ∑ p₂ ∈ Pset.erase p₁, (M_N : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) := by
          apply Finset.sum_le_sum
          intro p₁ _
          apply Finset.sum_le_sum
          intro p₂ _
          exact_mod_cast Nat.cast_div_le (m := M_N) (n := p₁ * p₂)
        _ ≤ ∑ p₁ ∈ Pset, ∑ p₂ ∈ Pset, (M_N : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) := by
          apply Finset.sum_le_sum
          intro p₁ _
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p₁ Pset) (fun _ _ _ => by positivity)
        _ = (M_N : ℝ) * S ^ 2 := by
          rw [pow_two]
          dsimp only [S]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p₁ _
          apply Finset.sum_congr rfl
          intro p₂ _
          ring
    linarith
  have hvar : ∑ n ∈ Ioc 0 M_N, (S - ω n) ^ 2 ≤ 2 * (M_N : ℝ) * S := by
    have hexpand : ∑ n ∈ Ioc 0 M_N, (S - ω n) ^ 2 =
        ((Ioc 0 M_N).card : ℝ) * S ^ 2 - 2 * S * (∑ n ∈ Ioc 0 M_N, ω n) +
          ∑ n ∈ Ioc 0 M_N, ω n ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    rw [hexpand, Nat.card_Ioc]
    simp only [tsub_zero]
    have hcard : (Pset.card : ℝ) ≤ (M_N : ℝ) / 2 := by
      have : (2 * Pset.card : ℝ) ≤ (M_N : ℝ) := by exact_mod_cast hM
      linarith
    have hcross : 2 * S * ((M_N : ℝ) * S - (Pset.card : ℝ)) ≤ 2 * S * (∑ n ∈ Ioc 0 M_N, ω n) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Ioc 0 M_N) (fun _ => (1 : ℝ)) (fun n => |S - ω n|)
  simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  calc
    ∑ n ∈ Ioc 0 M_N, |S - ω n|
        ≤ √(M_N : ℝ) * √(∑ n ∈ Ioc 0 M_N, (S - ω n) ^ 2) := hcs
    _ ≤ √(M_N : ℝ) * √(2 * (M_N : ℝ) * S) := by
      gcongr
    _ = (M_N : ℝ) * √(2 * S) := by
      rw [show 2 * (M_N : ℝ) * S = (M_N : ℝ) * (2 * S) by ring,
        Real.sqrt_mul (by positivity), ← mul_assoc, Real.mul_self_sqrt (by positivity)]

lemma dual_sum_rewrite (N m b : ℕ) (α : ℝ) :
    let Sx : ℕ → ℂ := fun x =>
      ∑ r ∈ range (2 * m), (ArithmeticFunction.liouville (b + x + r + 1) : ℂ) * efn (α * r)
    let u : ℕ → ℂ := fun x =>
      if Sx x = 0 then 0 else (star (Sx x) / (‖Sx x‖ : ℂ)) * efn (-(α * ((b + x + 1 : ℕ) : ℝ)))
    let W : ℕ → ℂ := fun n =>
      ∑ x ∈ range N, if b + x + 1 ≤ n ∧ n < b + x + 2 * m + 1 then u x else 0
    (∑ x ∈ range N, (‖Sx x‖ : ℂ)) =
      ∑ n ∈ Ico (b + 1) (b + N + 2 * m), (ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n := by
  intro Sx u W
  have hterm : ∀ x ∈ range N,
      (‖Sx x‖ : ℂ) = ∑ r ∈ range (2 * m),
        (ArithmeticFunction.liouville (b + x + r + 1) : ℂ) * efn (α * ((b + x + r + 1 : ℕ) : ℝ)) * u x := by
    intro x _
    by_cases hx : Sx x = 0
    · simp [u, hx]
    · have hnorm_ne : (‖Sx x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
      have hefn_sum : ∀ r : ℕ,
          efn (α * ((b + x + r + 1 : ℕ) : ℝ)) * efn (-(α * ((b + x + 1 : ℕ) : ℝ))) = efn (α * r) := by
        intro r
        rw [← efn_add]
        congr 1
        push_cast
        ring
      calc
        (‖Sx x‖ : ℂ) = (star (Sx x) / (‖Sx x‖ : ℂ)) * Sx x := by
          have hsq : star (Sx x) * Sx x = (‖Sx x‖ : ℂ) * (‖Sx x‖ : ℂ) := by
            simpa [sq] using (RCLike.conj_mul (Sx x))
          rw [div_mul_eq_mul_div, hsq, mul_div_cancel_right₀ _ hnorm_ne]
        _ = ∑ r ∈ range (2 * m),
            (star (Sx x) / (‖Sx x‖ : ℂ)) * ((ArithmeticFunction.liouville (b + x + r + 1) : ℂ) * efn (α * r)) := by
          simp only [Sx, Finset.mul_sum]
        _ = ∑ r ∈ range (2 * m),
            (ArithmeticFunction.liouville (b + x + r + 1) : ℂ) * efn (α * ((b + x + r + 1 : ℕ) : ℝ)) * u x := by
          apply Finset.sum_congr rfl
          intro r _
          simp only [u, if_neg hx]
          rw [← hefn_sum r]
          ring
  rw [Finset.sum_congr rfl hterm]
  have hr_eq : ∀ x ∈ range N,
      (∑ r ∈ range (2 * m),
        (ArithmeticFunction.liouville (b + x + r + 1) : ℂ) * efn (α * ((b + x + r + 1 : ℕ) : ℝ)) * u x) =
      ∑ n ∈ Ico (b + 1) (b + N + 2 * m),
        (ArithmeticFunction.liouville n : ℂ) * efn (α * n) *
          (if b + x + 1 ≤ n ∧ n < b + x + 2 * m + 1 then u x else 0) := by
    intro x hx
    rw [Finset.mem_range] at hx
    have hsplit :
        (∑ n ∈ Ico (b + 1) (b + N + 2 * m),
          (ArithmeticFunction.liouville n : ℂ) * efn (α * n) *
            (if b + x + 1 ≤ n ∧ n < b + x + 2 * m + 1 then u x else 0)) =
          ∑ n ∈ Ico (b + x + 1) (b + x + 2 * m + 1),
            (ArithmeticFunction.liouville n : ℂ) * efn (α * n) * u x := by
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      have hfilt : (Ico (b + 1) (b + N + 2 * m)).filter (fun n => b + x + 1 ≤ n ∧ n < b + x + 2 * m + 1) =
          Ico (b + x + 1) (b + x + 2 * m + 1) := by
        ext n
        simp only [mem_filter, mem_Ico]
        omega
      rw [hfilt]
    rw [hsplit]
    have hshift : b + x + 2 * m + 1 = (b + x + 1) + 2 * m := by ring
    rw [hshift, Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]
    apply Finset.sum_congr rfl
    intro r _
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [Finset.sum_congr rfl hr_eq, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp only [W, Finset.mul_sum]

lemma W_support_and_bounds (N m b : ℕ) (u : ℕ → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    let W : ℕ → ℂ := fun n =>
      ∑ x ∈ range N, if b + x + 1 ≤ n ∧ n < b + x + 2 * m + 1 then u x else 0
    (∀ n, n < b + 1 ∨ b + N + 2 * m ≤ n → W n = 0) ∧
      (∀ n, ‖W n‖ ≤ 2 * (m : ℝ)) ∧
      (∀ n h, ‖W (n + h) - W n‖ ≤ 2 * (h : ℝ)) := by
  intro W
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    apply Finset.sum_eq_zero
    intro x hx
    rw [mem_range] at hx
    have hfalse : ¬ (b + x + 1 ≤ n ∧ n < b + x + 2 * m + 1) := by omega
    rw [if_neg hfalse]
  · intro n
    let A := (range N).filter (fun x => b + x + 1 ≤ n ∧ n < b + x + 2 * m + 1)
    have hW : W n = ∑ x ∈ A, u x := by
      simp [W, A, Finset.sum_filter]
    rw [hW]
    have hcard : A.card ≤ 2 * m := by
      calc
        A.card ≤ (Ico n (n + 2 * m)).card := by
          apply Finset.card_le_card_of_injOn (fun x => b + x + 2 * m)
          · intro x hx
            simp only [A, mem_coe, mem_filter, mem_range] at hx
            simp only [mem_coe, mem_Ico]
            omega
          · intro x₁ _ x₂ _ heq
            dsimp only at heq
            omega
        _ = 2 * m := by simp
    calc
      ‖∑ x ∈ A, u x‖ ≤ ∑ x ∈ A, ‖u x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hu x)
      _ = (A.card : ℝ) := by simp
      _ ≤ 2 * (m : ℝ) := by exact_mod_cast hcard
  · intro n h
    let A₁ := (range N).filter (fun x => b + x + 1 ≤ n + h ∧ n + h < b + x + 2 * m + 1)
    let A₀ := (range N).filter (fun x => b + x + 1 ≤ n ∧ n < b + x + 2 * m + 1)
    have hW1 : W (n + h) = ∑ x ∈ A₁, u x := by simp [W, A₁, Finset.sum_filter]
    have hW0 : W n = ∑ x ∈ A₀, u x := by simp [W, A₀, Finset.sum_filter]
    have hdiff : W (n + h) - W n =
        (∑ x ∈ A₁ \ A₀, u x) - ∑ x ∈ A₀ \ A₁, u x := by
      rw [hW1, hW0]
      have h1 : ∑ x ∈ A₁, u x = (∑ x ∈ A₁ \ A₀, u x) + ∑ x ∈ A₁ ∩ A₀, u x := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A₁ A₀), Finset.sdiff_union_inter]
      have h0 : ∑ x ∈ A₀, u x = (∑ x ∈ A₀ \ A₁, u x) + ∑ x ∈ A₀ ∩ A₁, u x := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A₀ A₁), Finset.sdiff_union_inter]
      rw [h1, h0, Finset.inter_comm A₀ A₁]
      ring
    have hc1 : (A₁ \ A₀).card ≤ h := by
      calc
        (A₁ \ A₀).card ≤ (Ico n (n + h)).card := by
          apply Finset.card_le_card_of_injOn (fun x => b + x)
          · intro x hx
            obtain ⟨hx1, hx0⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)
            have hxr : x ∈ range N := (Finset.mem_filter.mp hx1).1
            have hx1' := (Finset.mem_filter.mp hx1).2
            have hx0' : ¬ (b + x + 1 ≤ n ∧ n < b + x + 2 * m + 1) := by
              intro hbad
              exact hx0 (Finset.mem_filter.mpr ⟨hxr, hbad⟩)
            rcases not_and_or.mp hx0' with hbad | hbad
            · simp only [Finset.mem_coe, mem_Ico]
              omega
            · exfalso
              omega
          · intro x₁ _ x₂ _ heq
            dsimp only at heq
            omega
        _ = h := by simp
    have hc0 : (A₀ \ A₁).card ≤ h := by
      calc
        (A₀ \ A₁).card ≤ (Ico n (n + h)).card := by
          apply Finset.card_le_card_of_injOn (fun x => b + x + 2 * m)
          · intro x hx
            obtain ⟨hx0, hx1⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)
            have hxr : x ∈ range N := (Finset.mem_filter.mp hx0).1
            have hx0' := (Finset.mem_filter.mp hx0).2
            have hx1' : ¬ (b + x + 1 ≤ n + h ∧ n + h < b + x + 2 * m + 1) := by
              intro hbad
              exact hx1 (Finset.mem_filter.mpr ⟨hxr, hbad⟩)
            rcases not_and_or.mp hx1' with hbad | hbad
            · exfalso
              omega
            · simp only [Finset.mem_coe, mem_Ico]
              omega
          · intro x₁ _ x₂ _ heq
            dsimp only at heq
            omega
        _ = h := by simp
    rw [hdiff]
    calc
      ‖(∑ x ∈ A₁ \ A₀, u x) - ∑ x ∈ A₀ \ A₁, u x‖
          ≤ ‖∑ x ∈ A₁ \ A₀, u x‖ + ‖∑ x ∈ A₀ \ A₁, u x‖ := norm_sub_le _ _
      _ ≤ (∑ x ∈ A₁ \ A₀, ‖u x‖) + ∑ x ∈ A₀ \ A₁, ‖u x‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (∑ _x ∈ A₁ \ A₀, (1 : ℝ)) + ∑ _x ∈ A₀ \ A₁, (1 : ℝ) :=
        add_le_add (Finset.sum_le_sum (fun x _ => hu x)) (Finset.sum_le_sum (fun x _ => hu x))
      _ = ((A₁ \ A₀).card : ℝ) + ((A₀ \ A₁).card : ℝ) := by simp
      _ ≤ (h : ℝ) + (h : ℝ) := add_le_add (by exact_mod_cast hc1) (by exact_mod_cast hc0)
      _ = 2 * (h : ℝ) := by ring

lemma exp_geom_sum_bound (θ δ_θ : ℝ) (L : ℕ) (hδ : 0 < δ_θ)
    (hθ : ∀ a : ℤ, δ_θ < |θ - a|) :
    ‖∑ r ∈ range L, efn (θ * r)‖ ≤ 1 / (2 * δ_θ) := by
  let a : ℤ := round θ
  have habs : |θ - a| ≤ 1 / 2 := abs_sub_round θ
  have hgt : δ_θ < |θ - a| := hθ a
  have hpi : |Real.pi * (θ - a)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin hpi
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  have hsin2 : 2 * |θ - a| ≤ |Real.sin (Real.pi * (θ - a))| := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      2 * |θ - a| = 2 / Real.pi * (Real.pi * |θ - a|) := by field_simp
      _ ≤ |Real.sin (Real.pi * (θ - a))| := hsin
  have hnorm_sub : 4 * δ_θ < ‖efn θ - 1‖ := by
    rw [← efn_sub_int θ a]
    have h1 : efn (θ - a) = Complex.exp (Complex.I * (2 * Real.pi * (θ - a) : ℝ)) := by
      simp only [efn]
      congr 1
      push_cast
      ring
    rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos zero_lt_two]
    have hdiv : 2 * Real.pi * (θ - a) / 2 = Real.pi * (θ - a) := by ring
    rw [hdiv]
    linarith
  have hnorm_pos : 0 < ‖efn θ - 1‖ := by linarith
  have hne : efn θ ≠ 1 := by
    intro heq
    simp [heq] at hnorm_pos
  have hgeom := geom_sum_mul (efn θ) L
  have hsum_eq : (∑ r ∈ range L, efn (θ * r)) * (efn θ - 1) = (efn θ) ^ L - 1 := by
    rw [← hgeom]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    exact efn_nat_mul θ r
  have hnorm_eq : ‖∑ r ∈ range L, efn (θ * r)‖ * ‖efn θ - 1‖ = ‖(efn θ) ^ L - 1‖ := by
    rw [← norm_mul, hsum_eq]
  have hnum : ‖(efn θ) ^ L - 1‖ ≤ 2 := by
    calc
      ‖(efn θ) ^ L - 1‖ ≤ ‖(efn θ) ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖efn θ‖ ^ L + 1 := by simp
      _ = 2 := by rw [norm_efn]; norm_num
  have hle : ‖∑ r ∈ range L, efn (θ * r)‖ ≤ 2 / ‖efn θ - 1‖ :=
    (le_div_iff₀ hnorm_pos).mpr (hnorm_eq.symm ▸ hnum)
  have hle2 : 2 / ‖efn θ - 1‖ ≤ 2 / (4 * δ_θ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hnorm_sub.le
  linarith [hle.trans hle2, show (2 : ℝ) / (4 * δ_θ) = 1 / (2 * δ_θ) by ring]

lemma off_diag_block_bound (W : ℕ → ℂ) (m P₂ Q K L p₁ p₂ : ℕ) (α : ℝ)
    (hm : 0 < m) (hQ : 0 < Q) (hL : 0 < L)
    (hp₁ : 1 ≤ p₁ ∧ p₁ ≤ P₂) (hp₂ : 1 ≤ p₂ ∧ p₂ ≤ P₂) (hpne : p₁ ≠ p₂) (hPQ : P₂ ≤ Q)
    (hminor : ¬ (∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ, |(q : ℝ) * α - (a : ℝ)| ≤ (Q : ℝ) / (m : ℝ)))
    (hW_bound : ∀ n, ‖W n‖ ≤ 2 * (m : ℝ))
    (hW_lip : ∀ n h, ‖W (n + h) - W n‖ ≤ 2 * (h : ℝ)) :
    ‖∑ k ∈ range K, efn (α * ((p₁ : ℝ) - p₂) * k) * W (p₁ * k) * star (W (p₂ * k))‖ ≤
      (K : ℝ) * (2 * (m : ℝ) ^ 3 / ((Q : ℝ) * (L : ℝ)) + 8 * (P₂ : ℝ) * (L : ℝ) * (m : ℝ)) +
        4 * (L : ℝ) * (m : ℝ) ^ 2 := by
  let θ : ℝ := α * ((p₁ : ℝ) - (p₂ : ℝ))
  have hθ_minor : ∀ a : ℤ, (Q : ℝ) / (m : ℝ) < |θ - a| := by
    intro a
    by_contra hcon
    push Not at hcon
    apply hminor
    let q : ℕ := Int.natAbs ((p₁ : ℤ) - p₂)
    have hq1 : 1 ≤ q := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hpne))
    have hqQ : q ≤ Q := by
      have hleP : q ≤ P₂ := by omega
      exact hleP.trans hPQ
    rcases le_or_gt p₂ p₁ with hle | hlt
    · refine ⟨q, hq1, hqQ, a, ?_⟩
      have hq_real : (q : ℝ) = (p₁ : ℝ) - (p₂ : ℝ) := by
        have h1 : ((p₁ : ℤ) - p₂) = (q : ℤ) := by omega
        exact_mod_cast h1.symm
      rw [hq_real]
      simpa [θ, mul_comm] using hcon
    · refine ⟨q, hq1, hqQ, -a, ?_⟩
      have hq_real : (q : ℝ) = (p₂ : ℝ) - (p₁ : ℝ) := by
        have h1 : ((p₂ : ℤ) - p₁) = (q : ℤ) := by omega
        exact_mod_cast h1.symm
      have heq : |(q : ℝ) * α - ((-a : ℤ) : ℝ)| = |θ - a| := by
        rw [hq_real]
        push_cast
        rw [← abs_neg]
        congr 1
        simp only [θ]
        ring
      rw [heq]
      exact hcon
  have hgeom : ‖∑ r ∈ range L, efn (θ * r)‖ ≤ (m : ℝ) / (2 * (Q : ℝ)) := by
    have hδ : (0 : ℝ) < (Q : ℝ) / (m : ℝ) := by positivity
    have hb := exp_geom_sum_bound θ ((Q : ℝ) / (m : ℝ)) L hδ hθ_minor
    have heq : 1 / (2 * ((Q : ℝ) / (m : ℝ))) = (m : ℝ) / (2 * (Q : ℝ)) := by field_simp
    exact hb.trans_eq heq
  let f : ℕ → ℂ := fun k => efn (θ * k) * W (p₁ * k) * star (W (p₂ * k))
  have hblock : ∀ k₀ : ℕ,
      ‖∑ r ∈ range L, f (k₀ + r)‖ ≤
        2 * (m : ℝ) ^ 3 / (Q : ℝ) + 8 * (P₂ : ℝ) * (L : ℝ) ^ 2 * (m : ℝ) := by
    intro k₀
    let C₀ : ℂ := W (p₁ * k₀) * star (W (p₂ * k₀))
    have hC₀ : ‖C₀‖ ≤ (2 * (m : ℝ)) ^ 2 := by
      rw [norm_mul, norm_star]
      nlinarith [hW_bound (p₁ * k₀), hW_bound (p₂ * k₀), norm_nonneg (W (p₁ * k₀)), norm_nonneg (W (p₂ * k₀))]
    have hD : ∀ r ∈ range L,
        ‖W (p₁ * (k₀ + r)) * star (W (p₂ * (k₀ + r))) - C₀‖ ≤
          8 * (P₂ : ℝ) * (L : ℝ) * (m : ℝ) := by
      intro r hr
      rw [mem_range] at hr
      have hsplit : W (p₁ * (k₀ + r)) * star (W (p₂ * (k₀ + r))) - C₀ =
          (W (p₁ * k₀ + p₁ * r) - W (p₁ * k₀)) * star (W (p₂ * (k₀ + r))) +
            W (p₁ * k₀) * star (W (p₂ * k₀ + p₂ * r) - W (p₂ * k₀)) := by
        simp only [C₀, Nat.mul_add, star_sub]
        ring
      rw [hsplit]
      have h1 : ‖W (p₁ * k₀ + p₁ * r) - W (p₁ * k₀)‖ ≤ 2 * (P₂ : ℝ) * (L : ℝ) := by
        calc
          _ ≤ 2 * ((p₁ * r : ℕ) : ℝ) := hW_lip _ _
          _ ≤ 2 * ((P₂ * L : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul (Nat.le_refl 2) (Nat.mul_le_mul hp₁.2 hr.le)
          _ = 2 * (P₂ : ℝ) * (L : ℝ) := by push_cast; ring
      have h2 : ‖W (p₂ * k₀ + p₂ * r) - W (p₂ * k₀)‖ ≤ 2 * (P₂ : ℝ) * (L : ℝ) := by
        calc
          _ ≤ 2 * ((p₂ * r : ℕ) : ℝ) := hW_lip _ _
          _ ≤ 2 * ((P₂ * L : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul (Nat.le_refl 2) (Nat.mul_le_mul hp₂.2 hr.le)
          _ = 2 * (P₂ : ℝ) * (L : ℝ) := by push_cast; ring
      calc
        ‖(W (p₁ * k₀ + p₁ * r) - W (p₁ * k₀)) * star (W (p₂ * (k₀ + r))) +
            W (p₁ * k₀) * star (W (p₂ * k₀ + p₂ * r) - W (p₂ * k₀))‖
            ≤ ‖(W (p₁ * k₀ + p₁ * r) - W (p₁ * k₀)) * star (W (p₂ * (k₀ + r)))‖ +
              ‖W (p₁ * k₀) * star (W (p₂ * k₀ + p₂ * r) - W (p₂ * k₀))‖ := norm_add_le _ _
        _ = ‖W (p₁ * k₀ + p₁ * r) - W (p₁ * k₀)‖ * ‖W (p₂ * (k₀ + r))‖ +
              ‖W (p₁ * k₀)‖ * ‖W (p₂ * k₀ + p₂ * r) - W (p₂ * k₀)‖ := by
          simp only [norm_mul, norm_star]
        _ ≤ (2 * (P₂ : ℝ) * (L : ℝ)) * (2 * (m : ℝ)) +
              (2 * (m : ℝ)) * (2 * (P₂ : ℝ) * (L : ℝ)) := by
          gcongr
          · exact hW_bound _
          · exact hW_bound _
        _ = 8 * (P₂ : ℝ) * (L : ℝ) * (m : ℝ) := by ring
    have hfactor : ∑ r ∈ range L, f (k₀ + r) =
        efn (θ * k₀) * (C₀ * (∑ r ∈ range L, efn (θ * r)) +
          ∑ r ∈ range L, efn (θ * r) * (W (p₁ * (k₀ + r)) * star (W (p₂ * (k₀ + r))) - C₀)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      have he : efn (θ * ((k₀ + r : ℕ) : ℝ)) = efn (θ * k₀) * efn (θ * r) := by
        rw [← efn_add]
        congr 1
        push_cast
        ring
      simp only [f]
      rw [he]
      ring
    rw [hfactor, norm_mul, norm_efn, one_mul]
    calc
      ‖C₀ * (∑ r ∈ range L, efn (θ * r)) +
          ∑ r ∈ range L, efn (θ * r) * (W (p₁ * (k₀ + r)) * star (W (p₂ * (k₀ + r))) - C₀)‖
          ≤ ‖C₀‖ * ‖∑ r ∈ range L, efn (θ * r)‖ +
            ∑ r ∈ range L, ‖efn (θ * r) * (W (p₁ * (k₀ + r)) * star (W (p₂ * (k₀ + r))) - C₀)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_sum_le _ _))
      _ ≤ (2 * (m : ℝ)) ^ 2 * ((m : ℝ) / (2 * (Q : ℝ))) +
            ∑ _r ∈ range L, 8 * (P₂ : ℝ) * (L : ℝ) * (m : ℝ) := by
        gcongr with r hr
        · exact (norm_mul _ _).trans_le (by rw [norm_efn, one_mul]; exact hD r hr)
      _ = 2 * (m : ℝ) ^ 3 / (Q : ℝ) + 8 * (P₂ : ℝ) * (L : ℝ) ^ 2 * (m : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
  let qK := K / L
  let rK := K % L
  have hsplitK : qK * L + rK = K := by
    dsimp [qK, rK]
    simpa only [Nat.mul_comm (K / L) L] using Nat.div_add_mod K L
  have hblocks : ∀ q : ℕ, ‖∑ k ∈ range (q * L), f k‖ ≤
      (q : ℝ) * (2 * (m : ℝ) ^ 3 / (Q : ℝ) + 8 * (P₂ : ℝ) * (L : ℝ) ^ 2 * (m : ℝ)) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add ih (hblock (q * L)))
  have htail : ‖∑ r ∈ range rK, f (qK * L + r)‖ ≤ 4 * (L : ℝ) * (m : ℝ) ^ 2 := by
    calc
      ‖∑ r ∈ range rK, f (qK * L + r)‖ ≤ ∑ r ∈ range rK, ‖f (qK * L + r)‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ range rK, (2 * (m : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro r _
        simp only [f, norm_mul, norm_efn, one_mul, norm_star]
        nlinarith [hW_bound (p₁ * (qK * L + r)), hW_bound (p₂ * (qK * L + r)),
          norm_nonneg (W (p₁ * (qK * L + r))), norm_nonneg (W (p₂ * (qK * L + r)))]
      _ = (rK : ℝ) * (2 * (m : ℝ)) ^ 2 := by simp
      _ ≤ (L : ℝ) * (2 * (m : ℝ)) ^ 2 := by
        gcongr
        exact_mod_cast (Nat.mod_lt K hL).le
      _ = 4 * (L : ℝ) * (m : ℝ) ^ 2 := by ring
  have hfull : (∑ k ∈ range K, f k) =
      (∑ k ∈ range (qK * L), f k) + ∑ r ∈ range rK, f (qK * L + r) := by
    rw [← hsplitK, Finset.sum_range_add]
  have hqK_le : (qK : ℝ) ≤ (K : ℝ) / (L : ℝ) := by
    have : (qK : ℝ) * (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.div_mul_le_self K L
    exact (le_div_iff₀ (by exact_mod_cast hL)).mpr this
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  calc
    ‖∑ k ∈ range K, efn (α * ((p₁ : ℝ) - p₂) * k) * W (p₁ * k) * star (W (p₂ * k))‖
        = ‖(∑ k ∈ range (qK * L), f k) + ∑ r ∈ range rK, f (qK * L + r)‖ := by rw [← hfull]
    _ ≤ ‖∑ k ∈ range (qK * L), f k‖ + ‖∑ r ∈ range rK, f (qK * L + r)‖ := norm_add_le _ _
    _ ≤ (qK : ℝ) * (2 * (m : ℝ) ^ 3 / (Q : ℝ) + 8 * (P₂ : ℝ) * (L : ℝ) ^ 2 * (m : ℝ)) +
          4 * (L : ℝ) * (m : ℝ) ^ 2 := add_le_add (hblocks qK) htail
    _ ≤ ((K : ℝ) / (L : ℝ)) * (2 * (m : ℝ) ^ 3 / (Q : ℝ) + 8 * (P₂ : ℝ) * (L : ℝ) ^ 2 * (m : ℝ)) +
          4 * (L : ℝ) * (m : ℝ) ^ 2 := by
      gcongr
    _ = (K : ℝ) * (2 * (m : ℝ) ^ 3 / ((Q : ℝ) * (L : ℝ)) + 8 * (P₂ : ℝ) * (L : ℝ) * (m : ℝ)) +
          4 * (L : ℝ) * (m : ℝ) ^ 2 := by
      field_simp

lemma dyadic_block_bound (W : ℕ → ℂ) (N m P P₂ Q L : ℕ) (α : ℝ)
    (hN : P₂ ≤ N) (hP : 2 ≤ P ∧ 2 * P ≤ P₂) (hm : 0 < m) (hmN : m * m ≤ N)
    (hQ : 0 < Q) (hL : 0 < L) (hPQ : P₂ ≤ Q)
    (hminor : ¬ (∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ, |(q : ℝ) * α - (a : ℝ)| ≤ (Q : ℝ) / (m : ℝ)))
    (hW_bound : ∀ n, ‖W n‖ ≤ 2 * (m : ℝ))
    (hW_lip : ∀ n h, ‖W (n + h) - W n‖ ≤ 2 * (h : ℝ))
    (δ : ℝ) (hδ : 0 < δ)
    (hL_lo : δ * (m : ℝ) / (2 * (P₂ : ℝ)) ≤ (L : ℝ))
    (hL_hi : (L : ℝ) ≤ δ * (m : ℝ) / (P₂ : ℝ))
    (hQ_lo : (P₂ : ℝ) / δ ^ 2 ≤ (Q : ℝ)) :
    let Pj := (Ico P (2 * P)).filter Nat.Prime
    let Sj : ℝ := ∑ p ∈ Pj, (1 : ℝ) / p
    let K : ℕ := 4 * N / P + 1
    ‖∑ p ∈ Pj, ∑ k ∈ range K,
        (-(ArithmeticFunction.liouville k : ℂ)) * efn (α * ((p * k : ℕ) : ℝ)) * W (p * k)‖ ≤
      15 * Real.sqrt (1 / (P : ℝ)) * (m : ℝ) * (N : ℝ) +
        10 * Real.sqrt (13 * δ) * Sj * (m : ℝ) * (N : ℝ) := by
  intro Pj Sj K
  have hPpos : 0 < P := by omega
  have hP2pos : 0 < P₂ := by omega
  have hP_le_N : P ≤ N := (by omega : P ≤ P₂).trans hN
  have hK_le : (K : ℝ) ≤ 5 * (N : ℝ) / (P : ℝ) := by
    have h4 : ((4 * N / P : ℕ) : ℝ) ≤ 4 * (N : ℝ) / (P : ℝ) := by
      exact_mod_cast Nat.cast_div_le (m := 4 * N) (n := P)
    have h1 : (1 : ℝ) ≤ (N : ℝ) / (P : ℝ) := by
      rw [one_le_div (by exact_mod_cast hPpos)]
      exact_mod_cast hP_le_N
    have : (K : ℝ) = ((4 * N / P : ℕ) : ℝ) + 1 := by simp [K]
    have h5 : 4 * (N : ℝ) / (P : ℝ) + (N : ℝ) / (P : ℝ) = 5 * (N : ℝ) / (P : ℝ) := by ring
    linarith
  have hK_ge : 4 * (m : ℝ) ^ 2 / (P₂ : ℝ) ≤ (K : ℝ) := by
    have hKN : 4 * (N : ℝ) / (P : ℝ) ≤ (K : ℝ) := by
      have hdiv : 4 * N ≤ (4 * N / P + 1) * P := by
        have := Nat.div_add_mod (4 * N) P
        have := Nat.mod_lt (4 * N) hPpos
        nlinarith
      rw [div_le_iff₀ (by exact_mod_cast hPpos)]
      exact_mod_cast hdiv
    have hm2 : (m : ℝ) ^ 2 ≤ (N : ℝ) := by
      rw [sq]
      exact_mod_cast hmN
    calc
      4 * (m : ℝ) ^ 2 / (P₂ : ℝ) ≤ 4 * (N : ℝ) / (P₂ : ℝ) := by gcongr
      _ ≤ 4 * (N : ℝ) / (P : ℝ) := by gcongr; exact_mod_cast (by omega : P ≤ P₂)
      _ ≤ (K : ℝ) := hKN
  have hcard_le : (Pj.card : ℝ) ≤ 2 * (P : ℝ) * Sj := by
    calc
      (Pj.card : ℝ) = ∑ _p ∈ Pj, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ Pj, 2 * (P : ℝ) * ((1 : ℝ) / p) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [mem_filter, mem_Ico] at hp
        have hp_lt : (p : ℝ) < 2 * (P : ℝ) := by exact_mod_cast hp.1.2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
        rw [← div_eq_mul_one_div, le_div_iff₀ hp_pos]
        linarith
      _ = 2 * (P : ℝ) * Sj := by rw [← Finset.mul_sum]
  have hSj_le : Sj ≤ 1 := by
    calc
      Sj ≤ ∑ _p ∈ Pj, (1 : ℝ) / (P : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [mem_filter, mem_Ico] at hp
        gcongr
        exact_mod_cast hp.1.1
      _ = (Pj.card : ℝ) * ((1 : ℝ) / (P : ℝ)) := by simp
      _ ≤ ((Ico P (2 * P)).card : ℝ) * ((1 : ℝ) / (P : ℝ)) := by
        have hcf : Pj.card ≤ (Ico P (2 * P)).card := Finset.card_filter_le _ _
        gcongr
      _ = 1 := by
        have hIco : (Ico P (2 * P)).card = P := by simp; omega
        rw [hIco]
        field_simp
  have hswap :
      (∑ p ∈ Pj, ∑ k ∈ range K,
          (-(ArithmeticFunction.liouville k : ℂ)) * efn (α * ((p * k : ℕ) : ℝ)) * W (p * k)) =
        ∑ k ∈ range K, (-(ArithmeticFunction.liouville k : ℂ)) *
          ∑ p ∈ Pj, efn (α * ((p * k : ℕ) : ℝ)) * W (p * k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hswap]
  let G (k : ℕ) : ℂ := ∑ p ∈ Pj, efn (α * ((p * k : ℕ) : ℝ)) * W (p * k)
  have hL1 : ‖∑ k ∈ range K, (-(ArithmeticFunction.liouville k : ℂ)) * G k‖ ≤
      ∑ k ∈ range K, ‖G k‖ := by
    calc
      _ ≤ ∑ k ∈ range K, ‖(-(ArithmeticFunction.liouville k : ℂ)) * G k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range K, ‖G k‖ := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, norm_neg]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_liouville_le_one k)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (range K) (fun _ => (1 : ℝ)) (fun k => ‖G k‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  have hL2_eq : (∑ k ∈ range K, ‖G k‖ ^ 2 : ℝ) =
      (∑ p₁ ∈ Pj, ∑ p₂ ∈ Pj, ∑ k ∈ range K,
        efn (α * ((p₁ : ℝ) - p₂) * k) * W (p₁ * k) * star (W (p₂ * k))).re := by
    have hpt : ∀ k : ℕ, ‖G k‖ ^ 2 =
        (∑ p₁ ∈ Pj, ∑ p₂ ∈ Pj,
          (efn (α * ((p₁ * k : ℕ) : ℝ)) * W (p₁ * k)) *
            star (efn (α * ((p₂ * k : ℕ) : ℝ)) * W (p₂ * k))).re := by
      intro k
      have h1 : ((‖G k‖ ^ 2 : ℝ) : ℂ) = G k * star (G k) := by
        simpa [Complex.ofReal_pow] using (RCLike.mul_conj (G k)).symm
      have h2 : ‖G k‖ ^ 2 = (G k * star (G k)).re := by
        rw [← h1, Complex.ofReal_re]
      rw [h2]
      dsimp [G]
      rw [Finset.sum_mul, map_sum]
      simp_rw [Finset.mul_sum]
    simp_rw [hpt, ← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    have hcomm : ∀ p₁ ∈ Pj,
        (∑ k ∈ range K, ∑ p₂ ∈ Pj,
          (efn (α * ((p₁ * k : ℕ) : ℝ)) * W (p₁ * k)) *
            star (efn (α * ((p₂ * k : ℕ) : ℝ)) * W (p₂ * k))) =
          ∑ p₂ ∈ Pj, ∑ k ∈ range K,
            efn (α * ((p₁ : ℝ) - p₂) * k) * W (p₁ * k) * star (W (p₂ * k)) := by
      intro p₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p₂ _
      apply Finset.sum_congr rfl
      intro k _
      have hconj : star (efn (α * ((p₂ * k : ℕ) : ℝ))) = efn (-(α * ((p₂ * k : ℕ) : ℝ))) := by
        simp only [efn, Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        ring
      have hefn_prod :
          efn (α * ((p₁ * k : ℕ) : ℝ)) * efn (-(α * ((p₂ * k : ℕ) : ℝ))) =
            efn (α * ((p₁ : ℝ) - p₂) * k) := by
        rw [← efn_add]
        congr 1
        push_cast
        ring
      rw [star_mul, hconj]
      calc
        efn (α * ((p₁ * k : ℕ) : ℝ)) * W (p₁ * k) *
            (star (W (p₂ * k)) * efn (-(α * ((p₂ * k : ℕ) : ℝ))))
            = (efn (α * ((p₁ * k : ℕ) : ℝ)) * efn (-(α * ((p₂ * k : ℕ) : ℝ)))) *
                W (p₁ * k) * star (W (p₂ * k)) := by ring
        _ = efn (α * ((p₁ : ℝ) - p₂) * k) * W (p₁ * k) * star (W (p₂ * k)) := by rw [hefn_prod]
    exact Finset.sum_congr rfl hcomm
  have hL2_le : ∑ k ∈ range K, ‖G k‖ ^ 2 ≤
      ∑ p₁ ∈ Pj, ∑ p₂ ∈ Pj,
        ‖∑ k ∈ range K, efn (α * ((p₁ : ℝ) - p₂) * k) * W (p₁ * k) * star (W (p₂ * k))‖ := by
    rw [hL2_eq]
    calc
      _ ≤ ‖∑ p₁ ∈ Pj, ∑ p₂ ∈ Pj, ∑ k ∈ range K,
            efn (α * ((p₁ : ℝ) - p₂) * k) * W (p₁ * k) * star (W (p₂ * k))‖ :=
        Complex.re_le_norm _
      _ ≤ ∑ p₁ ∈ Pj, ‖∑ p₂ ∈ Pj, ∑ k ∈ range K,
            efn (α * ((p₁ : ℝ) - p₂) * k) * W (p₁ * k) * star (W (p₂ * k))‖ := norm_sum_le _ _
      _ ≤ ∑ p₁ ∈ Pj, ∑ p₂ ∈ Pj,
            ‖∑ k ∈ range K, efn (α * ((p₁ : ℝ) - p₂) * k) * W (p₁ * k) * star (W (p₂ * k))‖ :=
        Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
  have hsplit_p : ∀ p₁ ∈ Pj,
      (∑ p₂ ∈ Pj,
        ‖∑ k ∈ range K, efn (α * ((p₁ : ℝ) - p₂) * k) * W (p₁ * k) * star (W (p₂ * k))‖) ≤
        (K : ℝ) * (2 * (m : ℝ)) ^ 2 +
          ∑ p₂ ∈ Pj.erase p₁, 13 * δ * (K : ℝ) * (m : ℝ) ^ 2 := by
    intro p₁ hp₁
    rw [← Finset.add_sum_erase Pj _ hp₁]
    apply add_le_add
    · calc
        ‖∑ k ∈ range K, efn (α * ((p₁ : ℝ) - p₁) * k) * W (p₁ * k) * star (W (p₁ * k))‖
            ≤ ∑ k ∈ range K, ‖efn (α * ((p₁ : ℝ) - p₁) * k) * W (p₁ * k) * star (W (p₁ * k))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _k ∈ range K, (2 * (m : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          simp only [norm_mul, norm_efn, one_mul, norm_star]
          nlinarith [hW_bound (p₁ * k), norm_nonneg (W (p₁ * k))]
        _ = (K : ℝ) * (2 * (m : ℝ)) ^ 2 := by simp
    · apply Finset.sum_le_sum
      intro p₂ hp₂
      have hne : p₁ ≠ p₂ := (Finset.mem_erase.mp hp₂).1.symm
      have hp₁_mem := Finset.mem_filter.mp hp₁
      have hp₂_mem := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp₂)
      have hp₁_ico := Finset.mem_Ico.mp hp₁_mem.1
      have hp₂_ico := Finset.mem_Ico.mp hp₂_mem.1
      have hbd := off_diag_block_bound W m P₂ Q K L p₁ p₂ α hm hQ hL
        ⟨by omega, hp₁_ico.2.le.trans hP.2⟩
        ⟨by omega, hp₂_ico.2.le.trans hP.2⟩
        hne hPQ hminor hW_bound hW_lip
      have ht1 : 2 * (m : ℝ) ^ 3 / ((Q : ℝ) * (L : ℝ)) ≤ 4 * δ * (m : ℝ) ^ 2 := by
        have hQL : (m : ℝ) / (2 * δ) ≤ (Q : ℝ) * (L : ℝ) := by
          have h1 : (P₂ : ℝ) / δ ^ 2 * (δ * (m : ℝ) / (2 * (P₂ : ℝ))) ≤ (Q : ℝ) * (L : ℝ) :=
            mul_le_mul hQ_lo hL_lo (by positivity) (by positivity)
          have h2 : (P₂ : ℝ) / δ ^ 2 * (δ * (m : ℝ) / (2 * (P₂ : ℝ))) = (m : ℝ) / (2 * δ) := by
            field_simp
          linarith
        have : 2 * (m : ℝ) ^ 3 ≤ 4 * δ * (m : ℝ) ^ 2 * ((Q : ℝ) * (L : ℝ)) := by
          calc
            2 * (m : ℝ) ^ 3 = 4 * δ * (m : ℝ) ^ 2 * ((m : ℝ) / (2 * δ)) := by field_simp; ring
            _ ≤ 4 * δ * (m : ℝ) ^ 2 * ((Q : ℝ) * (L : ℝ)) := by gcongr
        exact (div_le_iff₀ (by positivity)).mpr this
      have ht2 : 8 * (P₂ : ℝ) * (L : ℝ) * (m : ℝ) ≤ 8 * δ * (m : ℝ) ^ 2 := by
        calc
          8 * (P₂ : ℝ) * (L : ℝ) * (m : ℝ)
              ≤ 8 * (P₂ : ℝ) * (δ * (m : ℝ) / (P₂ : ℝ)) * (m : ℝ) := by gcongr
          _ = 8 * δ * (m : ℝ) ^ 2 := by field_simp
      have ht3 : 4 * (L : ℝ) * (m : ℝ) ^ 2 ≤ δ * (K : ℝ) * (m : ℝ) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        calc
          4 * (L : ℝ) * (m : ℝ) ^ 2 ≤ 4 * (δ * (m : ℝ) / (P₂ : ℝ)) * (m : ℝ) ^ 2 := by gcongr
          _ ≤ 4 * (δ * (m : ℝ) ^ 2 / (P₂ : ℝ)) * (m : ℝ) ^ 2 := by
            gcongr
            nlinarith
          _ = δ * (4 * (m : ℝ) ^ 2 / (P₂ : ℝ)) * (m : ℝ) ^ 2 := by ring
          _ ≤ δ * (K : ℝ) * (m : ℝ) ^ 2 := by gcongr
      calc
        ‖∑ k ∈ range K, efn (α * ((p₁ : ℝ) - p₂) * k) * W (p₁ * k) * star (W (p₂ * k))‖
            ≤ (K : ℝ) * (4 * δ * (m : ℝ) ^ 2 + 8 * δ * (m : ℝ) ^ 2) + δ * (K : ℝ) * (m : ℝ) ^ 2 :=
          hbd.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)) ht3)
        _ = 13 * δ * (K : ℝ) * (m : ℝ) ^ 2 := by ring
  have hL2_sum : ∑ k ∈ range K, ‖G k‖ ^ 2 ≤
      (Pj.card : ℝ) * ((K : ℝ) * (2 * (m : ℝ)) ^ 2) +
        (Pj.card : ℝ) ^ 2 * (13 * δ * (K : ℝ) * (m : ℝ) ^ 2) := by
    calc
      ∑ k ∈ range K, ‖G k‖ ^ 2
          ≤ ∑ p₁ ∈ Pj, ((K : ℝ) * (2 * (m : ℝ)) ^ 2 +
              ∑ _p₂ ∈ Pj.erase p₁, 13 * δ * (K : ℝ) * (m : ℝ) ^ 2) :=
        hL2_le.trans (Finset.sum_le_sum hsplit_p)
      _ ≤ ∑ _p₁ ∈ Pj, ((K : ℝ) * (2 * (m : ℝ)) ^ 2 +
              (Pj.card : ℝ) * (13 * δ * (K : ℝ) * (m : ℝ) ^ 2)) := by
        apply Finset.sum_le_sum
        intro p₁ _
        gcongr
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) (by positivity)
      _ = (Pj.card : ℝ) * ((K : ℝ) * (2 * (m : ℝ)) ^ 2) +
            (Pj.card : ℝ) ^ 2 * (13 * δ * (K : ℝ) * (m : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have hdiag_bd : (K : ℝ) * ((Pj.card : ℝ) * ((K : ℝ) * (2 * (m : ℝ)) ^ 2)) ≤
      200 * (1 / (P : ℝ)) * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
    calc
      (K : ℝ) * ((Pj.card : ℝ) * ((K : ℝ) * (2 * (m : ℝ)) ^ 2))
          = (K : ℝ) ^ 2 * (Pj.card : ℝ) * (4 * (m : ℝ) ^ 2) := by ring
      _ ≤ (5 * (N : ℝ) / (P : ℝ)) ^ 2 * (2 * (P : ℝ) * Sj) * (4 * (m : ℝ) ^ 2) := by
        gcongr
      _ = 200 * (Sj / (P : ℝ)) * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
        have hP_ne : (P : ℝ) ≠ 0 := by exact_mod_cast hPpos.ne'
        field_simp
        ring
      _ ≤ 200 * (1 / (P : ℝ)) * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
        gcongr
  have hoff_bd : (K : ℝ) * ((Pj.card : ℝ) ^ 2 * (13 * δ * (K : ℝ) * (m : ℝ) ^ 2)) ≤
      1300 * δ * Sj ^ 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
    calc
      (K : ℝ) * ((Pj.card : ℝ) ^ 2 * (13 * δ * (K : ℝ) * (m : ℝ) ^ 2))
          = (K : ℝ) ^ 2 * (Pj.card : ℝ) ^ 2 * (13 * δ * (m : ℝ) ^ 2) := by ring
      _ ≤ (5 * (N : ℝ) / (P : ℝ)) ^ 2 * (2 * (P : ℝ) * Sj) ^ 2 * (13 * δ * (m : ℝ) ^ 2) := by
        gcongr
      _ = 1300 * δ * Sj ^ 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
        have hP_ne : (P : ℝ) ≠ 0 := by exact_mod_cast hPpos.ne'
        field_simp
        ring
  have hsqrt_diag : Real.sqrt (200 * (1 / (P : ℝ)) * (m : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤
      15 * Real.sqrt (1 / (P : ℝ)) * (m : ℝ) * (N : ℝ) := by
    rw [show 200 * (1 / (P : ℝ)) * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 =
        (200 * (1 / (P : ℝ))) * ((m : ℝ) * (N : ℝ)) ^ 2 by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity)]
    have h200 : Real.sqrt 200 ≤ 15 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc
      Real.sqrt 200 * Real.sqrt (1 / (P : ℝ)) * ((m : ℝ) * (N : ℝ))
          ≤ 15 * Real.sqrt (1 / (P : ℝ)) * ((m : ℝ) * (N : ℝ)) := by gcongr
      _ = 15 * Real.sqrt (1 / (P : ℝ)) * (m : ℝ) * (N : ℝ) := by ring
  have hsqrt_off : Real.sqrt (1300 * δ * Sj ^ 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2) =
      10 * Real.sqrt (13 * δ) * Sj * (m : ℝ) * (N : ℝ) := by
    have hSj0 : 0 ≤ Sj := Finset.sum_nonneg (fun _ _ => by positivity)
    rw [show 1300 * δ * Sj ^ 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 =
        (13 * δ) * (10 * Sj * (m : ℝ) * (N : ℝ)) ^ 2 by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  have hK_mul_G : (K : ℝ) * ∑ k ∈ range K, ‖G k‖ ^ 2 ≤
      200 * (1 / (P : ℝ)) * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 +
        1300 * δ * Sj ^ 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
    have h1 : (K : ℝ) * ∑ k ∈ range K, ‖G k‖ ^ 2 ≤
        (K : ℝ) * ((Pj.card : ℝ) * ((K : ℝ) * (2 * (m : ℝ)) ^ 2) +
          (Pj.card : ℝ) ^ 2 * (13 * δ * (K : ℝ) * (m : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hL2_sum (by positivity)
    rw [mul_add] at h1
    exact h1.trans (add_le_add hdiag_bd hoff_bd)
  calc
    ‖∑ k ∈ range K, (-(ArithmeticFunction.liouville k : ℂ)) * G k‖
        ≤ ∑ k ∈ range K, ‖G k‖ := hL1
    _ ≤ Real.sqrt (K : ℝ) * Real.sqrt (∑ k ∈ range K, ‖G k‖ ^ 2) := hcs
    _ = Real.sqrt ((K : ℝ) * ∑ k ∈ range K, ‖G k‖ ^ 2) :=
      (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt (200 * (1 / (P : ℝ)) * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 +
          1300 * δ * Sj ^ 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2) := Real.sqrt_le_sqrt hK_mul_G
    _ ≤ Real.sqrt (200 * (1 / (P : ℝ)) * (m : ℝ) ^ 2 * (N : ℝ) ^ 2) +
          Real.sqrt (1300 * δ * Sj ^ 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2) :=
      sqrt_add_le _ _ (by positivity) (by positivity)
    _ ≤ 15 * Real.sqrt (1 / (P : ℝ)) * (m : ℝ) * (N : ℝ) +
          10 * Real.sqrt (13 * δ) * Sj * (m : ℝ) * (N : ℝ) :=
      add_le_add hsqrt_diag hsqrt_off.le

lemma geom_half_pow_sum_le (J : ℕ) :
    ∑ j ∈ range J, Real.sqrt (1 / ((2 ^ j * 2 : ℕ) : ℝ)) ≤ 4 := by
  let r : ℝ := 1 / Real.sqrt 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpow_inv : ∀ j : ℕ, (Real.sqrt ((2 : ℝ) ^ j))⁻¹ = r ^ j := by
    intro j
    induction j with
    | zero => simp [r]
    | succ k ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), mul_inv_rev, ih, pow_succ]
      simp only [r, one_div]
      ring
  have hterm : ∀ j : ℕ, Real.sqrt (1 / ((2 ^ j * 2 : ℕ) : ℝ)) ≤ r ^ j := by
    intro j
    rw [show ((2 ^ j * 2 : ℕ) : ℝ) = 2 ^ j * 2 by push_cast; ring]
    rw [one_div, Real.sqrt_inv]
    have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ j * 2 := by
      have : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      linarith
    have h2 : Real.sqrt ((2 : ℝ) ^ j) ≤ Real.sqrt ((2 : ℝ) ^ j * 2) := Real.sqrt_le_sqrt h1
    have h3 : (Real.sqrt ((2 : ℝ) ^ j * 2))⁻¹ ≤ (Real.sqrt ((2 : ℝ) ^ j))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) h2
    exact h3.trans_eq (hpow_inv j)
  have hgeom : ∑ j ∈ range J, r ^ j ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne]
    rw [show (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) by
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne.symm
      field_simp; ring]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hr1).le
    have : 0 ≤ r ^ J := pow_nonneg hr0 J
    linarith
  have hbd : 1 / (1 - r) ≤ 4 := by
    rw [div_le_iff₀ (sub_pos.mpr hr1)]
    have hsq2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := (Real.le_sqrt_of_sq_le (by norm_num))
    have hr_le : r ≤ 3 / 4 := by
      dsimp [r]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      linarith
    linarith
  exact (Finset.sum_le_sum (fun j _ => hterm j)).trans (hgeom.trans hbd)

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H1

open OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H1
open Finset Filter

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1.H1 := by
  intro e he
  let S₀ : ℝ := 3600 / e ^ 2 + 200 / e
  obtain ⟨J, hJ_pos, hS_ge⟩ := exists_dyadic_primes_sum_ge S₀
  let P₂ : ℕ := 2 ^ J * 2
  let Pset : Finset ℕ := (Ico 2 P₂).filter Nat.Prime
  let S : ℝ := ∑ p ∈ Pset, (1 : ℝ) / p
  have hPset_prime : ∀ p ∈ Pset, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hS₀_pos : 0 < S₀ := by positivity
  have hS_pos : 0 < S := hS₀_pos.trans_le hS_ge
  let δ : ℝ := e ^ 2 / 20000
  have hδ_pos : 0 < δ := by positivity
  let Q : ℕ := Nat.ceil ((P₂ : ℝ) / δ ^ 2) + P₂
  let M : ℕ := Nat.ceil (2 * (P₂ : ℝ) / δ) + 2 * Q + 2
  refine ⟨Q, M, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max (2 * Pset.card + 1) P₂)] with N hN_big
  intro m hmM hm_pos hmN b hbN α hminor
  have hN_card : 2 * Pset.card ≤ N := by omega
  have hN_P2 : P₂ ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have hP2_pos : 0 < P₂ := by positivity
  have hQ_pos : 0 < Q := by omega
  have hPQ : P₂ ≤ Q := by omega
  have hQ_lo : (P₂ : ℝ) / δ ^ 2 ≤ (Q : ℝ) := by
    have h1 : (P₂ : ℝ) / δ ^ 2 ≤ (Nat.ceil ((P₂ : ℝ) / δ ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((P₂ : ℝ) / δ ^ 2) : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((P₂ : ℝ) / δ ^ 2) ≤ Q)
    exact h1.trans h2
  let L : ℕ := Nat.floor (δ * (m : ℝ) / (P₂ : ℝ))
  have hm_ge_y : 2 * (P₂ : ℝ) / δ ≤ (m : ℝ) := by
    have h1 : 2 * (P₂ : ℝ) / δ ≤ (Nat.ceil (2 * (P₂ : ℝ) / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * (P₂ : ℝ) / δ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 * (P₂ : ℝ) / δ) ≤ m)
    exact h1.trans h2
  have hy_ge2 : 2 ≤ δ * (m : ℝ) / (P₂ : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hP2_pos)]
    have h1 := (div_le_iff₀ hδ_pos).mp hm_ge_y
    linarith
  have hL_pos : 0 < L := by
    have h1 : (1 : ℝ) ≤ δ * (m : ℝ) / (P₂ : ℝ) := by linarith
    exact Nat.floor_pos.mpr h1
  have hL_hi : (L : ℝ) ≤ δ * (m : ℝ) / (P₂ : ℝ) := Nat.floor_le (by positivity)
  have hL_lo : δ * (m : ℝ) / (2 * (P₂ : ℝ)) ≤ (L : ℝ) := by
    have hlt : δ * (m : ℝ) / (P₂ : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hhalf : δ * (m : ℝ) / (2 * (P₂ : ℝ)) = (δ * (m : ℝ) / (P₂ : ℝ)) / 2 := by ring
    linarith
  let Sx : ℕ → ℂ := fun x =>
    ∑ r ∈ range (2 * m), (ArithmeticFunction.liouville (b + x + r + 1) : ℂ) * efn (α * r)
  let u : ℕ → ℂ := fun x =>
    if Sx x = 0 then 0 else (star (Sx x) / (‖Sx x‖ : ℂ)) * efn (-(α * ((b + x + 1 : ℕ) : ℝ)))
  let W : ℕ → ℂ := fun n =>
    ∑ x ∈ range N, if b + x + 1 ≤ n ∧ n < b + x + 2 * m + 1 then u x else 0
  have hu_le : ∀ x, ‖u x‖ ≤ 1 := by
    intro x
    by_cases hx : Sx x = 0
    · simp [u, hx]
    · simp only [u, if_neg hx, norm_mul, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), norm_efn, mul_one]
      rw [div_self (norm_ne_zero_iff.mpr hx)]
  obtain ⟨hW_supp, hW_bd, hW_lip⟩ := W_support_and_bounds N m b u hu_le
  have hrewrite := dual_sum_rewrite N m b α
  change (∑ x ∈ range N, (‖Sx x‖ : ℂ)) =
      ∑ n ∈ Ico (b + 1) (b + N + 2 * m), (ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n at hrewrite
  have hLHS_eq :
      (∑ x ∈ range N, ‖∑ r ∈ range (2 * m),
        (ArithmeticFunction.liouville (b + x + r + 1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖) =
        (∑ n ∈ Ico (b + 1) (b + N + 2 * m),
          (ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n).re := by
    have hre := congr_arg Complex.re hrewrite
    simpa [Sx, efn, mul_assoc] using hre
  let ω : ℕ → ℝ := fun n => ∑ p ∈ Pset, if p ∣ n then (1 : ℝ) else 0
  have hm_le_N : m ≤ N := (Nat.le_mul_self m).trans hmN
  have hIco_sub : Ico (b + 1) (b + N + 2 * m) ⊆ Ioc 0 (4 * N) := by
    intro n hn
    rw [mem_Ico] at hn
    rw [mem_Ioc]
    omega
  have hTK_err :
      ‖∑ n ∈ Ico (b + 1) (b + N + 2 * m),
          (1 - (ω n / S : ℂ)) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)‖ ≤
        (e / 3) * (m : ℝ) * (N : ℝ) := by
    have htk := turan_kubilius_primes Pset hPset_prime (4 * N) (by omega) (by omega)
    have h8 : 8 * Real.sqrt (2 / S) ≤ e / 3 := by
      have hdiv : 2 / S ≤ e ^ 2 / (24 ^ 2) := by
        have hS1 : 1152 / e ^ 2 ≤ S := by
          have : 1152 / e ^ 2 ≤ S₀ := by
            dsimp [S₀]
            have h1 : 1152 / e ^ 2 ≤ 3600 / e ^ 2 := by gcongr; norm_num
            linarith [show 0 < 200 / e by positivity]
          exact this.trans hS_ge
        rw [div_le_div_iff₀ hS_pos (by positivity)]
        have : 2 * 24 ^ 2 = (1152 : ℝ) := by norm_num
        nlinarith [(div_le_iff₀ (by positivity : 0 < e ^ 2)).mp hS1]
      calc
        8 * Real.sqrt (2 / S) ≤ 8 * Real.sqrt (e ^ 2 / 24 ^ 2) := by gcongr
        _ = 8 * (e / 24) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq he.le, Real.sqrt_sq (by norm_num)]
        _ = e / 3 := by ring
    calc
      ‖∑ n ∈ Ico (b + 1) (b + N + 2 * m),
            (1 - (ω n / S : ℂ)) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)‖
          ≤ ∑ n ∈ Ico (b + 1) (b + N + 2 * m),
            ‖(1 - (ω n / S : ℂ)) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ Ico (b + 1) (b + N + 2 * m), |1 - ω n / S| * (2 * (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul]
        apply mul_le_mul
        · have h1 : (1 - (ω n / S : ℂ)) = ((1 - ω n / S : ℝ) : ℂ) := by push_cast; rfl
          rw [h1, Complex.norm_real, Real.norm_eq_abs]
        · calc
            ‖(ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n‖
                = ‖(ArithmeticFunction.liouville n : ℂ)‖ * ‖efn (α * n)‖ * ‖W n‖ := by
              simp only [norm_mul]
            _ ≤ 1 * 1 * (2 * (m : ℝ)) := by
              gcongr
              · exact norm_liouville_le_one n
              · rw [norm_efn]
              · exact hW_bd n
            _ = 2 * (m : ℝ) := by ring
        · positivity
        · positivity
      _ ≤ ∑ n ∈ Ioc 0 (4 * N), |1 - ω n / S| * (2 * (m : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hIco_sub (fun _ _ _ => by positivity)
      _ = ∑ n ∈ Ioc 0 (4 * N), (2 * (m : ℝ) / S) * |S - ω n| := by
        apply Finset.sum_congr rfl
        intro n _
        have heq : |1 - ω n / S| = |S - ω n| / S := by
          calc
            |1 - ω n / S| = |(S - ω n) / S| := by congr 1; field_simp
            _ = |S - ω n| / |S| := abs_div _ _
            _ = |S - ω n| / S := by rw [abs_of_pos hS_pos]
        rw [heq]
        ring
      _ = (2 * (m : ℝ) / S) * ∑ n ∈ Ioc 0 (4 * N), |S - ω n| := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (m : ℝ) / S) * ((4 * N : ℕ) * Real.sqrt (2 * S)) := by
        gcongr
      _ = 8 * Real.sqrt (2 / S) * (m : ℝ) * (N : ℝ) := by
        have hsqrt : Real.sqrt (2 * S) = S * Real.sqrt (2 / S) := by
          rw [show 2 * S = S ^ 2 * (2 / S) by field_simp, Real.sqrt_mul (by positivity),
            Real.sqrt_sq hS_pos.le]
        rw [hsqrt]
        push_cast
        field_simp
        ring
      _ ≤ (e / 3) * (m : ℝ) * (N : ℝ) := by gcongr
  have hsplit_ico : Pset = (range J).biUnion (fun j => (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime) :=
    ico_primes_biUnion J
  have hdisj : Set.PairwiseDisjoint (↑(range J) : Set ℕ)
      (fun j => (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime) :=
    ico_primes_disjoint J
  have hmain_sum :
      (∑ n ∈ Ico (b + 1) (b + N + 2 * m),
          ((ω n / S : ℂ) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n))) =
        (1 / (S : ℂ)) * ∑ j ∈ range J,
          ∑ p ∈ (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime,
            ∑ k ∈ range (4 * N / (2 ^ j * 2) + 1),
              (-(ArithmeticFunction.liouville k : ℂ)) * efn (α * ((p * k : ℕ) : ℝ)) * W (p * k) := by
    have hinner : ∀ p ∈ Pset,
        (∑ n ∈ Ico (b + 1) (b + N + 2 * m),
          (if p ∣ n then (1 : ℂ) else 0) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)) =
          ∑ k ∈ range (4 * N / p + 1),
            (-(ArithmeticFunction.liouville k : ℂ)) * efn (α * ((p * k : ℕ) : ℝ)) * W (p * k) := by
      intro p hp
      have hp_prime := hPset_prime p hp
      have hp_pos : 0 < p := hp_prime.pos
      have hbij :
          (∑ n ∈ Ico (b + 1) (b + N + 2 * m),
            (if p ∣ n then (1 : ℂ) else 0) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)) =
            ∑ n ∈ (Ico (b + 1) (b + N + 2 * m)).filter (fun n => p ∣ n),
              (ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hd : p ∣ n <;> simp [hd]
      rw [hbij]
      let K_p := 4 * N / p + 1
      have hsub_k :
          (∑ k ∈ range K_p,
            (-(ArithmeticFunction.liouville k : ℂ)) * efn (α * ((p * k : ℕ) : ℝ)) * W (p * k)) =
            ∑ k ∈ (range K_p).filter (fun k => p * k ∈ Ico (b + 1) (b + N + 2 * m)),
              (-(ArithmeticFunction.liouville k : ℂ)) * efn (α * ((p * k : ℕ) : ℝ)) * W (p * k) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : p * k ∈ Ico (b + 1) (b + N + 2 * m)
        · rw [if_pos hk]
        · rw [if_neg hk]
          rw [mem_Ico, not_and_or, not_le, not_lt] at hk
          have hW0 : W (p * k) = 0 := hW_supp (p * k) hk
          rw [hW0, mul_zero]
      rw [hsub_k]
      refine Finset.sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
      · intro n hn
        rw [mem_filter, mem_Ico] at hn
        rw [mem_filter, mem_range]
        have hnp : p * (n / p) = n := Nat.mul_div_cancel' hn.2
        refine ⟨?_, ?_⟩
        · have hn4 : n < 4 * N := by omega
          have hdiv : n / p ≤ 4 * N / p := Nat.div_le_div_right hn4.le
          omega
        · rw [hnp, mem_Ico]
          exact hn.1
      · intro n₁ hn₁ n₂ hn₂ hdiv
        rw [mem_filter] at hn₁ hn₂
        rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, hdiv]
      · intro k hk
        rw [mem_filter, mem_range] at hk
        refine ⟨p * k, ?_, ?_⟩
        · rw [mem_filter]
          exact ⟨hk.2, dvd_mul_right p k⟩
        · exact Nat.mul_div_cancel_left k hp_pos
      · intro n hn
        rw [mem_filter] at hn
        have hnp : p * (n / p) = n := Nat.mul_div_cancel' hn.2
        conv_lhs => rw [← hnp]
        rw [liouville_prime_mul p (n / p) hp_prime]
    have hpad_k : ∀ j ∈ range J, ∀ p ∈ (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime,
        (∑ k ∈ range (4 * N / p + 1),
          (-(ArithmeticFunction.liouville k : ℂ)) * efn (α * ((p * k : ℕ) : ℝ)) * W (p * k)) =
          ∑ k ∈ range (4 * N / (2 ^ j * 2) + 1),
            (-(ArithmeticFunction.liouville k : ℂ)) * efn (α * ((p * k : ℕ) : ℝ)) * W (p * k) := by
      intro j _ p hp
      rw [mem_filter, mem_Ico] at hp
      have hK_mono : 4 * N / p + 1 ≤ 4 * N / (2 ^ j * 2) + 1 :=
        Nat.add_le_add_right (Nat.div_le_div_left hp.1.1 (by positivity)) 1
      symm
      rw [← Finset.sum_subset (Finset.range_mono hK_mono)]
      intro k hk hkn
      rw [mem_range] at hk hkn
      have hnot : p * k < b + 1 ∨ b + N + 2 * m ≤ p * k := by
        right
        have hge : 4 * N / p + 1 ≤ k := by omega
        have hp_pos : 0 < p := hp.2.pos
        have h4N : 4 * N < p * (4 * N / p + 1) := by
          have := Nat.div_add_mod (4 * N) p
          have := Nat.mod_lt (4 * N) hp_pos
          nlinarith
        have hpk : 4 * N < p * k := h4N.trans_le (Nat.mul_le_mul_left p hge)
        omega
      have hW0 : W (p * k) = 0 := hW_supp (p * k) hnot
      rw [hW0, mul_zero]
    have hrew :
        (∑ n ∈ Ico (b + 1) (b + N + 2 * m),
          ((ω n / S : ℂ) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n))) =
          (1 / (S : ℂ)) * ∑ p ∈ Pset, ∑ n ∈ Ico (b + 1) (b + N + 2 * m),
            (if p ∣ n then (1 : ℂ) else 0) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n) := by
      have h1 : ∀ n, ((ω n / S : ℂ) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)) =
          (1 / (S : ℂ)) * ∑ p ∈ Pset,
            (if p ∣ n then (1 : ℂ) else 0) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n) := by
        intro n
        have hω : (ω n : ℂ) = ∑ p ∈ Pset, (if p ∣ n then (1 : ℂ) else 0) := by
          simp only [ω, Complex.ofReal_sum]
          apply Finset.sum_congr rfl
          intro p _
          by_cases hd : p ∣ n <;> simp [hd]
        rw [← Finset.sum_mul, ← hω]
        ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    rw [hrew]
    congr 1
    rw [Finset.sum_congr rfl (fun p hp => hinner p hp)]
    conv_lhs => rw [hsplit_ico, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro j hj
    exact Finset.sum_congr rfl (fun p hp => hpad_k j hj p hp)
  have hmain_bd :
      ‖∑ n ∈ Ico (b + 1) (b + N + 2 * m),
          ((ω n / S : ℂ) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n))‖ ≤
        (2 * e / 3) * (m : ℝ) * (N : ℝ) := by
    rw [hmain_sum, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hS_pos]
    have hj_bd : ∀ j ∈ range J,
        ‖∑ p ∈ (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime,
            ∑ k ∈ range (4 * N / (2 ^ j * 2) + 1),
              (-(ArithmeticFunction.liouville k : ℂ)) * efn (α * ((p * k : ℕ) : ℝ)) * W (p * k)‖ ≤
          15 * Real.sqrt (1 / ((2 ^ j * 2 : ℕ) : ℝ)) * (m : ℝ) * (N : ℝ) +
            10 * Real.sqrt (13 * δ) *
              (∑ p ∈ (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime, (1 : ℝ) / p) *
              (m : ℝ) * (N : ℝ) := by
      intro j hj
      rw [mem_range] at hj
      have hPj_lo : 2 ≤ 2 ^ j * 2 := by
        have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
        omega
      have hPj_hi : 2 * (2 ^ j * 2) ≤ P₂ := by
        have : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
        have hpow : 2 * (2 ^ j * 2) = 2 ^ (j + 1) * 2 := by ring
        omega
      exact dyadic_block_bound W N m (2 ^ j * 2) P₂ Q L α hN_P2 ⟨hPj_lo, hPj_hi⟩
        hm_pos hmN hQ_pos hL_pos hPQ hminor hW_bd hW_lip δ hδ_pos hL_lo hL_hi hQ_lo
    have hS_split :
        (∑ j ∈ range J, ∑ p ∈ (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime, (1 : ℝ) / p) = S := by
      dsimp [S]
      rw [hsplit_ico, Finset.sum_biUnion hdisj]
    have h60 : 60 / S ≤ e / 3 := by
      have h1 : 180 / e ≤ S := by
        have : 180 / e ≤ S₀ := by
          dsimp [S₀]
          have h200 : 180 / e ≤ 200 / e := by gcongr; norm_num
          linarith [show 0 < 3600 / e ^ 2 by positivity]
        exact this.trans hS_ge
      rw [div_le_iff₀ hS_pos]
      have h2 := (div_le_iff₀ he).mp h1
      linarith
    have h10 : 10 * Real.sqrt (13 * δ) ≤ e / 3 := by
      have h13 : 13 * δ ≤ (e / 30) ^ 2 := by
        dsimp [δ]
        nlinarith [sq_nonneg e]
      calc
        10 * Real.sqrt (13 * δ) ≤ 10 * Real.sqrt ((e / 30) ^ 2) := by gcongr
        _ = 10 * (e / 30) := by rw [Real.sqrt_sq (by positivity)]
        _ = e / 3 := by ring
    calc
      1 / S * ‖∑ j ∈ range J, ∑ p ∈ (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime,
          ∑ k ∈ range (4 * N / (2 ^ j * 2) + 1),
            (-(ArithmeticFunction.liouville k : ℂ)) * efn (α * ((p * k : ℕ) : ℝ)) * W (p * k)‖
          ≤ 1 / S * ∑ j ∈ range J,
            ‖∑ p ∈ (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime,
              ∑ k ∈ range (4 * N / (2 ^ j * 2) + 1),
                (-(ArithmeticFunction.liouville k : ℂ)) * efn (α * ((p * k : ℕ) : ℝ)) * W (p * k)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ 1 / S * ∑ j ∈ range J,
            (15 * Real.sqrt (1 / ((2 ^ j * 2 : ℕ) : ℝ)) * (m : ℝ) * (N : ℝ) +
              10 * Real.sqrt (13 * δ) *
                (∑ p ∈ (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime, (1 : ℝ) / p) *
                (m : ℝ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hj_bd) (by positivity)
      _ = (15 / S * ∑ j ∈ range J, Real.sqrt (1 / ((2 ^ j * 2 : ℕ) : ℝ))) * (m : ℝ) * (N : ℝ) +
            10 * Real.sqrt (13 * δ) * (1 / S * ∑ j ∈ range J,
              ∑ p ∈ (Ico (2 ^ j * 2) (2 * (2 ^ j * 2))).filter Nat.Prime, (1 : ℝ) / p) *
              (m : ℝ) * (N : ℝ) := by
        rw [Finset.sum_add_distrib]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      _ ≤ (15 / S * 4) * (m : ℝ) * (N : ℝ) + 10 * Real.sqrt (13 * δ) * (1 / S * S) * (m : ℝ) * (N : ℝ) := by
        rw [hS_split]
        gcongr
        exact geom_half_pow_sum_le J
      _ = (60 / S) * (m : ℝ) * (N : ℝ) + 10 * Real.sqrt (13 * δ) * (m : ℝ) * (N : ℝ) := by
        field_simp
        ring
      _ ≤ (e / 3) * (m : ℝ) * (N : ℝ) + (e / 3) * (m : ℝ) * (N : ℝ) := by gcongr
      _ = (2 * e / 3) * (m : ℝ) * (N : ℝ) := by ring
  have hsum_split :
      (∑ n ∈ Ico (b + 1) (b + N + 2 * m), (ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n) =
        (∑ n ∈ Ico (b + 1) (b + N + 2 * m),
          (1 - (ω n / S : ℂ)) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)) +
        ∑ n ∈ Ico (b + 1) (b + N + 2 * m),
          (ω n / S : ℂ) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hLHS_eq, hsum_split]
  calc
    ((∑ n ∈ Ico (b + 1) (b + N + 2 * m),
          (1 - (ω n / S : ℂ)) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)) +
        ∑ n ∈ Ico (b + 1) (b + N + 2 * m),
          (ω n / S : ℂ) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)).re
        ≤ ‖(∑ n ∈ Ico (b + 1) (b + N + 2 * m),
            (1 - (ω n / S : ℂ)) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)) +
          ∑ n ∈ Ico (b + 1) (b + N + 2 * m),
            (ω n / S : ℂ) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)‖ :=
      Complex.re_le_norm _
    _ ≤ ‖∑ n ∈ Ico (b + 1) (b + N + 2 * m),
            (1 - (ω n / S : ℂ)) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)‖ +
          ‖∑ n ∈ Ico (b + 1) (b + N + 2 * m),
            (ω n / S : ℂ) * ((ArithmeticFunction.liouville n : ℂ) * efn (α * n) * W n)‖ :=
      norm_add_le _ _
    _ ≤ (e / 3) * (m : ℝ) * (N : ℝ) + (2 * e / 3) * (m : ℝ) * (N : ℝ) := add_le_add hTK_err hmain_bd
    _ = e * (m : ℝ) * (N : ℝ) := by ring
