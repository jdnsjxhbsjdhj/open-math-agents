import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1
import Mathlib

-- Step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point.R1.H1.R1.H2
-- Credit: @chrisneeley

namespace OMA.Proof_ChowlaLiouvilleConjecture_averaged_two_point_R1_H1_R1_H2

open Finset

private lemma ortho_sum {M : ℕ} (hM : 0 < M) {d : ℤ} (hd1 : -(M : ℤ) < d) (hd2 : d < (M : ℤ)) :
    (∑ k ∈ range M, Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (d : ℝ)) : ℝ) * Complex.I)) =
      if d = 0 then (M : ℂ) else 0 := by
  let z : ℂ := Complex.exp (((2 * Real.pi * (d : ℝ) / (M : ℝ)) : ℝ) * Complex.I)
  have hterm : ∀ k : ℕ,
      Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (d : ℝ)) : ℝ) * Complex.I) = z ^ k := by
    intro k
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  split_ifs with hd0
  · subst hd0
    have hz : z = 1 := by simp [z]
    simp [hz]
  · have hzM : z ^ M = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      have hexp : (M : ℂ) * (((2 * Real.pi * (d : ℝ) / (M : ℝ)) : ℝ) * Complex.I) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hMne]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have hz1 : z ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      have hq : ((d : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [← hn]
        push_cast
        ring
      have hdm : (d : ℂ) / (M : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi hq
      have hdm' : (d : ℂ) = (n : ℂ) * (M : ℂ) := (div_eq_iff hMne).mp hdm
      have hdmZ : d = n * (M : ℤ) := by exact_mod_cast hdm'
      have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
      rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
      · have : n * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
        omega
      · simp at hdmZ; exact hd0 hdmZ
      · have : (M : ℤ) ≤ n * (M : ℤ) := by nlinarith
        omega
    rw [geom_sum_eq hz1, hzM, sub_self, zero_div]

private lemma parseval_sum {m : ℕ} (hm : 0 < m) (a : ℕ → ℝ) :
    (∑ k ∈ range (2 * m),
      ‖∑ j ∈ range m, (a j : ℂ) *
        Complex.exp (-((2 * Real.pi * ((k : ℝ) / ((2 * m : ℕ) : ℝ)) * (j : ℝ) : ℝ) * Complex.I))‖ ^ 2) =
      ((2 * m : ℕ) : ℝ) * ∑ j ∈ range m, (a j) ^ 2 := by
  set M := 2 * m with hM_def
  have hM : 0 < M := by omega
  have hC :
      ((∑ k ∈ range M,
        ‖∑ j ∈ range m, (a j : ℂ) *
          Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (j : ℝ) : ℝ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ) * ∑ j ∈ range m, (a j) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow]
    have hnorm : ∀ k ∈ range M,
        ((‖∑ j ∈ range m, (a j : ℂ) *
          Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (j : ℝ) : ℝ) * Complex.I))‖ : ℂ) ^ 2) =
        (∑ j₁ ∈ range m, ∑ j₂ ∈ range m,
          (a j₁ : ℂ) * (a j₂ : ℂ) *
            Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ℝ)) : ℝ) * Complex.I)) := by
      intro k _
      set S := ∑ j ∈ range m, (a j : ℂ) *
        Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (j : ℝ) : ℝ) * Complex.I))
      have hmc : S * starRingEnd ℂ S = ((‖S‖ : ℂ) ^ 2) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [← hmc]
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (j₂ : ℝ) : ℝ) * Complex.I)) =
          ((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (j₂ : ℝ) : ℝ) * Complex.I) := by
        rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hconj]
      calc (a j₁ : ℂ) * Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (j₁ : ℝ) : ℝ) * Complex.I)) *
            ((a j₂ : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (j₂ : ℝ) : ℝ) * Complex.I)))
          = (a j₁ : ℂ) * (a j₂ : ℂ) *
            (Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (j₁ : ℝ) : ℝ) * Complex.I)) *
              Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (j₂ : ℝ) : ℝ) * Complex.I))) := by ring
        _ = (a j₁ : ℂ) * (a j₂ : ℂ) *
            Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ℝ)) : ℝ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
    rw [Finset.sum_congr rfl hnorm]
    rw [Finset.sum_comm]
    have hswap : ∀ j₁ ∈ range m,
        (∑ k ∈ range M, ∑ j₂ ∈ range m,
          (a j₁ : ℂ) * (a j₂ : ℂ) *
            Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ℝ)) : ℝ) * Complex.I)) =
        (M : ℂ) * (a j₁ : ℂ) ^ 2 := by
      intro j₁ hj₁
      rw [Finset.sum_comm]
      have hinner : ∀ j₂ ∈ range m,
          (∑ k ∈ range M, (a j₁ : ℂ) * (a j₂ : ℂ) *
            Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ℝ)) : ℝ) * Complex.I)) =
          if j₂ = j₁ then (M : ℂ) * (a j₁ : ℂ) ^ 2 else 0 := by
        intro j₂ hj₂
        rw [← Finset.mul_sum]
        have hj₁' : j₁ < m := List.mem_range.mp hj₁
        have hj₂' : j₂ < m := List.mem_range.mp hj₂
        rw [ortho_sum hM (d := (j₂ : ℤ) - (j₁ : ℤ)) (by omega) (by omega)]
        by_cases heq : j₂ = j₁
        · subst heq; simp [pow_two]; ring
        · have hne : (j₂ : ℤ) - (j₁ : ℤ) ≠ 0 := by omega
          simp [heq, hne]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (range m) j₁, if_pos hj₁]
    rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, Complex.ofReal_natCast]
  exact_mod_cast hC

private lemma conv_identity {m : ℕ} (hm : 0 < m) (A B G : ℕ → ℝ) :
    ((2 * m : ℕ) : ℂ) * (∑ s ∈ range m, ∑ h ∈ range m, (A s : ℂ) * (B h : ℂ) * (G (s + h) : ℂ)) =
      ∑ k ∈ range (2 * m),
        (∑ r ∈ range (2 * m), (G r : ℂ) * Complex.exp ((2 * Real.pi * ((k : ℝ) / ((2 * m : ℕ) : ℝ)) * (r : ℝ) : ℝ) * Complex.I)) *
        (∑ s ∈ range m, (A s : ℂ) * Complex.exp (-((2 * Real.pi * ((k : ℝ) / ((2 * m : ℕ) : ℝ)) * (s : ℝ) : ℝ) * Complex.I))) *
        (∑ h ∈ range m, (B h : ℂ) * Complex.exp (-((2 * Real.pi * ((k : ℝ) / ((2 * m : ℕ) : ℝ)) * (h : ℝ) : ℝ) * Complex.I))) := by
  set M := 2 * m with hM_def
  have hM : 0 < M := by omega
  have hexp : ∀ k ∈ range M,
      (∑ r ∈ range M, (G r : ℂ) * Complex.exp ((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (r : ℝ) : ℝ) * Complex.I)) *
      (∑ s ∈ range m, (A s : ℂ) * Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (s : ℝ) : ℝ) * Complex.I))) *
      (∑ h ∈ range m, (B h : ℂ) * Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (h : ℝ) : ℝ) * Complex.I))) =
      ∑ s ∈ range m, ∑ h ∈ range m, ∑ r ∈ range M,
        (A s : ℂ) * (B h : ℂ) * (G r : ℂ) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (((r : ℤ) - (s : ℤ) - (h : ℤ) : ℤ) : ℝ)) : ℝ) * Complex.I) := by
    intro k _
    rw [Finset.sum_mul, Finset.sum_mul]
    calc (∑ x ∈ range M,
            ((G x : ℂ) * Complex.exp ((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (x : ℝ) : ℝ) * Complex.I) *
              ∑ s ∈ range m, (A s : ℂ) * Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (s : ℝ) : ℝ) * Complex.I))) *
            ∑ h ∈ range m, (B h : ℂ) * Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (h : ℝ) : ℝ) * Complex.I)))
        = ∑ r ∈ range M, ∑ s ∈ range m, ∑ h ∈ range m,
            (A s : ℂ) * (B h : ℂ) * (G r : ℂ) *
              Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (((r : ℤ) - (s : ℤ) - (h : ℤ) : ℤ) : ℝ)) : ℝ) * Complex.I) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun h _ => ?_
          have hE :
              Complex.exp ((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (r : ℝ) : ℝ) * Complex.I) *
              Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (s : ℝ) : ℝ) * Complex.I)) *
              Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (h : ℝ) : ℝ) * Complex.I)) =
              Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (((r : ℤ) - (s : ℤ) - (h : ℤ) : ℤ) : ℝ)) : ℝ) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1; push_cast; ring
          calc (G r : ℂ) * Complex.exp ((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (r : ℝ) : ℝ) * Complex.I) *
                ((A s : ℂ) * Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (s : ℝ) : ℝ) * Complex.I))) *
                ((B h : ℂ) * Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (h : ℝ) : ℝ) * Complex.I)))
              = (A s : ℂ) * (B h : ℂ) * (G r : ℂ) *
                (Complex.exp ((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (r : ℝ) : ℝ) * Complex.I) *
                  Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (s : ℝ) : ℝ) * Complex.I)) *
                  Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (h : ℝ) : ℝ) * Complex.I))) := by ring
            _ = _ := by rw [hE]
      _ = ∑ s ∈ range m, ∑ h ∈ range m, ∑ r ∈ range M,
            (A s : ℂ) * (B h : ℂ) * (G r : ℂ) *
              Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (((r : ℤ) - (s : ℤ) - (h : ℤ) : ℤ) : ℝ)) : ℝ) * Complex.I) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
  symm
  rw [Finset.sum_congr rfl hexp]
  rw [Finset.sum_comm]
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  symm
  rw [Finset.sum_comm]
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  symm
  rw [Finset.sum_comm]
  have hs' : s < m := List.mem_range.mp hs
  have hh' : h < m := List.mem_range.mp hh
  have hinner : ∀ r ∈ range M,
      (∑ k ∈ range M, (A s : ℂ) * (B h : ℂ) * (G r : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (((r : ℤ) - (s : ℤ) - (h : ℤ) : ℤ) : ℝ)) : ℝ) * Complex.I)) =
      if r = s + h then (M : ℂ) * ((A s : ℂ) * (B h : ℂ) * (G (s + h) : ℂ)) else 0 := by
    intro r hr
    rw [← Finset.mul_sum]
    have hr' : r < M := List.mem_range.mp hr
    rw [ortho_sum hM (d := (r : ℤ) - (s : ℤ) - (h : ℤ)) (by omega) (by omega)]
    by_cases heq : r = s + h
    · subst heq; simp; ring
    · have hne : (r : ℤ) - (s : ℤ) - (h : ℤ) ≠ 0 := by omega
      simp [heq, hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (range M) (s + h)]
  have hsh : s + h ∈ range M := Finset.mem_range.mpr (by omega)
  rw [if_pos hsh]

private lemma shift_error {N s : ℕ} (hs : s ≤ N) (u : ℕ → ℝ) (hu : ∀ t, |u t| ≤ 1) :
    |(∑ x ∈ range N, u x) - (∑ x ∈ range N, u (x + s))| ≤ 2 * (s : ℝ) := by
  have h1 : (∑ x ∈ range N, u x) = (∑ x ∈ range s, u x) + (∑ x ∈ range (N - s), u (s + x)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hs]
    exact Finset.sum_range_add u s (N - s)
  have h2 : (∑ x ∈ range N, u (x + s)) =
      (∑ x ∈ range (N - s), u (x + s)) + (∑ x ∈ range s, u (N - s + x + s)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs]
    exact Finset.sum_range_add (fun x => u (x + s)) (N - s) s
  have hmid : (∑ x ∈ range (N - s), u (s + x)) = (∑ x ∈ range (N - s), u (x + s)) := by
    refine Finset.sum_congr rfl fun x _ => by rw [Nat.add_comm]
  rw [h1, h2, hmid]
  have hsub : (∑ x ∈ range s, u x) + (∑ x ∈ range (N - s), u (x + s)) -
      ((∑ x ∈ range (N - s), u (x + s)) + ∑ x ∈ range s, u (N - s + x + s)) =
      (∑ x ∈ range s, u x) - (∑ x ∈ range s, u (N - s + x + s)) := by ring
  rw [hsub]
  have hb1 : |∑ x ∈ range s, u x| ≤ (s : ℝ) := by
    calc |∑ x ∈ range s, u x| ≤ ∑ x ∈ range s, |u x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ range s, (1 : ℝ) := Finset.sum_le_sum fun x _ => hu x
      _ = (s : ℝ) := by simp
  have hb2 : |∑ x ∈ range s, u (N - s + x + s)| ≤ (s : ℝ) := by
    calc |∑ x ∈ range s, u (N - s + x + s)| ≤ ∑ x ∈ range s, |u (N - s + x + s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ range s, (1 : ℝ) := Finset.sum_le_sum fun x _ => hu _
      _ = (s : ℝ) := by simp
  calc |(∑ x ∈ range s, u x) - (∑ x ∈ range s, u (N - s + x + s))|
      ≤ |∑ x ∈ range s, u x| + |∑ x ∈ range s, u (N - s + x + s)| := abs_sub _ _
    _ ≤ (s : ℝ) + (s : ℝ) := add_le_add hb1 hb2
    _ = 2 * (s : ℝ) := by ring

private lemma cauchy_schwarz_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, a i * b i) ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hsq : (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i * b i := Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hb i hi)
  have hA_nonneg : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB_nonneg : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sqrt_mul hA_nonneg]
  exact Real.le_sqrt_of_sq_le hsq

lemma main_proof :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1.H2 := by
  intro f g hf hg N m b e hm hmN he hfourier
  set M := 2 * m with hM_def
  have hMpos : 0 < M := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  let ε : ℕ → ℝ := fun h => if 0 ≤ ∑ x ∈ range N, f (x + 1) * g (b + x + h + 1) then 1 else -1
  have hε_abs : ∀ h, |ε h| = 1 := fun h => by
    dsimp only [ε]; split_ifs <;> norm_num
  have hε_sq : ∀ h, (ε h) ^ 2 = 1 := fun h => by
    dsimp only [ε]; split_ifs <;> norm_num
  have hε_eq : ∀ h, |∑ x ∈ range N, f (x + 1) * g (b + x + h + 1)| =
      ε h * ∑ x ∈ range N, f (x + 1) * g (b + x + h + 1) := fun h => by
    dsimp only [ε]
    split_ifs with h0
    · rw [abs_of_nonneg h0, one_mul]
    · rw [abs_of_neg (not_le.mp h0)]; ring
  -- Step 1: Shift-averaging
  let T : ℝ := ∑ x ∈ range N, ∑ s ∈ range m, ∑ h ∈ range m,
    f (x + s + 1) * ε h * g (b + x + s + h + 1)
  have hshift_sum : (m : ℝ) * (∑ h ∈ range m, |∑ x ∈ range N, f (x + 1) * g (b + x + h + 1)|) ≤
      T + (m : ℝ) ^ 3 := by
    have hlhs : (m : ℝ) * (∑ h ∈ range m, |∑ x ∈ range N, f (x + 1) * g (b + x + h + 1)|) =
        ∑ h ∈ range m, ∑ s ∈ range m, ε h * (∑ x ∈ range N, f (x + 1) * g (b + x + h + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hε_eq]
    have hT_eq : T = ∑ h ∈ range m, ∑ s ∈ range m,
        ε h * (∑ x ∈ range N, f (x + s + 1) * g (b + x + s + h + 1)) := by
      dsimp only [T]
      rw [Finset.sum_comm]
      trans (∑ s ∈ range m, ∑ h ∈ range m, ∑ x ∈ range N, f (x + s + 1) * ε h * g (b + x + s + h + 1))
      · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
    rw [hlhs, hT_eq]
    have hdiff : (∑ h ∈ range m, ∑ s ∈ range m, ε h * (∑ x ∈ range N, f (x + 1) * g (b + x + h + 1))) -
        (∑ h ∈ range m, ∑ s ∈ range m, ε h * (∑ x ∈ range N, f (x + s + 1) * g (b + x + s + h + 1))) ≤
        (m : ℝ) ^ 3 := by
      rw [← Finset.sum_sub_distrib]
      calc (∑ h ∈ range m, ((∑ s ∈ range m, ε h * ∑ x ∈ range N, f (x + 1) * g (b + x + h + 1)) -
              ∑ s ∈ range m, ε h * ∑ x ∈ range N, f (x + s + 1) * g (b + x + s + h + 1)))
          ≤ ∑ h ∈ range m, (m : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun h _ => ?_
            rw [← Finset.sum_sub_distrib]
            calc (∑ s ∈ range m, (ε h * ∑ x ∈ range N, f (x + 1) * g (b + x + h + 1) -
                    ε h * ∑ x ∈ range N, f (x + s + 1) * g (b + x + s + h + 1)))
                ≤ ∑ s ∈ range m, 2 * (s : ℝ) := by
                  refine Finset.sum_le_sum fun s hs => ?_
                  have hs_lt : s < m := Finset.mem_range.mp hs
                  have hsub : ε h * (∑ x ∈ range N, f (x + 1) * g (b + x + h + 1)) -
                      ε h * (∑ x ∈ range N, f (x + s + 1) * g (b + x + s + h + 1)) =
                      ε h * ((∑ x ∈ range N, f (x + 1) * g (b + x + h + 1)) -
                        (∑ x ∈ range N, f (x + s + 1) * g (b + x + s + h + 1))) := by ring
                  rw [hsub]
                  calc _ ≤ |ε h * ((∑ x ∈ range N, f (x + 1) * g (b + x + h + 1)) -
                              (∑ x ∈ range N, f (x + s + 1) * g (b + x + s + h + 1)))| := le_abs_self _
                    _ = |(∑ x ∈ range N, f (x + 1) * g (b + x + h + 1)) -
                          (∑ x ∈ range N, f (x + s + 1) * g (b + x + s + h + 1))| := by
                        rw [abs_mul, hε_abs, one_mul]
                    _ ≤ 2 * (s : ℝ) := by
                        have hse := shift_error (by omega : s ≤ N)
                          (fun t => f (t + 1) * g (b + t + h + 1))
                          (fun t => by rw [abs_mul]; exact mul_le_one₀ (hf _) (abs_nonneg _) (hg _))
                        have heq2 : (∑ x ∈ range N, f (x + s + 1) * g (b + (x + s) + h + 1)) =
                            (∑ x ∈ range N, f (x + s + 1) * g (b + x + s + h + 1)) := by
                          refine Finset.sum_congr rfl fun x _ => by ring_nf
                        rwa [heq2] at hse
              _ ≤ (m : ℝ) ^ 2 := by
                  have hnat : 2 * (∑ s ∈ range m, s) ≤ m ^ 2 := by
                    calc 2 * (∑ s ∈ range m, s) = (∑ s ∈ range m, s) * 2 := Nat.mul_comm _ _
                      _ = m * (m - 1) := Finset.sum_range_id_mul_two m
                      _ ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
                      _ = m ^ 2 := by ring
                  have hcast : (∑ s ∈ range m, 2 * (s : ℝ)) = ((2 * ∑ s ∈ range m, s : ℕ) : ℝ) := by
                    rw [← Finset.mul_sum]; push_cast; rfl
                  rw [hcast]
                  exact_mod_cast hnat
        _ = (m : ℝ) ^ 3 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  -- Step 2: Bound T via discrete Fourier transform + Cauchy-Schwarz
  let Ghat : ℕ → ℕ → ℂ := fun x k =>
    ∑ r ∈ range M, (g (b + x + r + 1) : ℂ) *
      Complex.exp ((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (r : ℝ) : ℝ) * Complex.I)
  let Ahat : ℕ → ℕ → ℂ := fun x k =>
    ∑ s ∈ range m, (f (x + s + 1) : ℂ) *
      Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (s : ℝ) : ℝ) * Complex.I))
  let Bhat : ℕ → ℂ := fun k =>
    ∑ h ∈ range m, (ε h : ℂ) *
      Complex.exp (-((2 * Real.pi * ((k : ℝ) / (M : ℝ)) * (h : ℝ) : ℝ) * Complex.I))
  have hMT_eq : ((M : ℂ) * (T : ℂ)) = ∑ k ∈ range M, Bhat k * ∑ x ∈ range N, Ghat x k * Ahat x k := by
    dsimp only [T]
    push_cast
    rw [Finset.mul_sum]
    have hinner : ∀ x ∈ range N,
        (M : ℂ) * (∑ s ∈ range m, ∑ h ∈ range m, (f (x + s + 1) : ℂ) * (ε h : ℂ) * (g (b + x + s + h + 1) : ℂ)) =
        ∑ k ∈ range M, Ghat x k * Ahat x k * Bhat k := by
      intro x _
      have hcid := conv_identity hm (fun s => f (x + s + 1)) ε (fun r => g (b + x + r + 1))
      have heqg : ∀ s h, g (b + x + (s + h) + 1) = g (b + x + s + h + 1) := fun s h => by ring_nf
      simp_rw [heqg] at hcid
      exact hcid
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hMT_bound : (M : ℝ) * T ≤ (M : ℝ) * (Real.sqrt e * (m : ℝ) ^ 2 * (N : ℝ)) := by
    have hT_le : (M : ℝ) * T ≤ ‖(M : ℂ) * (T : ℂ)‖ := by
      have h1 : (M : ℝ) * T = ((M : ℂ) * (T : ℂ)).re := by
        simp [Complex.mul_re]
      rw [h1]
      exact Complex.re_le_norm _
    have htri : ‖(M : ℂ) * (T : ℂ)‖ ≤
        ∑ k ∈ range M, ‖Bhat k‖ * ∑ x ∈ range N, ‖Ghat x k‖ * ‖Ahat x k‖ := by
      rw [hMT_eq]
      calc ‖∑ k ∈ range M, Bhat k * ∑ x ∈ range N, Ghat x k * Ahat x k‖
          ≤ ∑ k ∈ range M, ‖Bhat k * ∑ x ∈ range N, Ghat x k * Ahat x k‖ := norm_sum_le _ _
        _ = ∑ k ∈ range M, ‖Bhat k‖ * ‖∑ x ∈ range N, Ghat x k * Ahat x k‖ := by
            refine Finset.sum_congr rfl fun k _ => norm_mul _ _
        _ ≤ ∑ k ∈ range M, ‖Bhat k‖ * ∑ x ∈ range N, ‖Ghat x k‖ * ‖Ahat x k‖ := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖∑ x ∈ range N, Ghat x k * Ahat x k‖
                ≤ ∑ x ∈ range N, ‖Ghat x k * Ahat x k‖ := norm_sum_le _ _
              _ = ∑ x ∈ range N, ‖Ghat x k‖ * ‖Ahat x k‖ := by
                  refine Finset.sum_congr rfl fun x _ => norm_mul _ _
    have hcs_x : ∀ k ∈ range M,
        (∑ x ∈ range N, ‖Ghat x k‖ * ‖Ahat x k‖) ≤
          Real.sqrt (e * (m : ℝ) ^ 2 * (N : ℝ)) * Real.sqrt (∑ x ∈ range N, ‖Ahat x k‖ ^ 2) := by
      intro k _
      have h1 := cauchy_schwarz_sqrt (range N) (fun x => ‖Ghat x k‖) (fun x => ‖Ahat x k‖)
        (fun x _ => norm_nonneg _) (fun x _ => norm_nonneg _)
      have hG : (∑ x ∈ range N, ‖Ghat x k‖ ^ 2) ≤ e * (m : ℝ) ^ 2 * (N : ℝ) :=
        hfourier ((k : ℝ) / (M : ℝ))
      exact h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hG) (Real.sqrt_nonneg _))
    have hstep_k : (∑ k ∈ range M, ‖Bhat k‖ * ∑ x ∈ range N, ‖Ghat x k‖ * ‖Ahat x k‖) ≤
        Real.sqrt (e * (m : ℝ) ^ 2 * (N : ℝ)) *
          (∑ k ∈ range M, ‖Bhat k‖ * Real.sqrt (∑ x ∈ range N, ‖Ahat x k‖ ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      calc ‖Bhat k‖ * ∑ x ∈ range N, ‖Ghat x k‖ * ‖Ahat x k‖
          ≤ ‖Bhat k‖ * (Real.sqrt (e * (m : ℝ) ^ 2 * (N : ℝ)) * Real.sqrt (∑ x ∈ range N, ‖Ahat x k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcs_x k hk) (norm_nonneg _)
        _ = Real.sqrt (e * (m : ℝ) ^ 2 * (N : ℝ)) * (‖Bhat k‖ * Real.sqrt (∑ x ∈ range N, ‖Ahat x k‖ ^ 2)) := by ring
    have hcs_k : (∑ k ∈ range M, ‖Bhat k‖ * Real.sqrt (∑ x ∈ range N, ‖Ahat x k‖ ^ 2)) ≤
        Real.sqrt (∑ k ∈ range M, ‖Bhat k‖ ^ 2) *
          Real.sqrt (∑ k ∈ range M, ∑ x ∈ range N, ‖Ahat x k‖ ^ 2) := by
      have h1 := cauchy_schwarz_sqrt (range M)
        (fun k => ‖Bhat k‖)
        (fun k => Real.sqrt (∑ x ∈ range N, ‖Ahat x k‖ ^ 2))
        (fun k _ => norm_nonneg _)
        (fun k _ => Real.sqrt_nonneg _)
      have hsq : ∀ k ∈ range M, (Real.sqrt (∑ x ∈ range N, ‖Ahat x k‖ ^ 2)) ^ 2 =
          ∑ x ∈ range N, ‖Ahat x k‖ ^ 2 := fun k _ =>
        Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
      rwa [Finset.sum_congr rfl hsq] at h1
    have hB_pars : (∑ k ∈ range M, ‖Bhat k‖ ^ 2) = (M : ℝ) * (m : ℝ) := by
      rw [parseval_sum hm ε]
      simp [hε_sq, hM_def]
    have hA_pars : (∑ k ∈ range M, ∑ x ∈ range N, ‖Ahat x k‖ ^ 2) ≤ (M : ℝ) * (m : ℝ) * (N : ℝ) := by
      rw [Finset.sum_comm]
      calc (∑ x ∈ range N, ∑ k ∈ range M, ‖Ahat x k‖ ^ 2)
          = ∑ x ∈ range N, (M : ℝ) * ∑ s ∈ range m, (f (x + s + 1)) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => parseval_sum hm (fun s => f (x + s + 1))
        _ ≤ ∑ _x ∈ range N, (M : ℝ) * (m : ℝ) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ hMR.le
            calc (∑ s ∈ range m, (f (x + s + 1)) ^ 2)
                ≤ ∑ _s ∈ range m, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun s _ => ?_
                  have hfs := hf (x + s + 1)
                  nlinarith [abs_le.mp hfs]
              _ = (m : ℝ) := by simp
        _ = (M : ℝ) * (m : ℝ) * (N : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hprod : Real.sqrt (e * (m : ℝ) ^ 2 * (N : ℝ)) *
        (Real.sqrt ((M : ℝ) * (m : ℝ)) * Real.sqrt ((M : ℝ) * (m : ℝ) * (N : ℝ))) =
        (M : ℝ) * (Real.sqrt e * (m : ℝ) ^ 2 * (N : ℝ)) := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have h1 : Real.sqrt (e * (m : ℝ) ^ 2 * (N : ℝ)) = Real.sqrt e * (m : ℝ) * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_mul (mul_nonneg he (sq_nonneg _)), Real.sqrt_mul he, Real.sqrt_sq hmR.le]
      have h2 : Real.sqrt ((M : ℝ) * (m : ℝ)) * Real.sqrt ((M : ℝ) * (m : ℝ) * (N : ℝ)) =
          (M : ℝ) * (m : ℝ) * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_mul (mul_nonneg hMR.le hmR.le), ← mul_assoc,
            Real.mul_self_sqrt (mul_nonneg hMR.le hmR.le)]
      rw [h1, h2]
      have hNsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN0
      calc Real.sqrt e * (m : ℝ) * Real.sqrt (N : ℝ) * ((M : ℝ) * (m : ℝ) * Real.sqrt (N : ℝ))
          = (M : ℝ) * (Real.sqrt e * (m : ℝ) ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ))) := by ring
        _ = (M : ℝ) * (Real.sqrt e * (m : ℝ) ^ 2 * (N : ℝ)) := by rw [hNsq]
    calc (M : ℝ) * T
        ≤ ‖(M : ℂ) * (T : ℂ)‖ := hT_le
      _ ≤ ∑ k ∈ range M, ‖Bhat k‖ * ∑ x ∈ range N, ‖Ghat x k‖ * ‖Ahat x k‖ := htri
      _ ≤ Real.sqrt (e * (m : ℝ) ^ 2 * (N : ℝ)) *
            (∑ k ∈ range M, ‖Bhat k‖ * Real.sqrt (∑ x ∈ range N, ‖Ahat x k‖ ^ 2)) := hstep_k
      _ ≤ Real.sqrt (e * (m : ℝ) ^ 2 * (N : ℝ)) *
            (Real.sqrt (∑ k ∈ range M, ‖Bhat k‖ ^ 2) *
              Real.sqrt (∑ k ∈ range M, ∑ x ∈ range N, ‖Ahat x k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs_k (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (e * (m : ℝ) ^ 2 * (N : ℝ)) *
            (Real.sqrt ((M : ℝ) * (m : ℝ)) * Real.sqrt ((M : ℝ) * (m : ℝ) * (N : ℝ))) := by
            rw [hB_pars]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA_pars) (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
      _ = (M : ℝ) * (Real.sqrt e * (m : ℝ) ^ 2 * (N : ℝ)) := hprod
  have hT_bound : T ≤ Real.sqrt e * (m : ℝ) ^ 2 * (N : ℝ) :=
    le_of_mul_le_mul_left hMT_bound hMR
  have hfinal_m : (m : ℝ) * (∑ h ∈ range m, |∑ x ∈ range N, f (x + 1) * g (b + x + h + 1)|) ≤
      (m : ℝ) * (Real.sqrt e * (m : ℝ) * (N : ℝ) + (m : ℝ) ^ 2) := by
    calc (m : ℝ) * (∑ h ∈ range m, |∑ x ∈ range N, f (x + 1) * g (b + x + h + 1)|)
        ≤ T + (m : ℝ) ^ 3 := hshift_sum
      _ ≤ Real.sqrt e * (m : ℝ) ^ 2 * (N : ℝ) + (m : ℝ) ^ 3 := add_le_add hT_bound le_rfl
      _ = (m : ℝ) * (Real.sqrt e * (m : ℝ) * (N : ℝ) + (m : ℝ) ^ 2) := by ring
  exact le_of_mul_le_mul_left hfinal_m hmR

end OMA.Proof_ChowlaLiouvilleConjecture_averaged_two_point_R1_H1_R1_H2

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1.H2 :=
  OMA.Proof_ChowlaLiouvilleConjecture_averaged_two_point_R1_H1_R1_H2.main_proof
