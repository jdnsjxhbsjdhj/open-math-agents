import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Twisted Halasz bound from the standard quantitative Halasz theorem.

* H1 is the standard Halasz theorem (Montgomery-Vaughan Theorem 6.2) for 1-bounded
  multiplicative functions, word for word the statement
  Erdos67.erdos_67.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H1,
  which is closed on main (Brun-Titchmarsh + integral Halasz). Port it by id rename.
* H2 is an elementary endpoint lemma: dropping the last index changes a sum of terms
  in [0, 2] by at most 2.

main applies H1 to g(n) = f(n) n^(-it) at x = m and at x = ceil X - 1 with T = log X / 2
and M' = max 0 (M - 2). The twist moves the frequency to t + tau with |t + tau| <= X.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped Classical

noncomputable section

/-- Standard quantitative Halasz theorem (Erdos67 tree statement). -/
def H1 : Prop :=
  ∃ C x₀ : ℝ, 0 < C ∧ ∀ x T M : ℝ, x₀ ≤ x → 1 ≤ T → T ≤ Real.log x → 0 ≤ M →
    ∀ h : ℕ → ℂ, h 1 = 1 →
    (∀ m n : ℕ, Nat.Coprime m n → h (m * n) = h m * h n) →
    (∀ n : ℕ, ‖h n‖ ≤ 1) →
    (∀ τ : ℝ, |τ| ≤ T →
      M ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n‖ ≤ C * x * (Real.exp (-M) * (M + 1) + 1 / T)

/-- Endpoint lemma for prime sums with terms in [0, 2]. -/
def H2 : Prop :=
  ∀ c : ℕ → ℝ, (∀ p : ℕ, 0 ≤ c p) → (∀ p : ℕ, c p ≤ 2) → ∀ K : ℕ,
    ∑ p ∈ (Finset.Icc 1 K).filter Nat.Prime, c p ≤
      (∑ p ∈ (Finset.Icc 1 (K - 1)).filter Nat.Prime, c p) + 2

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C, x₀, hC, hHal⟩ hend
  refine ⟨6 * C * Real.exp 2, by positivity, max (x₀ + 2) (Real.exp 2), ?_⟩
  intro X hX f hf1 hmul hf M hM hd t ht m hm1 hm2
  have hXx : x₀ + 2 ≤ X := (le_max_left _ _).trans hX
  have hXe : Real.exp 2 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 2) hXe
  have hlogX : 2 ≤ Real.log X := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hXe
  have hX3 : 3 ≤ X := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  set c := ⌈X⌉₊ with hc
  have hcX : X ≤ (c : ℝ) := Nat.le_ceil X
  have hcX1 : (c : ℝ) < X + 1 := Nat.ceil_lt_add_one hX0.le
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ c := by linarith
    exact_mod_cast this
  have hcm1 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by rw [Nat.cast_sub hc1]; simp
  have hmX : (m : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by linarith)).mp hm2
  have hmc : (c : ℝ) ≤ m := by exact_mod_cast hm1
  -- the twisted function
  set s : ℂ := -((t : ℂ) * Complex.I) with hs
  set g : ℕ → ℂ := fun n => f n * (n : ℂ) ^ s with hg
  have hnorm_cpow : ∀ n : ℕ, ‖(n : ℂ) ^ s‖ ≤ 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      by_cases hs0 : s = 0
      · rw [hs0, Complex.cpow_zero]; simp
      · rw [Nat.cast_zero, Complex.zero_cpow hs0]; simp
    · rw [Complex.norm_natCast_cpow_of_pos hpos]
      simp [hs]
  have hg1 : g 1 = 1 := by simp [hg, hf1]
  have hgmul : ∀ m n : ℕ, Nat.Coprime m n → g (m * n) = g m * g n := by
    intro a b _
    simp only [hg]
    rw [hmul a b, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hgb : ∀ n : ℕ, ‖g n‖ ≤ 1 := by
    intro n
    simp only [hg]
    rw [norm_mul]
    exact mul_le_one₀ (hf n) (norm_nonneg _) (hnorm_cpow n)
  have htw : ∀ (τ : ℝ) (p : ℕ), 0 < p →
      g p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ)) =
        f p * Complex.exp (-Complex.I * ((t + τ : ℝ) : ℂ) * Real.log (p : ℝ)) := by
    intro τ p hp
    simp only [hg]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), mul_assoc, ← Complex.exp_add,
      ← Complex.natCast_log]
    congr 2
    rw [hs]; push_cast; ring
  -- frequency range
  set T := Real.log X / 2 with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hTX : 1 + T ≤ X := by
    have := Real.log_le_sub_one_of_pos hX0
    rw [hT]; linarith
  -- terms of the distance sums
  set dterm : ℝ → ℕ → ℝ := fun τ p =>
    (1 - (f p * Complex.exp (-Complex.I * ((t + τ : ℝ) : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ)
    with hdterm
  have hdt0 : ∀ τ p, 0 ≤ dterm τ p := by
    intro τ p
    simp only [hdterm]
    apply div_nonneg _ (Nat.cast_nonneg p)
    have h1 : ‖f p * Complex.exp (-Complex.I * ((t + τ : ℝ) : ℂ) * Real.log (p : ℝ))‖ ≤ 1 := by
      rw [norm_mul]
      have : ‖Complex.exp (-Complex.I * ((t + τ : ℝ) : ℂ) * Real.log (p : ℝ))‖ = 1 := by
        rw [show -Complex.I * ((t + τ : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ) =
          ((-((t + τ) * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by
            simp only [Complex.ofReal_neg, Complex.ofReal_mul]; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [this, mul_one]; exact hf p
    have h2 := Complex.re_le_norm (f p * Complex.exp (-Complex.I * ((t + τ : ℝ) : ℂ) * Real.log (p : ℝ)))
    linarith
  have hdt2 : ∀ τ p, dterm τ p ≤ 2 := by
    intro τ p
    simp only [hdterm]
    have h1 : ‖f p * Complex.exp (-Complex.I * ((t + τ : ℝ) : ℂ) * Real.log (p : ℝ))‖ ≤ 1 := by
      rw [norm_mul]
      have : ‖Complex.exp (-Complex.I * ((t + τ : ℝ) : ℂ) * Real.log (p : ℝ))‖ = 1 := by
        rw [show -Complex.I * ((t + τ : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ) =
          ((-((t + τ) * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by
            simp only [Complex.ofReal_neg, Complex.ofReal_mul]; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [this, mul_one]; exact hf p
    have h2 := Complex.abs_re_le_norm (f p * Complex.exp (-Complex.I * ((t + τ : ℝ) : ℂ) * Real.log (p : ℝ)))
    rcases Nat.eq_zero_or_pos p with h0 | hp
    · subst h0; simp
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
      rw [div_le_iff₀ (by linarith)]
      have := (abs_le.mp (h2.trans h1)).1
      nlinarith
  have hgsum : ∀ (K : ℕ) (τ : ℝ), ∑ p ∈ (Finset.Icc 1 K).filter Nat.Prime,
      (1 - (g p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) =
      ∑ p ∈ (Finset.Icc 1 K).filter Nat.Prime, dterm τ p := by
    intro K τ
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.pos
    simp only [hdterm]
    rw [htw τ p hp0]
  have hdX : ∀ τ : ℝ, |τ| ≤ T → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, dterm τ p := by
    intro τ hτ
    have h3 : |t + τ| ≤ X := by
      have := abs_add_le t τ
      linarith
    exact hd (t + τ) h3
  have hmono : ∀ K L : ℕ, K ≤ L → ∀ τ : ℝ,
      ∑ p ∈ (Finset.Icc 1 K).filter Nat.Prime, dterm τ p ≤
        ∑ p ∈ (Finset.Icc 1 L).filter Nat.Prime, dterm τ p := by
    intro K L hKL τ
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hKL)
    · intro p _ _; exact hdt0 τ p
  have hfloor_le : ⌊X⌋₊ ≤ c := Nat.floor_le_ceil X
  have hfloor_c : ⌊X⌋₊ - 1 ≤ c - 1 := by omega
  set M' := max 0 (M - 2) with hM'
  have hM'0 : 0 ≤ M' := le_max_left _ _
  have hM'le : M' ≤ M := max_le (by linarith) (by linarith)
  -- distance hypothesis at x = m
  have hdm : ∀ τ : ℝ, |τ| ≤ T → M' ≤ ∑ p ∈ (Finset.Icc 1 ⌊(m : ℝ)⌋₊).filter Nat.Prime,
      (1 - (g p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) := by
    intro τ hτ
    rw [Nat.floor_natCast, hgsum]
    exact hM'le.trans ((hdX τ hτ).trans (hmono _ _ (hfloor_le.trans hm1) τ))
  -- distance hypothesis at x = c - 1
  have hdc : ∀ τ : ℝ, |τ| ≤ T → M' ≤ ∑ p ∈ (Finset.Icc 1 ⌊((c - 1 : ℕ) : ℝ)⌋₊).filter Nat.Prime,
      (1 - (g p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) := by
    intro τ hτ
    rw [Nat.floor_natCast, hgsum]
    have he := hend (dterm τ) (hdt0 τ) (hdt2 τ) ⌊X⌋₊
    have h4 := hmono _ _ hfloor_c τ
    have h5 := hdX τ hτ
    have h6 : 0 ≤ ∑ p ∈ (Finset.Icc 1 (c - 1)).filter Nat.Prime, dterm τ p :=
      Finset.sum_nonneg fun p _ => hdt0 τ p
    exact max_le h6 (by linarith)
  -- apply Halasz twice
  have hlogm : T ≤ Real.log (m : ℝ) := by
    have : Real.log X ≤ Real.log (m : ℝ) := Real.log_le_log hX0 (hcX.trans hmc)
    rw [hT]; linarith
  have hlogc : T ≤ Real.log ((c - 1 : ℕ) : ℝ) := by
    rw [hcm1]
    have h7 : X / 2 ≤ (c : ℝ) - 1 := by linarith
    have h8 : Real.log (X / 2) ≤ Real.log ((c : ℝ) - 1) := Real.log_le_log (by linarith) h7
    rw [Real.log_div hX0.ne' (by norm_num)] at h8
    have h9 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    rw [hT]; linarith
  have hx0m : x₀ ≤ (m : ℝ) := by linarith
  have hx0c : x₀ ≤ ((c - 1 : ℕ) : ℝ) := by rw [hcm1]; linarith
  have hBm := hHal (m : ℝ) T M' hx0m hT1 hlogm hM'0 g hg1 hgmul hgb hdm
  have hBc := hHal ((c - 1 : ℕ) : ℝ) T M' hx0c hT1 hlogc hM'0 g hg1 hgmul hgb hdc
  rw [Nat.floor_natCast] at hBm hBc
  -- split the sum
  have hsplit : ∑ n ∈ Finset.Icc 1 m, g n =
      (∑ n ∈ Finset.Icc 1 (c - 1), g n) + ∑ n ∈ Finset.Icc c m, g n := by
    rw [← Finset.sum_union]
    · congr 1
      ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
  have hgoal : ∑ n ∈ Finset.Icc c m, f n * (n : ℂ) ^ (-((t : ℂ) * Complex.I)) =
      (∑ n ∈ Finset.Icc 1 m, g n) - ∑ n ∈ Finset.Icc 1 (c - 1), g n := by
    rw [hsplit]; simp only [hg, hs]; ring
  rw [hgoal]
  set B := Real.exp (-M') * (M' + 1) + 1 / T with hB
  have hB0 : 0 ≤ B := by
    have : 0 < T := by linarith
    positivity
  have hnorm : ‖(∑ n ∈ Finset.Icc 1 m, g n) - ∑ n ∈ Finset.Icc 1 (c - 1), g n‖ ≤ 3 * C * X * B := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : C * (m : ℝ) * B ≤ C * (2 * X) * B := by
      have := mul_le_mul_of_nonneg_left hmX hC.le
      exact mul_le_mul_of_nonneg_right this hB0
    have h2 : C * ((c - 1 : ℕ) : ℝ) * B ≤ C * X * B := by
      have h3 : ((c - 1 : ℕ) : ℝ) ≤ X := by rw [hcm1]; linarith
      have := mul_le_mul_of_nonneg_left h3 hC.le
      exact mul_le_mul_of_nonneg_right this hB0
    nlinarith [hBm, hBc, h1, h2]
  -- compare B with the target bound
  set a := Real.exp (-M) * M with ha
  set L := 1 / Real.log X ^ (1 / 50 : ℝ) with hL
  have hshift : Real.exp (-M') * (M' + 1) ≤ Real.exp 2 * (Real.exp (-M) * (M + 1)) := by
    by_cases h : M ≤ 2
    · rw [hM', max_eq_left (by linarith), neg_zero, Real.exp_zero, zero_add, mul_one]
      have h1 : 1 ≤ Real.exp 2 * Real.exp (-M) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      nlinarith
    · push Not at h
      rw [hM', max_eq_right (by linarith)]
      have h1 : Real.exp (-(M - 2)) = Real.exp 2 * Real.exp (-M) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]
      have hpos : 0 ≤ Real.exp 2 * Real.exp (-M) := by positivity
      nlinarith
  have hMM : Real.exp (-M) * (M + 1) ≤ 2 * a := by
    rw [ha]
    have : 0 < Real.exp (-M) := Real.exp_pos _
    nlinarith
  have hTL : 1 / T ≤ 2 * L := by
    rw [hT, hL]
    have hl0 : 0 < Real.log X := by linarith
    have hr1 : Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X :=
      Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    have hr0 : 0 < Real.log X ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hl0 _
    rw [div_div_eq_mul_div, one_mul, div_le_iff₀ hl0]
    rw [show 2 * (1 / Real.log X ^ (1 / 50 : ℝ)) * Real.log X =
      2 * (Real.log X / Real.log X ^ (1 / 50 : ℝ)) by ring]
    have : 1 ≤ Real.log X / Real.log X ^ (1 / 50 : ℝ) := (one_le_div hr0).mpr hr1
    linarith
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have ha0 : 0 ≤ a := by
    have : (0 : ℝ) ≤ M := by linarith
    positivity
  have hL0 : 0 ≤ L := by
    have : 0 ≤ Real.log X ^ (1 / 50 : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  have hBle : B ≤ 2 * Real.exp 2 * (a + L) := by
    rw [hB]
    have h1 : Real.exp 2 * (Real.exp (-M) * (M + 1)) ≤ Real.exp 2 * (2 * a) :=
      mul_le_mul_of_nonneg_left hMM (Real.exp_pos 2).le
    have h2 : 2 * L ≤ 2 * Real.exp 2 * L := by nlinarith
    nlinarith [hshift, hTL]
  calc ‖(∑ n ∈ Finset.Icc 1 m, g n) - ∑ n ∈ Finset.Icc 1 (c - 1), g n‖ ≤ 3 * C * X * B := hnorm
    _ ≤ 3 * C * X * (2 * Real.exp 2 * (a + L)) :=
        mul_le_mul_of_nonneg_left hBle (by positivity)
    _ = 6 * C * Real.exp 2 * X * (a + L) := by ring

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
