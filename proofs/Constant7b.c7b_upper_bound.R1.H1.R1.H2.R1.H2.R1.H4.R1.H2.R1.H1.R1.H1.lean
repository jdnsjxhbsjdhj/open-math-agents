import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1

open Real Complex Finset BigOperators Metric

private def wSeq : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      -3 * (∑ i ∈ (Finset.Ico 1 (m + 2)).attach, wSeq i.1 * wSeq (m + 2 - i.1)) -
        2 * (∑ i ∈ (Finset.Ico 1 (m + 2)).attach,
          ∑ j ∈ (Finset.Ico 1 (m + 2 - i.1)).attach, wSeq i.1 * wSeq j.1 * wSeq (m + 2 - i.1 - j.1))
termination_by m => m
decreasing_by
  all_goals simp_wf
  all_goals
    try (have _h1 := (Finset.mem_Ico.mp i.2).1; have _h2 := (Finset.mem_Ico.mp i.2).2; omega)
  all_goals
    try (have _h1 := (Finset.mem_Ico.mp i.2).1; have _h2 := (Finset.mem_Ico.mp i.2).2;
         have _h3 := (Finset.mem_Ico.mp j.2).1; have _h4 := (Finset.mem_Ico.mp j.2).2; omega)

private lemma wSeq_add_two (m : ℕ) :
    wSeq (m + 2) =
      -3 * (∑ i ∈ Finset.Ico 1 (m + 2), wSeq i * wSeq (m + 2 - i)) -
        2 * (∑ i ∈ Finset.Ico 1 (m + 2),
          ∑ j ∈ Finset.Ico 1 (m + 2 - i), wSeq i * wSeq j * wSeq (m + 2 - i - j)) := by
  rw [wSeq]
  have h1 : (∑ i ∈ (Finset.Ico 1 (m + 2)).attach, wSeq i.1 * wSeq (m + 2 - i.1)) =
      ∑ i ∈ Finset.Ico 1 (m + 2), wSeq i * wSeq (m + 2 - i) :=
    Finset.sum_attach (Finset.Ico 1 (m + 2)) (fun i => wSeq i * wSeq (m + 2 - i))
  have h2 : (∑ i ∈ (Finset.Ico 1 (m + 2)).attach,
        ∑ j ∈ (Finset.Ico 1 (m + 2 - i.1)).attach, wSeq i.1 * wSeq j.1 * wSeq (m + 2 - i.1 - j.1)) =
      ∑ i ∈ Finset.Ico 1 (m + 2),
        ∑ j ∈ Finset.Ico 1 (m + 2 - i), wSeq i * wSeq j * wSeq (m + 2 - i - j) := by
    calc (∑ i ∈ (Finset.Ico 1 (m + 2)).attach,
          ∑ j ∈ (Finset.Ico 1 (m + 2 - i.1)).attach, wSeq i.1 * wSeq j.1 * wSeq (m + 2 - i.1 - j.1))
        = ∑ i ∈ (Finset.Ico 1 (m + 2)).attach,
          ∑ j ∈ Finset.Ico 1 (m + 2 - i.1), wSeq i.1 * wSeq j * wSeq (m + 2 - i.1 - j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_attach (Finset.Ico 1 (m + 2 - i.1))
            (fun j => wSeq i.1 * wSeq j * wSeq (m + 2 - i.1 - j))
      _ = ∑ i ∈ Finset.Ico 1 (m + 2),
          ∑ j ∈ Finset.Ico 1 (m + 2 - i), wSeq i * wSeq j * wSeq (m + 2 - i - j) :=
          Finset.sum_attach (Finset.Ico 1 (m + 2))
            (fun i => ∑ j ∈ Finset.Ico 1 (m + 2 - i), wSeq i * wSeq j * wSeq (m + 2 - i - j))
  rw [h1, h2]

private lemma wSeq_zero : wSeq 0 = 0 := by simp [wSeq]

private lemma wSeq_one : wSeq 1 = 1 := by simp [wSeq]

private lemma wSeq_two : wSeq 2 = -3 := by
  rw [wSeq_add_two 0]
  simp [wSeq_one]

private def bSeq (n : ℕ) : ℤ :=
  -((n + 1 : ℤ) * (wSeq (n + 1) + ∑ i ∈ Finset.Ico 1 (n + 1), wSeq i * wSeq (n + 1 - i)))

private lemma bSeq_zero : bSeq 0 = -1 := by
  simp [bSeq, wSeq_one]

private lemma bSeq_one : bSeq 1 = 4 := by
  simp [bSeq, wSeq_one, wSeq_two]

private noncomputable def vPS : PowerSeries ℚ :=
  PowerSeries.mk (fun m => (wSeq m : ℚ))

private noncomputable def uPS : PowerSeries ℚ :=
  1 + 2 * vPS

private noncomputable def bPS : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (bSeq n : ℚ))

private noncomputable abbrev D : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) :=
  PowerSeries.derivative ℚ

private lemma D_mul (f g : PowerSeries ℚ) : D (f * g) = f * D g + g * D f := by
  simpa [smul_eq_mul] using D.leibniz f g

private lemma D_int (c : ℤ) : D (c : PowerSeries ℚ) = 0 := by
  rw [show (c : PowerSeries ℚ) = PowerSeries.C (c : ℚ) by simp]
  exact PowerSeries.derivative_C

private lemma D_nat (n : ℕ) : D (n : PowerSeries ℚ) = 0 := by
  rw [show (n : PowerSeries ℚ) = PowerSeries.C (n : ℚ) by simp]
  exact PowerSeries.derivative_C

private lemma D_ofNat (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n : PowerSeries ℚ) = 0 := by
  rw [show (OfNat.ofNat n : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat n : ℚ) from
    (map_ofNat (PowerSeries.C (R := ℚ)) n).symm]
  exact PowerSeries.derivative_C

private lemma D_one : D (1 : PowerSeries ℚ) = 0 := PowerSeries.derivative_one

private lemma D_neg_two : D (-2 : PowerSeries ℚ) = 0 := by
  rw [map_neg, D_ofNat 2, neg_zero]

private lemma coeff_qmul (m : ℕ) (c : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.coeff m (PowerSeries.C c * f) = c * PowerSeries.coeff m f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [PowerSeries.coeff_C, hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h

private lemma coeff_nat_mul (m : ℕ) (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff m ((n : PowerSeries ℚ) * f) = (n : ℚ) * PowerSeries.coeff m f := by
  rw [show (n : PowerSeries ℚ) = PowerSeries.C (n : ℚ) by simp, coeff_qmul]

private lemma coeff_int_mul (m : ℕ) (n : ℤ) (f : PowerSeries ℚ) :
    PowerSeries.coeff m ((n : PowerSeries ℚ) * f) = (n : ℚ) * PowerSeries.coeff m f := by
  rw [show (n : PowerSeries ℚ) = PowerSeries.C (n : ℚ) by simp, coeff_qmul]

private lemma ps_four_ne_zero : (4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  simp only [map_ofNat, map_zero] at this
  norm_num at this

private lemma ps_two_ne_zero : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  simp only [map_ofNat, map_zero] at this
  norm_num at this

private lemma coeff_vPS (m : ℕ) : PowerSeries.coeff m vPS = (wSeq m : ℚ) :=
  PowerSeries.coeff_mk m _

private lemma coeff_bPS (n : ℕ) : PowerSeries.coeff n bPS = (bSeq n : ℚ) :=
  PowerSeries.coeff_mk n _

private lemma coeff_vPS_sq (m : ℕ) :
    PowerSeries.coeff m (vPS ^ 2) =
      ∑ i ∈ Finset.Ico 1 m, (wSeq i : ℚ) * (wSeq (m - i) : ℚ) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  simp_rw [coeff_vPS]
  symm
  refine Finset.sum_subset (s₁ := Finset.Ico 1 m) (s₂ := Finset.range (m + 1))
    (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi).2; omega))
    fun i hi hnot => ?_
  have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcase : i = 0 ∨ i = m := by
    by_contra h
    push Not at h
    exact hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rcases hcase with rfl | rfl
  · simp [wSeq_zero]
  · simp [wSeq_zero]

private lemma coeff_vPS_cube (m : ℕ) :
    PowerSeries.coeff m (vPS ^ 3) =
      ∑ i ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Ico 1 (m - i),
        (wSeq i : ℚ) * (wSeq j : ℚ) * (wSeq (m - i - j) : ℚ) := by
  rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i vPS * PowerSeries.coeff (m - i) (vPS ^ 2) =
      ∑ i ∈ Finset.Ico 1 m, PowerSeries.coeff i vPS * PowerSeries.coeff (m - i) (vPS ^ 2) := by
    symm
    refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by
      have := (Finset.mem_Ico.mp hi).2; omega)) fun i hi hnot => ?_
    have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcase : i = 0 ∨ i = m := by
      by_contra h; push Not at h
      exact hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rcases hcase with rfl | rfl
    · simp [coeff_vPS, wSeq_zero]
    · simp [coeff_vPS_sq]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_vPS, coeff_vPS_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma vPS_cubic_eq : vPS + 3 * vPS ^ 2 + 2 * vPS ^ 3 = PowerSeries.X := by
  ext m
  simp only [map_add, PowerSeries.coeff_X]
  have h3 : PowerSeries.coeff m (3 * vPS ^ 2) = 3 * PowerSeries.coeff m (vPS ^ 2) := by
    simpa using coeff_nat_mul m 3 (vPS ^ 2)
  have h2 : PowerSeries.coeff m (2 * vPS ^ 3) = 2 * PowerSeries.coeff m (vPS ^ 3) := by
    simpa using coeff_nat_mul m 2 (vPS ^ 3)
  rw [h3, h2, coeff_vPS, coeff_vPS_sq, coeff_vPS_cube]
  match m with
  | 0 => simp [wSeq_zero]
  | 1 => simp [wSeq_one]
  | m + 2 =>
    have hne : m + 2 ≠ 1 := by omega
    rw [if_neg hne, wSeq_add_two m]
    push_cast
    ring

private lemma uPS_cubic_eq : uPS ^ 3 - uPS = 4 * PowerSeries.X := by
  have h1 : uPS ^ 3 - uPS = 4 * (vPS + 3 * vPS ^ 2 + 2 * vPS ^ 3) := by
    dsimp [uPS]; ring
  rw [h1, vPS_cubic_eq]

private lemma bPS_eq_neg_deriv : bPS = -D (vPS + vPS ^ 2) := by
  ext n
  rw [coeff_bPS, map_neg, PowerSeries.coeff_derivative, map_add, coeff_vPS, coeff_vPS_sq]
  dsimp [bSeq]
  push_cast
  ring

private lemma uPS_deriv_rel : (3 * uPS ^ 2 - 1) * D uPS = 4 := by
  have hd := congrArg D uPS_cubic_eq
  rw [map_sub, PowerSeries.derivative_pow, D_mul, D_ofNat 4, mul_zero, add_zero,
    PowerSeries.derivative_X, mul_one] at hd
  linear_combination hd

private lemma uPS_deriv2_rel :
    (3 * uPS ^ 2 - 1) ^ 3 * D (D uPS) = -96 * uPS := by
  have hd := congrArg D uPS_deriv_rel
  rw [D_mul, map_sub, D_mul, D_ofNat 3, mul_zero, add_zero,
    PowerSeries.derivative_pow, D_one, sub_zero, D_ofNat 4] at hd
  have hmul : (3 * uPS ^ 2 - 1) ^ 2 *
      ((3 * uPS ^ 2 - 1) * D (D uPS) +
        D uPS * (3 * (2 * uPS * D uPS))) = 0 := by
    have h0 := congrArg (fun x => (3 * uPS ^ 2 - 1) ^ 2 * x) hd
    rw [mul_zero] at h0
    change (3 * uPS ^ 2 - 1) ^ 2 *
      ((3 * uPS ^ 2 - 1) * D (D uPS) +
        D uPS * (3 * (2 * uPS ^ 1 * D uPS))) = 0 at h0
    rwa [pow_one] at h0
  have hA : (3 * uPS ^ 2 - 1) ^ 3 * D (D uPS) +
      6 * uPS * ((3 * uPS ^ 2 - 1) * D uPS) ^ 2 = 0 := by
    rw [← hmul]; generalize D (D uPS) = u2; generalize D uPS = u1; generalize uPS = u; ring
  rw [uPS_deriv_rel] at hA
  linear_combination hA

private lemma uPS_three_sq_sub_one_ne_zero : (3 * uPS ^ 2 - 1 : PowerSeries ℚ) ≠ 0 := by
  intro h0
  have hc := congrArg PowerSeries.constantCoeff h0
  have hv0 : PowerSeries.constantCoeff vPS = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_vPS, wSeq_zero]; simp
  simp only [uPS, map_sub, map_mul, map_pow, map_add, map_one, map_ofNat, map_zero, hv0] at hc
  norm_num at hc

private lemma uPS_ode :
    (1 - 108 * PowerSeries.X ^ 2) * D (D uPS) -
      108 * PowerSeries.X * D uPS + 12 * uPS = 0 := by
  have hne : (4 * (3 * uPS ^ 2 - 1) ^ 3 : PowerSeries ℚ) ≠ 0 :=
    mul_ne_zero ps_four_ne_zero (pow_ne_zero 3 uPS_three_sq_sub_one_ne_zero)
  apply mul_left_cancel₀ hne
  rw [mul_zero]
  have hX : 4 * PowerSeries.X = uPS ^ 3 - uPS := uPS_cubic_eq.symm
  have h1 := uPS_deriv_rel
  have h2 := uPS_deriv2_rel
  linear_combination
    (4 - 27 * (4 * PowerSeries.X) ^ 2) * h2 -
    108 * (4 * PowerSeries.X) * (3 * uPS ^ 2 - 1) ^ 2 * h1 +
    (27 * 96 * uPS * (4 * PowerSeries.X + (uPS ^ 3 - uPS)) -
      432 * (3 * uPS ^ 2 - 1) ^ 2) * hX

private lemma wSeq_recurrence (k : ℕ) (hk : 1 ≤ k) :
    ((k + 2 : ℤ) * (k + 1 : ℤ)) * wSeq (k + 2) =
      12 * (3 * (k : ℤ) - 1) * (3 * (k : ℤ) + 1) * wSeq k := by
  have hq : ((k + 2 : ℚ) * (k + 1 : ℚ)) * (wSeq (k + 2) : ℚ) =
      12 * (3 * (k : ℚ) - 1) * (3 * (k : ℚ) + 1) * (wSeq k : ℚ) := by
    have hc := congrArg (PowerSeries.coeff k) uPS_ode
    rw [map_zero, map_add, map_sub, sub_mul, one_mul, map_sub] at hc
    have hcoeff_u : ∀ m, 1 ≤ m → PowerSeries.coeff m uPS = 2 * (wSeq m : ℚ) := by
      intro m hm
      dsimp [uPS]
      rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add]
      have h2 : PowerSeries.coeff m (2 * vPS) = 2 * PowerSeries.coeff m vPS := by
        simpa using coeff_nat_mul m 2 vPS
      rw [h2, coeff_vPS]
    have hcoeff_u' : ∀ m, PowerSeries.coeff m (D uPS) =
        2 * ((m + 1 : ℕ) : ℚ) * (wSeq (m + 1) : ℚ) := by
      intro m
      rw [PowerSeries.coeff_derivative, hcoeff_u (m + 1) (by omega)]
      push_cast; ring
    have hcoeff_u'' : ∀ m, PowerSeries.coeff m (D (D uPS)) =
        2 * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (wSeq (m + 2) : ℚ) := by
      intro m
      rw [PowerSeries.coeff_derivative, hcoeff_u' (m + 1)]
      push_cast; ring
    have h12 : PowerSeries.coeff k (12 * uPS) = 12 * PowerSeries.coeff k uPS := by
      simpa using coeff_nat_mul k 12 uPS
    have h108x : PowerSeries.coeff k (108 * PowerSeries.X * D uPS) =
        108 * PowerSeries.coeff (k - 1) (D uPS) := by
      rw [mul_assoc]
      have hs : PowerSeries.coeff k (108 * (PowerSeries.X * D uPS)) =
          108 * PowerSeries.coeff k (PowerSeries.X * D uPS) := by
        simpa using coeff_nat_mul k 108 _
      rw [hs]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [PowerSeries.coeff_succ_X_mul]
      simp
    have h108x2 : PowerSeries.coeff k (108 * PowerSeries.X ^ 2 * D (D uPS)) =
        if 2 ≤ k then 108 * PowerSeries.coeff (k - 2) (D (D uPS)) else 0 := by
      rw [mul_assoc]
      have hs : PowerSeries.coeff k (108 * (PowerSeries.X ^ 2 * D (D uPS))) =
          108 * PowerSeries.coeff k (PowerSeries.X ^ 2 * D (D uPS)) := by
        simpa using coeff_nat_mul k 108 _
      rw [hs, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> ring
    rw [h12, h108x, h108x2, hcoeff_u k hk, hcoeff_u'' k] at hc
    by_cases hk2 : 2 ≤ k
    · rw [if_pos hk2, hcoeff_u' (k - 1), hcoeff_u'' (k - 2)] at hc
      have hk1 : k - 1 + 1 = k := by omega
      have hk2a : k - 2 + 2 = k := by omega
      have hk2b : k - 2 + 1 = k - 1 := by omega
      rw [hk1, hk2a, hk2b] at hc
      have hcast1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub hk
      rw [hcast1] at hc
      push_cast at hc
      linarith
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [if_neg (by omega), hcoeff_u' 0] at hc
      norm_num at hc ⊢
      linarith
  exact_mod_cast hq

private lemma wSeq_bound : ∀ m : ℕ, 1 ≤ m → |(wSeq m : ℝ)| ≤ (12 : ℝ) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    match m with
    | 0 => omega
    | 1 => rw [wSeq_one]; norm_num
    | 2 => rw [wSeq_two]; norm_num
    | k + 3 =>
      have hk : 1 ≤ k + 1 := by omega
      have hrec := wSeq_recurrence (k + 1) hk
      have hrec_r : (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * (wSeq (k + 3) : ℝ) =
          12 * (3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) + 1) * (wSeq (k + 1) : ℝ) := by
        have h1 : (((k + 1 + 2 : ℤ) * (k + 1 + 1 : ℤ)) * wSeq (k + 1 + 2) : ℝ) =
            (12 * (3 * ((k + 1 : ℕ) : ℤ) - 1) * (3 * ((k + 1 : ℕ) : ℤ) + 1) * wSeq (k + 1) : ℝ) := by
          exact_mod_cast hrec
        push_cast at h1 ⊢
        linarith
      have habs := congrArg abs hrec_r
      have hpos1 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) ≤ 12 * (3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) + 1) := by
        push_cast; nlinarith
      rw [abs_mul, abs_of_pos hpos1, abs_mul, abs_of_nonneg hpos2] at habs
      have hcoef : 12 * (3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) + 1) ≤
          144 * (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
        push_cast; nlinarith
      have hih := ih (k + 1) (by omega) hk
      have h1 : (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * |(wSeq (k + 3) : ℝ)| ≤
          144 * (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 1) := by
        rw [habs]
        exact mul_le_mul hcoef hih (abs_nonneg _) (by positivity)
      have h2 : (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * |(wSeq (k + 3) : ℝ)| ≤
          (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 3) := by
        calc (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * |(wSeq (k + 3) : ℝ)|
            ≤ 144 * (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 1) := h1
          _ = (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * ((12 : ℝ) ^ (k + 1) * 12 * 12) := by ring
          _ = (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 3) := by
              rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
      exact le_of_mul_le_mul_left h2 hpos1

private lemma bPS_alg_rel : (3 * uPS ^ 2 - 1) * bPS = -2 * uPS := by
  have h1 : uPS ^ 2 = 1 + 4 * (vPS + vPS ^ 2) := by dsimp [uPS]; ring
  have hd := congrArg D h1
  rw [PowerSeries.derivative_pow, map_add, D_one, zero_add, D_mul, D_ofNat 4,
    mul_zero, add_zero] at hd
  have h2b : 2 * bPS = -uPS * D uPS := by
    rw [bPS_eq_neg_deriv]
    have hd' : 2 * uPS * D uPS = 4 * D (vPS + vPS ^ 2) := by
      change 2 * uPS ^ 1 * D uPS = 4 * D (vPS + vPS ^ 2) at hd
      rwa [pow_one] at hd
    have h4 : 2 * (2 * -D (vPS + vPS ^ 2)) = 2 * (-uPS * D uPS) := by
      linear_combination hd'
    exact mul_left_cancel₀ ps_two_ne_zero h4
  have h3 : 2 * ((3 * uPS ^ 2 - 1) * bPS) = 2 * (-2 * uPS) := by
    calc 2 * ((3 * uPS ^ 2 - 1) * bPS)
        = (3 * uPS ^ 2 - 1) * (2 * bPS) := by ring
      _ = (3 * uPS ^ 2 - 1) * (-uPS * D uPS) := by rw [h2b]
      _ = -uPS * ((3 * uPS ^ 2 - 1) * D uPS) := by ring
      _ = -uPS * 4 := by rw [uPS_deriv_rel]
      _ = 2 * (-2 * uPS) := by ring
  exact mul_left_cancel₀ ps_two_ne_zero h3

private lemma bPS_deriv1_rel :
    (3 * uPS ^ 2 - 1) ^ 3 * D bPS = 8 * (3 * uPS ^ 2 + 1) := by
  have hd := congrArg D bPS_alg_rel
  rw [D_mul, map_sub, D_mul, D_ofNat 3, mul_zero, add_zero,
    PowerSeries.derivative_pow, D_one, sub_zero, D_mul, D_neg_two, mul_zero, add_zero] at hd
  linear_combination
    (3 * uPS ^ 2 - 1) ^ 2 * hd -
    6 * uPS * (3 * uPS ^ 2 - 1) * D uPS * bPS_alg_rel +
    (12 * uPS ^ 2 - 2 * (3 * uPS ^ 2 - 1)) * uPS_deriv_rel

private lemma bPS_deriv2_rel :
    (3 * uPS ^ 2 - 1) ^ 5 * D (D bPS) =
      -384 * uPS * (3 * uPS ^ 2 + 2) := by
  have hd := congrArg D bPS_deriv1_rel
  rw [D_mul, PowerSeries.derivative_pow, map_sub, D_mul,
    D_ofNat 3, mul_zero, add_zero, PowerSeries.derivative_pow, D_one, sub_zero,
    D_mul, D_ofNat 8, mul_zero, add_zero, map_add, D_mul,
    D_ofNat 3, mul_zero, add_zero, PowerSeries.derivative_pow, D_one, add_zero] at hd
  linear_combination
    (3 * uPS ^ 2 - 1) ^ 2 * hd -
    18 * uPS * (3 * uPS ^ 2 - 1) * D uPS * bPS_deriv1_rel +
    (48 * uPS * (3 * uPS ^ 2 - 1) - 18 * uPS * 8 * (3 * uPS ^ 2 + 1)) * uPS_deriv_rel

private lemma bPS_ode :
    (1 - 108 * PowerSeries.X ^ 2) * D (D bPS) -
      324 * PowerSeries.X * D bPS - 60 * bPS = 0 := by
  have hne : (4 * (3 * uPS ^ 2 - 1) ^ 5 : PowerSeries ℚ) ≠ 0 :=
    mul_ne_zero ps_four_ne_zero (pow_ne_zero 5 uPS_three_sq_sub_one_ne_zero)
  apply mul_left_cancel₀ hne
  rw [mul_zero]
  have hX : 4 * PowerSeries.X = uPS ^ 3 - uPS := uPS_cubic_eq.symm
  have h0 := bPS_alg_rel
  have h1 := bPS_deriv1_rel
  have h2 := bPS_deriv2_rel
  linear_combination
    (4 - 27 * (4 * PowerSeries.X) ^ 2) * h2 -
    324 * (4 * PowerSeries.X) * (3 * uPS ^ 2 - 1) ^ 2 * h1 -
    240 * (3 * uPS ^ 2 - 1) ^ 4 * h0 +
    (27 * 384 * uPS * (3 * uPS ^ 2 + 2) * (4 * PowerSeries.X + (uPS ^ 3 - uPS)) -
      324 * 8 * (3 * uPS ^ 2 + 1) * (3 * uPS ^ 2 - 1) ^ 2) * hX

private lemma bSeq_recurrence (k : ℕ) :
    ((k + 2 : ℤ) * (k + 1 : ℤ)) * bSeq (k + 2) =
      12 * (3 * (k : ℤ) + 1) * (3 * (k : ℤ) + 5) * bSeq k := by
  have hq : ((k + 2 : ℚ) * (k + 1 : ℚ)) * (bSeq (k + 2) : ℚ) =
      12 * (3 * (k : ℚ) + 1) * (3 * (k : ℚ) + 5) * (bSeq k : ℚ) := by
    have hc := congrArg (PowerSeries.coeff k) bPS_ode
    rw [map_zero, map_sub, map_sub, sub_mul, one_mul, map_sub] at hc
    have hcoeff_b' : ∀ m, PowerSeries.coeff m (D bPS) =
        ((m + 1 : ℕ) : ℚ) * (bSeq (m + 1) : ℚ) := by
      intro m
      rw [PowerSeries.coeff_derivative, coeff_bPS]
      push_cast; ring
    have hcoeff_b'' : ∀ m, PowerSeries.coeff m (D (D bPS)) =
        ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (bSeq (m + 2) : ℚ) := by
      intro m
      rw [PowerSeries.coeff_derivative, hcoeff_b' (m + 1)]
      push_cast; ring
    have h60 : PowerSeries.coeff k (60 * bPS) = 60 * PowerSeries.coeff k bPS := by
      simpa using coeff_nat_mul k 60 bPS
    have h324x : PowerSeries.coeff k (324 * PowerSeries.X * D bPS) =
        if 1 ≤ k then 324 * PowerSeries.coeff (k - 1) (D bPS) else 0 := by
      rw [mul_assoc]
      have hs : PowerSeries.coeff k (324 * (PowerSeries.X * D bPS)) =
          324 * PowerSeries.coeff k (PowerSeries.X * D bPS) := by
        simpa using coeff_nat_mul k 324 _
      rw [hs]
      match k with
      | 0 => simp [PowerSeries.coeff_zero_X_mul]
      | j + 1 => simp [PowerSeries.coeff_succ_X_mul]
    have h108x2 : PowerSeries.coeff k (108 * PowerSeries.X ^ 2 * D (D bPS)) =
        if 2 ≤ k then 108 * PowerSeries.coeff (k - 2) (D (D bPS)) else 0 := by
      rw [mul_assoc]
      have hs : PowerSeries.coeff k (108 * (PowerSeries.X ^ 2 * D (D bPS))) =
          108 * PowerSeries.coeff k (PowerSeries.X ^ 2 * D (D bPS)) := by
        simpa using coeff_nat_mul k 108 _
      rw [hs, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> ring
    rw [h60, h324x, h108x2, coeff_bPS, hcoeff_b'' k] at hc
    match k with
    | 0 =>
      rw [if_neg (by omega)] at hc
      norm_num at hc ⊢; linarith
    | 1 =>
      rw [if_neg (by omega), if_pos (by omega), Nat.sub_self, hcoeff_b' 0] at hc
      norm_num at hc ⊢; linarith
    | j + 2 =>
      simp only [show 1 ≤ j + 2 by omega, show 2 ≤ j + 2 by omega, ↓reduceIte,
        Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega,
        hcoeff_b' (j + 1), hcoeff_b'' j] at hc
      push_cast at hc ⊢
      linarith
  exact_mod_cast hq

private lemma bSeq_bound : ∀ n : ℕ, |(bSeq n : ℝ)| ≤ (12 : ℝ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [bSeq_zero]; norm_num
    | 1 => rw [bSeq_one]; norm_num
    | k + 2 =>
      have hrec := bSeq_recurrence k
      have hrec_r : (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (bSeq (k + 2) : ℝ) =
          12 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 5) * (bSeq k : ℝ) := by
        have h1 : (((k + 2 : ℤ) * (k + 1 : ℤ)) * bSeq (k + 2) : ℝ) =
            (12 * (3 * (k : ℤ) + 1) * (3 * (k : ℤ) + 5) * bSeq k : ℝ) := by
          exact_mod_cast hrec
        push_cast at h1 ⊢
        linarith
      have habs := congrArg abs hrec_r
      have hpos1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) ≤ 12 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 5) := by positivity
      rw [abs_mul, abs_of_pos hpos1, abs_mul, abs_of_nonneg hpos2] at habs
      have hcoef : 12 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 5) ≤
          144 * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        push_cast; nlinarith
      have hih := ih k (by omega)
      have h1 : (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * |(bSeq (k + 2) : ℝ)| ≤
          144 * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (12 : ℝ) ^ k := by
        rw [habs]
        exact mul_le_mul hcoef hih (abs_nonneg _) (by positivity)
      have h2 : (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * |(bSeq (k + 2) : ℝ)| ≤
          (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 2) := by
        calc (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * |(bSeq (k + 2) : ℝ)|
            ≤ 144 * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (12 : ℝ) ^ k := h1
          _ = (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((12 : ℝ) ^ k * 12 * 12) := by ring
          _ = (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 2) := by
              rw [pow_succ, pow_succ]
      exact le_of_mul_le_mul_left h2 hpos1

private lemma tsum_even_eq {f : ℕ → ℂ} (hodd : ∀ s : ℕ, s % 2 = 1 → f s = 0)
    (hs : Summable f) :
    (∑' s : ℕ, f s) = ∑' m : ℕ, f (2 * m) := by
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp at h; omega
  have hzero : ∀ s ∉ Set.range (fun m : ℕ => 2 * m), f s = 0 := by
    intro s hs_not
    by_cases he : s % 2 = 0
    · exfalso; exact hs_not ⟨s / 2, by dsimp; omega⟩
    · exact hodd s (by omega)
  exact ((hinj.hasSum_iff hzero).mpr hs.hasSum).tsum_eq.symm

private lemma tsum_odd_eq {f : ℕ → ℂ} (heven : ∀ s : ℕ, s % 2 = 0 → f s = 0)
    (hs : Summable f) :
    (∑' s : ℕ, f s) = ∑' n : ℕ, f (2 * n + 1) := by
  have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp at h; omega
  have hzero : ∀ s ∉ Set.range (fun n : ℕ => 2 * n + 1), f s = 0 := by
    intro s hs_not
    by_cases ho : s % 2 = 1
    · exfalso; exact hs_not ⟨s / 2, by dsimp; omega⟩
    · exact heven s (by omega)
  exact ((hinj.hasSum_iff hzero).mpr hs.hasSum).tsum_eq.symm

private lemma h1_summable (τ : ℂ) (hτ : ‖τ‖ < 1 / 7) :
    Summable (fun s : ℕ => ‖(((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s‖) ∧
    Summable (fun s : ℕ => ‖(((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * τ ^ s‖) := by
    have hq_lt : 12 * ‖τ‖ ^ 2 < 1 := by
      have hsq : ‖τ‖ ^ 2 < (1 / 7 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hτ (norm_nonneg τ) (by norm_num)
      linarith
    have hgeom : Summable (fun m : ℕ => (12 * ‖τ‖ ^ 2) ^ m) :=
      summable_geometric_of_lt_one (by positivity) hq_lt
    have hu_even_sum : Summable (fun m : ℕ => ‖(((if 2 * m = 0 then (1 : ℚ) else
        if (2 * m) % 2 = 0 then 2 * (wSeq (2 * m / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ (2 * m)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hgeom.mul_left 2)
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have hm1 : 1 ≤ m := by omega
        have h2m : 2 * m ≠ 0 := by omega
        simp only [h2m, ↓reduceIte, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
        push_cast
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_intCast, norm_pow, pow_mul]
        have hw := wSeq_bound m hm1
        calc 2 * |(wSeq m : ℝ)| * (‖τ‖ ^ 2) ^ m
            ≤ 2 * (12 : ℝ) ^ m * (‖τ‖ ^ 2) ^ m := by
              gcongr
          _ = 2 * ((12 : ℝ) ^ m * (‖τ‖ ^ 2) ^ m) := by ring
          _ = 2 * (12 * ‖τ‖ ^ 2) ^ m := by rw [mul_pow]
    have hg_odd_sum : Summable (fun n : ℕ => ‖(((if (2 * n + 1) % 2 = 1 then
        (bSeq ((2 * n + 1) / 2) : ℚ) / ((2 * n + 1 : ℕ) : ℚ) else 0) : ℚ) : ℂ) * τ ^ (2 * n + 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hgeom.mul_left ‖τ‖)
      have hmod : (2 * n + 1) % 2 = 1 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, norm_mul, norm_div, Complex.norm_intCast,
        Complex.norm_natCast, norm_pow, pow_succ, pow_mul]
      have hden : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
      have hdiv_le : |(bSeq n : ℝ)| / ((2 * n + 1 : ℕ) : ℝ) ≤ |(bSeq n : ℝ)| :=
        div_le_self (abs_nonneg _) hden
      calc |(bSeq n : ℝ)| / ((2 * n + 1 : ℕ) : ℝ) * ((‖τ‖ ^ 2) ^ n * ‖τ‖)
          ≤ (12 : ℝ) ^ n * ((‖τ‖ ^ 2) ^ n * ‖τ‖) := by
            exact mul_le_mul_of_nonneg_right (le_trans hdiv_le (bSeq_bound n)) (by positivity)
        _ = ‖τ‖ * ((12 : ℝ) ^ n * (‖τ‖ ^ 2) ^ n) := by ring
        _ = ‖τ‖ * (12 * ‖τ‖ ^ 2) ^ n := by rw [mul_pow]
    constructor
    · have hsub : ∀ s : ℕ, s % 2 = 1 →
          ‖(((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s‖ = 0 := by
        intro s hs
        have hs0 : s ≠ 0 := by omega
        have hne : s % 2 ≠ 0 := by omega
        simp [hs0, hne]
      have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp at h; omega
      exact (hinj.summable_iff (fun s hs => by
          by_cases he : s % 2 = 0
          · exfalso; exact hs ⟨s / 2, by dsimp; omega⟩
          · exact hsub s (by omega))).mp hu_even_sum
    · have hsub : ∀ s : ℕ, s % 2 = 0 →
          ‖(((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * τ ^ s‖ = 0 := by
        intro s hs
        have hne : s % 2 ≠ 1 := by omega
        simp [hne]
      have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp at h; omega
      exact (hinj.summable_iff (fun s hs => by
          by_cases ho : s % 2 = 1
          · exfalso; exact hs ⟨s / 2, by dsimp; omega⟩
          · exact hsub s (by omega))).mp hg_odd_sum

private lemma h1_ode_deriv (τ : ℂ) (hτ : ‖τ‖ < 1 / 7) :
    let uFn : ℂ → ℂ := fun z =>
      ∑' s : ℕ, (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * z ^ s
    let gFn : ℂ → ℂ := fun z =>
      ∑' s : ℕ, (((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * z ^ s
    uFn τ ^ 3 - uFn τ = 4 * τ ^ 2 ∧
    3 * uFn τ ^ 2 - 1 ≠ 0 ∧
    HasDerivAt gFn (-(2 * uFn τ) / (3 * uFn τ ^ 2 - 1)) τ := by
    dsimp only
    have hq_lt : 12 * ‖τ‖ ^ 2 < 1 := by
      have hsq : ‖τ‖ ^ 2 < (1 / 7 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hτ (norm_nonneg τ) (by norm_num)
      linarith
    have hgeom : Summable (fun m : ℕ => (12 * ‖τ‖ ^ 2) ^ m) :=
      summable_geometric_of_lt_one (by positivity) hq_lt
    -- Evaluate v(τ^2) = ∑' m, wSeq m * (τ^2)^m
    have hv_norm : Summable (fun m : ℕ => ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
      by_cases hm0 : m = 0
      · subst hm0; simp [wSeq_zero]
      · rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (wSeq_bound m (by omega)) (by positivity)
    set vVal : ℂ := ∑' m : ℕ, (wSeq m : ℂ) * (τ ^ 2) ^ m
    have hu_eq_1add2v :
        (∑' s : ℕ, (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s) =
          1 + 2 * vVal := by
      have hu_sum : Summable (fun s : ℕ =>
          (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s) :=
        (h1_summable τ hτ).1.of_norm
      rw [tsum_even_eq (fun s hs => by simp [show s ≠ 0 by omega, show s % 2 ≠ 0 by omega]) hu_sum]
      have hsplit : (fun m : ℕ =>
          (((if 2 * m = 0 then (1 : ℚ) else if (2 * m) % 2 = 0 then 2 * (wSeq (2 * m / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ (2 * m)) =
          (fun m : ℕ => (if m = 0 then (1 : ℂ) else 0) + 2 * ((wSeq m : ℂ) * (τ ^ 2) ^ m)) := by
        ext m
        by_cases hm0 : m = 0
        · subst hm0; simp [wSeq_zero]
        · have h2m : 2 * m ≠ 0 := by omega
          simp only [h2m, ↓reduceIte, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by norm_num : 0 < 2),
            hm0, zero_add]
          push_cast; rw [pow_mul]; ring
      rw [hsplit, Summable.tsum_add
        (summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm])
        (hv_norm.of_norm.mul_left 2), tsum_ite_eq, tsum_mul_left]
    -- Cauchy products for vVal^2 and vVal^3
    have hv2_term : ∀ m : ℕ,
        (∑ i ∈ Finset.range (m + 1),
          ((wSeq i : ℂ) * (τ ^ 2) ^ i) * ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i))) =
        ((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
      intro m
      rw [coeff_vPS_sq]
      have hsub : ∑ i ∈ Finset.range (m + 1),
          ((wSeq i : ℂ) * (τ ^ 2) ^ i) * ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i)) =
          ∑ i ∈ Finset.Ico 1 m,
          ((wSeq i : ℂ) * (τ ^ 2) ^ i) * ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i)) := by
        symm
        refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by
          have := (Finset.mem_Ico.mp hi).2; omega)) fun i hi hnot => ?_
        have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hcase : i = 0 ∨ i = m := by
          by_contra h; push Not at h
          exact hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        rcases hcase with rfl | rfl <;> simp [wSeq_zero]
      rw [hsub, Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hile : i ≤ m := (Finset.mem_Ico.mp hi).2.le
      have hpow : (τ ^ 2) ^ i * (τ ^ 2) ^ (m - i) = (τ ^ 2) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hile]
      push_cast
      calc (wSeq i : ℂ) * (τ ^ 2) ^ i * ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i))
          = (wSeq i : ℂ) * (wSeq (m - i) : ℂ) * ((τ ^ 2) ^ i * (τ ^ 2) ^ (m - i)) := by ring
        _ = (wSeq i : ℂ) * (wSeq (m - i) : ℂ) * (τ ^ 2) ^ m := by rw [hpow]
    have hv2_norm := summable_norm_sum_mul_range_of_summable_norm hv_norm hv_norm
    have hv2_sum := hasSum_sum_range_mul_of_summable_norm' hv_norm hv_norm.of_norm hv_norm hv_norm.of_norm
    have hv2_eq : vVal ^ 2 = ∑' m : ℕ, ((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
      rw [sq]
      exact (hv2_sum.congr_fun fun m => (hv2_term m).symm).tsum_eq.symm
    have hv2_coeff_norm : Summable (fun m : ℕ => ‖((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m‖) :=
      hv2_norm.congr fun m => congrArg norm (hv2_term m)
    have hv3_term : ∀ m : ℕ,
        (∑ i ∈ Finset.range (m + 1),
          (((PowerSeries.coeff i (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ i) *
            ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i))) =
        ((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
      intro m
      rw [show vPS ^ 3 = vPS ^ 2 * vPS by ring, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hile : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : (τ ^ 2) ^ i * (τ ^ 2) ^ (m - i) = (τ ^ 2) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hile]
      rw [coeff_vPS]
      push_cast
      calc ((PowerSeries.coeff i (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ i * ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i))
          = ((PowerSeries.coeff i (vPS ^ 2) : ℚ) : ℂ) * (wSeq (m - i) : ℂ) * ((τ ^ 2) ^ i * (τ ^ 2) ^ (m - i)) := by ring
        _ = ((PowerSeries.coeff i (vPS ^ 2) : ℚ) : ℂ) * (wSeq (m - i) : ℂ) * (τ ^ 2) ^ m := by rw [hpow]
    have hv3_norm := summable_norm_sum_mul_range_of_summable_norm hv2_coeff_norm hv_norm
    have hv3_sum := hasSum_sum_range_mul_of_summable_norm'
      hv2_coeff_norm hv2_coeff_norm.of_norm hv_norm hv_norm.of_norm
    have hv3_eq : vVal ^ 3 = ∑' m : ℕ, ((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
      rw [pow_succ, hv2_eq]
      exact (hv3_sum.congr_fun fun m => (hv3_term m).symm).tsum_eq.symm
    have hv3_coeff_norm : Summable (fun m : ℕ => ‖((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ) * (τ ^ 2) ^ m‖) :=
      hv3_norm.congr fun m => congrArg norm (hv3_term m)
    have hv_cub : vVal + 3 * vVal ^ 2 + 2 * vVal ^ 3 = τ ^ 2 := by
      rw [hv2_eq, hv3_eq, ← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_add hv_norm.of_norm (hv2_coeff_norm.of_norm.mul_left 3),
        ← Summable.tsum_add (hv_norm.of_norm.add (hv2_coeff_norm.of_norm.mul_left 3))
          (hv3_coeff_norm.of_norm.mul_left 2)]
      have hterm_eq : (fun m : ℕ =>
          (wSeq m : ℂ) * (τ ^ 2) ^ m + 3 * (((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m) +
            2 * (((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ) * (τ ^ 2) ^ m)) =
          (fun m : ℕ => if m = 1 then τ ^ 2 else 0) := by
        ext m
        have hcm := congrArg (PowerSeries.coeff m) vPS_cubic_eq
        simp only [map_add, PowerSeries.coeff_X] at hcm
        have h3 : PowerSeries.coeff m (3 * vPS ^ 2) = 3 * PowerSeries.coeff m (vPS ^ 2) := by
          simpa using coeff_nat_mul m 3 (vPS ^ 2)
        have h2 : PowerSeries.coeff m (2 * vPS ^ 3) = 2 * PowerSeries.coeff m (vPS ^ 3) := by
          simpa using coeff_nat_mul m 2 (vPS ^ 3)
        rw [h3, h2, coeff_vPS] at hcm
        have hcm_c : ((wSeq m : ℂ) + 3 * ((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) +
            2 * ((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ)) = if m = 1 then (1 : ℂ) else 0 := by
          have := congrArg (fun q : ℚ => (q : ℂ)) hcm
          split_ifs at this ⊢ <;> simpa using this
        calc (wSeq m : ℂ) * (τ ^ 2) ^ m + 3 * (((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m) +
              2 * (((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ) * (τ ^ 2) ^ m)
            = ((wSeq m : ℂ) + 3 * ((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) +
                2 * ((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ)) * (τ ^ 2) ^ m := by ring
          _ = (if m = 1 then (1 : ℂ) else 0) * (τ ^ 2) ^ m := by rw [hcm_c]
          _ = if m = 1 then τ ^ 2 else 0 := by split_ifs with hm <;> simp [hm]
      rw [hterm_eq, tsum_ite_eq]
    have hu_cub : (1 + 2 * vVal) ^ 3 - (1 + 2 * vVal) = 4 * τ ^ 2 := by
      linear_combination 4 * hv_cub
    -- Bound ‖vVal‖ < 1/10 on ‖τ‖ < 1/7
    have hv_small : ‖vVal‖ < 1 / 10 := by
      have hle : ‖vVal‖ ≤ ∑' m : ℕ, ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖ := norm_tsum_le_tsum_norm hv_norm
      have hsplit : ∑' m : ℕ, ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖ =
          ‖τ‖ ^ 2 + ∑' k : ℕ, ‖(wSeq (k + 2) : ℂ) * (τ ^ 2) ^ (k + 2)‖ := by
        have hv_norm1 : Summable (fun k : ℕ => ‖(wSeq (k + 1) : ℂ) * (τ ^ 2) ^ (k + 1)‖) :=
          hv_norm.comp_injective (fun a b h => by omega)
        rw [Summable.tsum_eq_zero_add hv_norm, wSeq_zero, Int.cast_zero, zero_mul, norm_zero, zero_add,
          Summable.tsum_eq_zero_add hv_norm1]
        simp only [zero_add, wSeq_one, Int.cast_one, one_mul, pow_one, norm_pow]
      have htail_le : ∑' k : ℕ, ‖(wSeq (k + 2) : ℂ) * (τ ^ 2) ^ (k + 2)‖ ≤
          (12 * ‖τ‖ ^ 2) ^ 2 * (1 - 12 * ‖τ‖ ^ 2)⁻¹ := by
        rw [← tsum_geometric_of_lt_one (by positivity) hq_lt, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k => ?_)
          (hv_norm.comp_injective (add_left_injective 2))
          (hgeom.mul_left _)
        rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow]
        calc |(wSeq (k + 2) : ℝ)| * (‖τ‖ ^ 2) ^ (k + 2)
            ≤ (12 : ℝ) ^ (k + 2) * (‖τ‖ ^ 2) ^ (k + 2) :=
              mul_le_mul_of_nonneg_right (wSeq_bound (k + 2) (by omega)) (by positivity)
          _ = (12 * ‖τ‖ ^ 2) ^ (k + 2) := by rw [mul_pow]
          _ = (12 * ‖τ‖ ^ 2) ^ 2 * (12 * ‖τ‖ ^ 2) ^ k := by rw [pow_add]; ring
      have hτ2 : ‖τ‖ ^ 2 < 1 / 49 := by
        have := pow_lt_pow_left₀ hτ (norm_nonneg τ) (by norm_num : 2 ≠ 0)
        linarith
      have h12τ2 : 12 * ‖τ‖ ^ 2 < 12 / 49 := by linarith
      have hinv : (1 - 12 * ‖τ‖ ^ 2)⁻¹ ≤ (1 - 12 / 49 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      have hsq12 : (12 * ‖τ‖ ^ 2) ^ 2 ≤ (12 / 49 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h12τ2.le 2
      have hprod : (12 * ‖τ‖ ^ 2) ^ 2 * (1 - 12 * ‖τ‖ ^ 2)⁻¹ ≤
          (12 / 49 : ℝ) ^ 2 * (1 - 12 / 49 : ℝ)⁻¹ :=
        mul_le_mul hsq12 hinv (by positivity) (by positivity)
      linarith
    have h3u_ne : 3 * (1 + 2 * vVal) ^ 2 - 1 ≠ 0 := by
      have hfact : 3 * (1 + 2 * vVal) ^ 2 - 1 = 2 * (1 + 6 * vVal + 6 * vVal ^ 2) := by ring
      rw [hfact]
      refine mul_ne_zero (by norm_num) ?_
      intro h0
      have h1 : ‖6 * vVal + 6 * vVal ^ 2‖ < 1 := by
        calc ‖6 * vVal + 6 * vVal ^ 2‖
            ≤ ‖6 * vVal‖ + ‖6 * vVal ^ 2‖ := norm_add_le _ _
          _ = 6 * ‖vVal‖ + 6 * ‖vVal‖ ^ 2 := by simp [norm_pow]
          _ < 6 * (1 / 10) + 6 * (1 / 10) ^ 2 := by nlinarith [norm_nonneg vVal]
          _ < 1 := by norm_num
      have h2 : (1 : ℂ) = -(6 * vVal + 6 * vVal ^ 2) := by linear_combination h0
      have h3 := congrArg norm h2
      rw [norm_one, norm_neg] at h3
      linarith
    -- Derivative of gFn equals B(τ^2) = -(2*u)/(3*u^2 - 1)
    have hb_norm : Summable (fun n : ℕ => ‖(bSeq n : ℂ) * (τ ^ 2) ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
      rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (bSeq_bound n) (by positivity)
    set bVal : ℂ := ∑' n : ℕ, (bSeq n : ℂ) * (τ ^ 2) ^ n
    have hg_deriv_bVal :
        HasDerivAt (fun z : ℂ => ∑' s : ℕ, (((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * z ^ s)
          bVal τ := by
      obtain ⟨r, hτr, hr7⟩ := exists_between hτ
      have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg τ) hτr
      have hq_r : 12 * r ^ 2 < 1 := by
        have := pow_lt_pow_left₀ hr7 hr_pos.le (by norm_num : 2 ≠ 0)
        linarith
      let f : ℕ → ℂ → ℂ := fun n z => ((bSeq n : ℂ) / ((2 * n + 1 : ℕ) : ℂ)) * z ^ (2 * n + 1)
      let f' : ℕ → ℂ → ℂ := fun n z => (bSeq n : ℂ) * (z ^ 2) ^ n
      have hfd : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (f n) (f' n z) z := by
        intro n z _
        have hne : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd := (hasDerivAt_pow (2 * n + 1) z).const_mul ((bSeq n : ℂ) / ((2 * n + 1 : ℕ) : ℂ))
        have heq : ((bSeq n : ℂ) / ((2 * n + 1 : ℕ) : ℂ)) * (((2 * n + 1 : ℕ) : ℂ) * z ^ (2 * n + 1 - 1)) = f' n z := by
          dsimp [f']; rw [pow_mul]; field_simp [hne]
        rwa [heq] at hd
      let u : ℕ → ℝ := fun n => (12 * r ^ 2) ^ n
      have hu_sum : Summable u := summable_geometric_of_lt_one (by positivity) hq_r
      have hu_bd : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r, ‖f' n z‖ ≤ u n := by
        intro n z hz
        have hzr : ‖z‖ ≤ r := (by simpa [Metric.mem_ball] using hz : ‖z‖ < r).le
        dsimp [f', u]
        rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow, mul_pow]
        exact mul_le_mul (bSeq_bound n)
          (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg z) hzr 2) n)
          (by positivity) (by positivity)
      have hf_sum0 : Summable (fun n => f n 0) := by
        have h0 : (fun n : ℕ => f n 0) = 0 := by
          ext n; dsimp [f]; rw [zero_pow (by omega), mul_zero]
        rw [h0]; exact summable_zero
      have hτ_mem : τ ∈ ball (0 : ℂ) r := Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hτr)
      have hres := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball
        (convex_ball (0 : ℂ) r).isPreconnected hfd hu_bd (Metric.mem_ball_self hr_pos)
        hf_sum0 hτ_mem
      have hev : (fun z : ℂ => ∑' n : ℕ, f n z) =ᶠ[nhds τ]
          (fun z : ℂ => ∑' s : ℕ, (((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * z ^ s) := by
        filter_upwards [isOpen_ball.mem_nhds hτ_mem] with z hz
        have hzr : ‖z‖ < r := by simpa [Metric.mem_ball] using hz
        have hgz_sum : Summable (fun s : ℕ =>
            (((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * z ^ s) :=
          (h1_summable z (lt_trans hzr hr7)).2.of_norm
        rw [tsum_odd_eq (fun s hs => by simp [show s % 2 ≠ 1 by omega]) hgz_sum]
        congr 1; ext n
        have hmod : (2 * n + 1) % 2 = 1 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simp only [f, hmod, ↓reduceIte, hdiv]
        push_cast; rfl
      exact hres.congr_of_eventuallyEq hev.symm
    -- Show (3 * (1 + 2 * vVal)^2 - 1) * bVal = -2 * (1 + 2 * vVal) via Cauchy product
    have hb_alg : (3 * (1 + 2 * vVal) ^ 2 - 1) * bVal = -(2 * (1 + 2 * vVal)) := by
      have h3u_eq : 3 * (1 + 2 * vVal) ^ 2 - 1 =
          ∑' m : ℕ, ((PowerSeries.coeff m (3 * uPS ^ 2 - 1) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
        have h3u_ps : 3 * uPS ^ 2 - 1 = 2 + 12 * vPS + 12 * vPS ^ 2 := by dsimp [uPS]; ring
        rw [h3u_ps]
        have hconst : (2 : ℂ) = ∑' m : ℕ, (if m = 0 then (2 : ℂ) else 0) := (tsum_ite_eq 0 2).symm
        have h1 : 3 * (1 + 2 * vVal) ^ 2 - 1 = 2 + 12 * vVal + 12 * vVal ^ 2 := by ring
        rw [h1, hv2_eq, hconst, ← tsum_mul_left, ← tsum_mul_left,
          ← Summable.tsum_add
            (summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm])
            (hv_norm.of_norm.mul_left 12),
          ← Summable.tsum_add
            ((summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm]).add
              (hv_norm.of_norm.mul_left 12))
            (hv2_coeff_norm.of_norm.mul_left 12)]
        congr 1; ext m
        simp only [map_add]
        have h12v : PowerSeries.coeff m (12 * vPS) = 12 * PowerSeries.coeff m vPS := by
          simpa using coeff_nat_mul m 12 vPS
        have h12v2 : PowerSeries.coeff m (12 * vPS ^ 2) = 12 * PowerSeries.coeff m (vPS ^ 2) := by
          simpa using coeff_nat_mul m 12 (vPS ^ 2)
        have h2c : PowerSeries.coeff m (2 : PowerSeries ℚ) = if m = 0 then 2 else 0 := by
          rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat (PowerSeries.C (R := ℚ)) 2).symm,
            PowerSeries.coeff_C]
        rw [h12v, h12v2, h2c, coeff_vPS]
        by_cases hm0 : m = 0
        · subst hm0; simp [wSeq_zero]
        · simp only [hm0, ↓reduceIte, zero_add]; push_cast; ring
      have h3u_norm : Summable (fun m : ℕ => ‖((PowerSeries.coeff m (3 * uPS ^ 2 - 1) : ℚ) : ℂ) * (τ ^ 2) ^ m‖) := by
        have h3u_ps : 3 * uPS ^ 2 - 1 = 2 + 12 * vPS + 12 * vPS ^ 2 := by dsimp [uPS]; ring
        have hdom : Summable (fun m : ℕ => (if m = 0 then (2 : ℝ) else 0) +
            12 * ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖ +
            12 * ‖((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m‖) :=
          ((summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm]).add
            (hv_norm.mul_left 12)).add (hv2_coeff_norm.mul_left 12)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hdom
        rw [h3u_ps]
        simp only [map_add]
        have h12v : PowerSeries.coeff m (12 * vPS) = 12 * PowerSeries.coeff m vPS := by
          simpa using coeff_nat_mul m 12 vPS
        have h12v2 : PowerSeries.coeff m (12 * vPS ^ 2) = 12 * PowerSeries.coeff m (vPS ^ 2) := by
          simpa using coeff_nat_mul m 12 (vPS ^ 2)
        have h2c : PowerSeries.coeff m (2 : PowerSeries ℚ) = if m = 0 then 2 else 0 := by
          rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat (PowerSeries.C (R := ℚ)) 2).symm,
            PowerSeries.coeff_C]
        rw [h12v, h12v2, h2c, coeff_vPS]
        by_cases hm0 : m = 0
        · subst hm0; simp [wSeq_zero, coeff_vPS_sq]
        · simp only [hm0, ↓reduceIte, zero_add]
          push_cast
          have heq : (12 * (wSeq m : ℂ) + 12 * ((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ)) * (τ ^ 2) ^ m =
              12 * ((wSeq m : ℂ) * (τ ^ 2) ^ m) +
                12 * (((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m) := by ring
          rw [heq]
          refine le_trans (norm_add_le _ _) ?_
          simp [norm_mul]
      have hprod := hasSum_sum_range_mul_of_summable_norm'
        h3u_norm h3u_norm.of_norm hb_norm hb_norm.of_norm
      rw [← h3u_eq] at hprod
      have hprod_eq : (3 * (1 + 2 * vVal) ^ 2 - 1) * bVal =
          ∑' m : ℕ, ((PowerSeries.coeff m (-2 * uPS) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
        refine (hprod.congr_fun fun m => ?_).tsum_eq.symm
        symm
        rw [← bPS_alg_rel, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Rat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hile : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : (τ ^ 2) ^ i * (τ ^ 2) ^ (m - i) = (τ ^ 2) ^ m := by
          rw [← pow_add, Nat.add_sub_cancel' hile]
        rw [coeff_bPS]
        push_cast
        calc ((PowerSeries.coeff i (3 * uPS ^ 2 - 1) : ℚ) : ℂ) * (τ ^ 2) ^ i * ((bSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i))
            = ((PowerSeries.coeff i (3 * uPS ^ 2 - 1) : ℚ) : ℂ) * (bSeq (m - i) : ℂ) *
                ((τ ^ 2) ^ i * (τ ^ 2) ^ (m - i)) := by ring
          _ = ((PowerSeries.coeff i (3 * uPS ^ 2 - 1) : ℚ) : ℂ) * (bSeq (m - i) : ℂ) * (τ ^ 2) ^ m := by rw [hpow]
      rw [hprod_eq]
      have hconst : (-2 : ℂ) = ∑' m : ℕ, (if m = 0 then (-2 : ℂ) else 0) := (tsum_ite_eq 0 (-2)).symm
      have hrhs : -(2 * (1 + 2 * vVal)) = (-2 : ℂ) + (-4 : ℂ) * vVal := by ring
      rw [hrhs, hconst, ← tsum_mul_left,
        ← Summable.tsum_add
          (summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm])
          (hv_norm.of_norm.mul_left (-4))]
      congr 1; ext m
      have hps : (-2 * uPS : PowerSeries ℚ) = -2 + (-4) * vPS := by dsimp [uPS]; ring
      rw [hps, map_add]
      have h2c : PowerSeries.coeff m (-2 : PowerSeries ℚ) = if m = 0 then -2 else 0 := by
        rw [show (-2 : PowerSeries ℚ) = PowerSeries.C (-2 : ℚ) by
          rw [map_neg, map_ofNat], PowerSeries.coeff_C]
      have h4v : PowerSeries.coeff m ((-4) * vPS) = (-4) * PowerSeries.coeff m vPS := by
        simpa using coeff_int_mul m (-4) vPS
      rw [h2c, h4v, coeff_vPS]
      by_cases hm0 : m = 0
      · subst hm0; simp [wSeq_zero]
      · simp only [hm0, ↓reduceIte, zero_add]; push_cast; ring
    have hbVal_eq : bVal = -(2 * (1 + 2 * vVal)) / (3 * (1 + 2 * vVal) ^ 2 - 1) := by
      rw [eq_div_iff h3u_ne, mul_comm]
      exact hb_alg
    rw [hu_eq_1add2v]
    refine ⟨hu_cub, h3u_ne, ?_⟩
    rw [← hbVal_eq]
    exact hg_deriv_bVal

private lemma h1_lower_bound (τ : ℂ) (hτ : ‖τ‖ ≤ 1 / 8) :
    (1 : ℝ) ≤ ‖3 * (∑' s : ℕ, (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s) ^ 2 - 1‖ := by
    have hτ7 : ‖τ‖ < 1 / 7 := by linarith
    have hq_lt : 12 * ‖τ‖ ^ 2 < 1 := by
      have hsq : ‖τ‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg τ) hτ 2
      linarith
    have hgeom : Summable (fun m : ℕ => (12 * ‖τ‖ ^ 2) ^ m) :=
      summable_geometric_of_lt_one (by positivity) hq_lt
    have hv_norm : Summable (fun m : ℕ => ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
      by_cases hm0 : m = 0
      · subst hm0; simp [wSeq_zero]
      · rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (wSeq_bound m (by omega)) (by positivity)
    set vVal : ℂ := ∑' m : ℕ, (wSeq m : ℂ) * (τ ^ 2) ^ m
    have hu_eq : (∑' s : ℕ, (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s) =
        1 + 2 * vVal := by
      have hu_sum : Summable (fun s : ℕ =>
          (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s) :=
        (h1_summable τ hτ7).1.of_norm
      rw [tsum_even_eq (fun s hs => by simp [show s ≠ 0 by omega, show s % 2 ≠ 0 by omega]) hu_sum]
      have hsplit : (fun m : ℕ =>
          (((if 2 * m = 0 then (1 : ℚ) else if (2 * m) % 2 = 0 then 2 * (wSeq (2 * m / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ (2 * m)) =
          (fun m : ℕ => (if m = 0 then (1 : ℂ) else 0) + 2 * ((wSeq m : ℂ) * (τ ^ 2) ^ m)) := by
        ext m
        by_cases hm0 : m = 0
        · subst hm0; simp [wSeq_zero]
        · have h2m : 2 * m ≠ 0 := by omega
          simp only [h2m, ↓reduceIte, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by norm_num : 0 < 2),
            hm0, zero_add]
          push_cast; rw [pow_mul]; ring
      rw [hsplit, Summable.tsum_add
        (summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm])
        (hv_norm.of_norm.mul_left 2), tsum_ite_eq, tsum_mul_left]
    have hv_le : ‖vVal‖ ≤ 7 / 100 := by
      have hle : ‖vVal‖ ≤ ∑' m : ℕ, ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖ := norm_tsum_le_tsum_norm hv_norm
      have hsplit : ∑' m : ℕ, ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖ =
          ‖τ‖ ^ 2 + ∑' k : ℕ, ‖(wSeq (k + 2) : ℂ) * (τ ^ 2) ^ (k + 2)‖ := by
        have hv_norm1 : Summable (fun k : ℕ => ‖(wSeq (k + 1) : ℂ) * (τ ^ 2) ^ (k + 1)‖) :=
          hv_norm.comp_injective (fun a b h => by omega)
        rw [Summable.tsum_eq_zero_add hv_norm, wSeq_zero, Int.cast_zero, zero_mul, norm_zero, zero_add,
          Summable.tsum_eq_zero_add hv_norm1]
        simp only [zero_add, wSeq_one, Int.cast_one, one_mul, pow_one, norm_pow]
      have htail_le : ∑' k : ℕ, ‖(wSeq (k + 2) : ℂ) * (τ ^ 2) ^ (k + 2)‖ ≤
          (12 * ‖τ‖ ^ 2) ^ 2 * (1 - 12 * ‖τ‖ ^ 2)⁻¹ := by
        rw [← tsum_geometric_of_lt_one (by positivity) hq_lt, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k => ?_)
          (hv_norm.comp_injective (add_left_injective 2))
          (hgeom.mul_left _)
        rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow]
        calc |(wSeq (k + 2) : ℝ)| * (‖τ‖ ^ 2) ^ (k + 2)
            ≤ (12 : ℝ) ^ (k + 2) * (‖τ‖ ^ 2) ^ (k + 2) :=
              mul_le_mul_of_nonneg_right (wSeq_bound (k + 2) (by omega)) (by positivity)
          _ = (12 * ‖τ‖ ^ 2) ^ (k + 2) := by rw [mul_pow]
          _ = (12 * ‖τ‖ ^ 2) ^ 2 * (12 * ‖τ‖ ^ 2) ^ k := by rw [pow_add]; ring
      have hτ2 : ‖τ‖ ^ 2 ≤ 1 / 64 := by
        have := pow_le_pow_left₀ (norm_nonneg τ) hτ 2
        linarith
      have h12τ2 : 12 * ‖τ‖ ^ 2 ≤ 12 / 64 := by linarith
      have hinv : (1 - 12 * ‖τ‖ ^ 2)⁻¹ ≤ (1 - 12 / 64 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      have hsq12 : (12 * ‖τ‖ ^ 2) ^ 2 ≤ (12 / 64 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h12τ2 2
      have hprod : (12 * ‖τ‖ ^ 2) ^ 2 * (1 - 12 * ‖τ‖ ^ 2)⁻¹ ≤
          (12 / 64 : ℝ) ^ 2 * (1 - 12 / 64 : ℝ)⁻¹ :=
        mul_le_mul hsq12 hinv (by positivity) (by positivity)
      linarith
    rw [hu_eq]
    have hfact : 3 * (1 + 2 * vVal) ^ 2 - 1 = 2 * (1 + (6 * vVal + 6 * vVal ^ 2)) := by ring
    rw [hfact, norm_mul, Complex.norm_ofNat]
    have hpert : ‖6 * vVal + 6 * vVal ^ 2‖ ≤ 1 / 2 := by
      calc ‖6 * vVal + 6 * vVal ^ 2‖
          ≤ ‖6 * vVal‖ + ‖6 * vVal ^ 2‖ := norm_add_le _ _
        _ = 6 * ‖vVal‖ + 6 * ‖vVal‖ ^ 2 := by simp [norm_pow]
        _ ≤ 6 * (7 / 100) + 6 * (7 / 100) ^ 2 := by nlinarith [norm_nonneg vVal]
        _ ≤ 1 / 2 := by norm_num
    have htri : (1 : ℝ) - ‖6 * vVal + 6 * vVal ^ 2‖ ≤ ‖1 + (6 * vVal + 6 * vVal ^ 2)‖ := by
      have h0 := norm_sub_norm_le (1 : ℂ) (-(6 * vVal + 6 * vVal ^ 2))
      rw [sub_neg_eq_add, norm_neg, norm_one] at h0
      linarith
    linarith

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  open Real Complex Finset BigOperators Metric
    OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1 in
  dsimp only [OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1]
  refine ⟨wSeq, bSeq, wSeq_one, wSeq_bound, bSeq_bound, h1_summable, ?_, ?_, h1_ode_deriv, h1_lower_bound⟩
  · rw [tsum_eq_single 0]
    · simp
    · intro s hs; simp [hs]
  · rw [tsum_eq_single 0]
    · simp
    · intro s hs; simp [hs]
