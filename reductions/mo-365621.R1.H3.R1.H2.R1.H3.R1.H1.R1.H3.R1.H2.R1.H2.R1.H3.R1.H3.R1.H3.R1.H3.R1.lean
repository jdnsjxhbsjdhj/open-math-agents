import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Dirichlet-divisor square-counting and upper-range remainder reduction for
  mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.

We reduce square-root decay of Turan's harmonic Liouville sum
  |sum_{1 <= k <= Y} (-1)^Omega(k) / k| <= C * Y^(-1/2 + eps)
to three hypotheses via exact Euclidean division Y / k + (Y % k) / k = Y / k:
  H1: Exact Liouville divisor-sum identity
      sum_{d | n} (-1)^Omega(d) = 1 if (Nat.sqrt n)^2 = n else 0 (unconditional);
  H2: Exact Dirichlet hyperbola double-counting identity
      sum_{1 <= k <= Y} f(k) * (Y / k) = sum_{1 <= n <= Y} sum_{d | n} f(d) (unconditional);
  H3: Square-root cancellation for the upper-range Liouville fractional-part sum
      |sum_{sqrt(Y) < k <= Y} (-1)^Omega(k) * ((Y % k) / k)| <= C * Y^(1/2 + eps).

Inside this reduction we prove unconditionally:
  1. Exact count of perfect squares in [1, Y] equals Nat.sqrt Y.
  2. Exact Euclidean division decomposition of Y * T(Y) into the floor sum and remainder sum.
  3. Unconditional sqrt(Y) bound on the lower-range remainder sum 1 <= k <= Nat.sqrt Y.
  4. Combination of H1, H2, H3 into |T(Y)| <= (max C 0 + 2) * Y^(-1/2 + eps).
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

open scoped BigOperators

/-- Hypothesis 1: Divisor sum of the Liouville function is the perfect-square indicator. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∑ d ∈ n.divisors, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors d)) =
      if (Nat.sqrt n) ^ 2 = n then (1 : ℝ) else 0

/-- Hypothesis 2: Dirichlet double-counting identity equating floor-weighted sums to divisor sums. -/
def H2 : Prop :=
  ∀ (f : ℕ → ℝ) (Y : ℕ), 1 ≤ Y →
    (∑ k ∈ Finset.Icc 1 Y, f k * ((Y / k : ℕ) : ℝ)) =
      ∑ n ∈ Finset.Icc 1 Y, ∑ d ∈ n.divisors, f d

/-- Hypothesis 3: Square-root cancellation for the upper-range Liouville fractional-part sum. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    |∑ k ∈ Finset.Icc (Nat.sqrt Y + 1) Y,
        ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * (((Y % k : ℕ) : ℝ) / (k : ℝ))| ≤
      C * (Y : ℝ) ^ ((1 : ℝ) / 2 + ε)

section Helpers

private lemma card_squares_Icc (Y : ℕ) :
    (∑ n ∈ Finset.Icc 1 Y, if (Nat.sqrt n) ^ 2 = n then (1 : ℝ) else 0) =
      ((Nat.sqrt Y : ℕ) : ℝ) := by
  rw [Finset.sum_boole]
  have hfilt :
      (Finset.Icc 1 Y).filter (fun n => (Nat.sqrt n) ^ 2 = n) =
        (Finset.Icc 1 (Nat.sqrt Y)).image (fun m => m ^ 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnY⟩, hsq⟩
      refine ⟨Nat.sqrt n, ⟨?_, Nat.sqrt_le_sqrt hnY⟩, hsq⟩
      by_contra h0
      have hze : Nat.sqrt n = 0 := by omega
      rw [hze] at hsq
      omega
    · rintro ⟨m, ⟨hm1, hmY⟩, rfl⟩
      have hsq_eq : Nat.sqrt (m ^ 2) = m := by
        rw [sq]
        exact Nat.sqrt_eq m
      have hm_le : m ^ 2 ≤ Y := by
        calc m ^ 2 ≤ (Nat.sqrt Y) ^ 2 := Nat.pow_le_pow_left hmY 2
          _ = Nat.sqrt Y * Nat.sqrt Y := sq _
          _ ≤ Y := Nat.sqrt_le Y
      refine ⟨⟨?_, hm_le⟩, ?_⟩
      · nlinarith
      · rw [hsq_eq]
  rw [hfilt, Finset.card_image_of_injective]
  · rw [Nat.card_Icc]
    have hsub : Nat.sqrt Y + 1 - 1 = Nat.sqrt Y := by omega
    rw [hsub]
  · intro a b hab
    nlinarith

private lemma euclidean_turan_decomp (Y : ℕ) :
    (Y : ℝ) * (∑ k ∈ Finset.Icc 1 Y, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) / (k : ℝ)) =
      (∑ k ∈ Finset.Icc 1 Y, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * ((Y / k : ℕ) : ℝ)) +
        (∑ k ∈ Finset.Icc 1 Y,
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * (((Y % k : ℕ) : ℝ) / (k : ℝ))) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdiv : (Y : ℝ) = (k : ℝ) * ((Y / k : ℕ) : ℝ) + ((Y % k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod Y k).symm
  have hdiv_div : (Y : ℝ) / (k : ℝ) = ((Y / k : ℕ) : ℝ) + ((Y % k : ℕ) : ℝ) / (k : ℝ) := by
    rw [hdiv, add_div, mul_div_cancel_left₀ _ hk_pos.ne']
  calc (Y : ℝ) * (((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) / (k : ℝ))
      = ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * ((Y : ℝ) / (k : ℝ)) := by ring
    _ = ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) *
          (((Y / k : ℕ) : ℝ) + ((Y % k : ℕ) : ℝ) / (k : ℝ)) := by rw [hdiv_div]
    _ = ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * ((Y / k : ℕ) : ℝ) +
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * (((Y % k : ℕ) : ℝ) / (k : ℝ)) := by
        ring

private lemma sum_Icc_split_sqrt (Y : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 Y, g k) =
      (∑ k ∈ Finset.Icc 1 (Nat.sqrt Y), g k) +
        (∑ k ∈ Finset.Icc (Nat.sqrt Y + 1) Y, g k) := by
  have hsq_le : Nat.sqrt Y ≤ Y := Nat.sqrt_le_self Y
  have hdisj : Disjoint (Finset.Icc 1 (Nat.sqrt Y)) (Finset.Icc (Nat.sqrt Y + 1) Y) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hunion : Finset.Icc 1 Y = Finset.Icc 1 (Nat.sqrt Y) ∪ Finset.Icc (Nat.sqrt Y + 1) Y := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma abs_low_rem_le_sqrt (Y : ℕ) :
    |∑ k ∈ Finset.Icc 1 (Nat.sqrt Y),
        ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * (((Y % k : ℕ) : ℝ) / (k : ℝ))| ≤
      ((Nat.sqrt Y : ℕ) : ℝ) := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ k ∈ Finset.Icc 1 (Nat.sqrt Y),
          |((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * (((Y % k : ℕ) : ℝ) / (k : ℝ))|
      ≤ ∑ _k ∈ Finset.Icc 1 (Nat.sqrt Y), (1 : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hmod : Y % k < k := Nat.mod_lt Y (by omega)
        have hdiv_le : ((Y % k : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
          rw [div_le_one hk_pos]
          exact_mod_cast le_of_lt hmod
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
        exact hdiv_le
    _ = ((Nat.sqrt Y : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        have hsub : Nat.sqrt Y + 1 - 1 = Nat.sqrt Y := by omega
        rw [hsub]

private lemma nat_sqrt_le_rpow_half (Y : ℕ) :
    ((Nat.sqrt Y : ℕ) : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2) := by
  have hsq : ((Nat.sqrt Y : ℕ) : ℝ) ^ 2 ≤ (Y : ℝ) := by
    exact_mod_cast (by rw [sq]; exact Nat.sqrt_le Y : (Nat.sqrt Y) ^ 2 ≤ Y)
  rw [← Real.sqrt_eq_rpow]
  calc ((Nat.sqrt Y : ℕ) : ℝ)
      = Real.sqrt (((Nat.sqrt Y : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt (Y : ℝ) := Real.sqrt_le_sqrt hsq

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 ε hε
  obtain ⟨C₀, hC₀⟩ := h3 ε hε
  set C₁ : ℝ := max C₀ 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right C₀ 0
  refine ⟨C₁ + 2, fun Y hY => ?_⟩
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hfloor_eq :
      (∑ k ∈ Finset.Icc 1 Y,
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * ((Y / k : ℕ) : ℝ)) =
        ((Nat.sqrt Y : ℕ) : ℝ) := by
    rw [h2 (fun k => ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k)) Y hY]
    calc ∑ n ∈ Finset.Icc 1 Y, ∑ d ∈ n.divisors, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors d)
        = ∑ n ∈ Finset.Icc 1 Y, if (Nat.sqrt n) ^ 2 = n then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun n hn => h1 n (Finset.mem_Icc.mp hn).1
      _ = ((Nat.sqrt Y : ℕ) : ℝ) := card_squares_Icc Y
  have hdecomp := euclidean_turan_decomp Y
  rw [hfloor_eq,
    sum_Icc_split_sqrt Y (fun k => ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * (((Y % k : ℕ) : ℝ) / (k : ℝ)))] at hdecomp
  have hupper_raw := hC₀ Y hY
  have hupper :
      |∑ k ∈ Finset.Icc (Nat.sqrt Y + 1) Y,
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * (((Y % k : ℕ) : ℝ) / (k : ℝ))| ≤
        C₁ * (Y : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
    le_trans hupper_raw
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.rpow_nonneg hY_pos.le _))
  have hlow := abs_low_rem_le_sqrt Y
  have hsqrt_le : ((Nat.sqrt Y : ℕ) : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
    le_trans (nat_sqrt_le_rpow_half Y)
      (Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith))
  have hmul_abs :
      (Y : ℝ) * |∑ k ∈ Finset.Icc 1 Y,
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) / (k : ℝ)| ≤
        (C₁ + 2) * (Y : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    have h1_abs :
        |(Y : ℝ) * ∑ k ∈ Finset.Icc 1 Y,
            ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) / (k : ℝ)| =
          (Y : ℝ) * |∑ k ∈ Finset.Icc 1 Y,
            ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) / (k : ℝ)| := by
      rw [abs_mul, abs_of_pos hY_pos]
    rw [← h1_abs, hdecomp]
    have htri1 := abs_add_le ((Nat.sqrt Y : ℕ) : ℝ)
      ((∑ k ∈ Finset.Icc 1 (Nat.sqrt Y),
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * (((Y % k : ℕ) : ℝ) / (k : ℝ))) +
        (∑ k ∈ Finset.Icc (Nat.sqrt Y + 1) Y,
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * (((Y % k : ℕ) : ℝ) / (k : ℝ))))
    have htri2 := abs_add_le
      (∑ k ∈ Finset.Icc 1 (Nat.sqrt Y),
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * (((Y % k : ℕ) : ℝ) / (k : ℝ)))
      (∑ k ∈ Finset.Icc (Nat.sqrt Y + 1) Y,
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) * (((Y % k : ℕ) : ℝ) / (k : ℝ)))
    have hsq_nn : |((Nat.sqrt Y : ℕ) : ℝ)| = ((Nat.sqrt Y : ℕ) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    linarith
  have hdiv_pow : (Y : ℝ) ^ ((1 : ℝ) / 2 + ε) / (Y : ℝ) = (Y : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
    rw [show (Y : ℝ) ^ ((1 : ℝ) / 2 + ε) / (Y : ℝ) =
        (Y : ℝ) ^ ((1 : ℝ) / 2 + ε) / (Y : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hY_pos]
    congr 1
    ring
  rw [← hdiv_pow, ← mul_div_assoc]
  exact (le_div_iff₀ hY_pos).mpr (by linarith)

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
