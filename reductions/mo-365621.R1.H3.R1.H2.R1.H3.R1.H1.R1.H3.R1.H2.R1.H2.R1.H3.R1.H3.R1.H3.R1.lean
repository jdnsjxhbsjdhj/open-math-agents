import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Liouville-Turan harmonic factorization reduction for
  mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.

We reduce square-root cancellation for the zeta(s + 1) / zeta(s) summatory function
  |sum_{1 <= m <= X} (1 / m) * sum_{c | m} c * mu(c)| <= C * X^(1/2 + eps)
to three hypotheses via the Dirichlet factorization
  zeta(s + 1) / zeta(s) = (zeta(s + 1) / zeta(2 * s)) * (zeta(2 * s) / zeta(s))
and Abel summation to Turan's harmonic Liouville sum T(Y) = sum_{1 <= k <= Y} (-1)^Omega(k) / k:
  H1: Exact Liouville-Moebius factorization of the zeta(s + 1) / zeta(s) summatory function
      in terms of L(Y) = sum_{1 <= k <= Y} (-1)^Omega(k) (unconditional);
  H2: Exact Abel summation relating L(Y) to Turan's harmonic Liouville sum T(Y) (unconditional);
  H3: Square-root decay of Turan's harmonic Liouville sum,
      |T(Y)| <= C * Y^(-1/2 + eps) for every eps > 0.

Inside this reduction we prove unconditionally:
  1. The elementary bound |mu(d)| <= 1 for all natural numbers d.
  2. Mean-value-theorem integral comparison bounds
     sum_{1 <= d <= N} d^(-1 - delta) <= 1 + 1 / delta (for delta > 0) and
     sum_{1 <= j <= M} j^(-alpha) <= M^(1 - alpha) / (1 - alpha) (for 0 < alpha < 1).
  3. Conversion of H2 and H3 into |L(Y)| <= 3 * C_1 * Y^(1/2 + eps') for eps' = min(eps, 1/4).
  4. Combination with H1 into |S(X)| <= C * X^(1/2 + eps).
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

open scoped BigOperators

/-- Hypothesis 1: Exact Liouville-Moebius factorization of the zeta(s + 1) / zeta(s)
summatory function. -/
def H1 : Prop :=
  ∀ X : ℕ, 1 ≤ X →
    (∑ m ∈ Finset.Icc 1 X,
        (∑ c ∈ m.divisors, (c : ℝ) * (ArithmeticFunction.moebius c : ℝ)) / (m : ℝ)) =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
        (ArithmeticFunction.moebius d : ℝ) *
          ∑ r ∈ Finset.Icc 1 (X / d ^ 2),
            (1 / (r : ℝ)) *
              ∑ k ∈ Finset.Icc 1 (X / (d ^ 2 * r)),
                ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k)

/-- Hypothesis 2: Exact Abel summation relating the Liouville summatory function L(Y)
to Turan's harmonic Liouville sum T(Y). -/
def H2 : Prop :=
  ∀ Y : ℕ, 1 ≤ Y →
    (∑ k ∈ Finset.Icc 1 Y, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k)) =
      (Y : ℝ) * (∑ k ∈ Finset.Icc 1 Y, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) / (k : ℝ)) -
        ∑ j ∈ Finset.Icc 1 (Y - 1),
          ∑ k ∈ Finset.Icc 1 j, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) / (k : ℝ)

/-- Hypothesis 3: Square-root decay of Turan's harmonic Liouville sum T(Y) = O_eps(Y^(-1/2 + eps)). -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    |∑ k ∈ Finset.Icc 1 Y, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) / (k : ℝ)| ≤
      C * (Y : ℝ) ^ (-(1 : ℝ) / 2 + ε)

section Helpers

private noncomputable def liouvilleSum (Y : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 Y, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k)

private noncomputable def turanSum (Y : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 Y, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) / (k : ℝ)

private lemma abs_moebius_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · have h1 : |ArithmeticFunction.moebius d| = 1 :=
      ArithmeticFunction.abs_moebius_eq_one_of_squarefree h
    have h2 : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      exact_mod_cast h1
    linarith
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

private lemma rpow_neg_one_sub_le_diff {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    (d : ℝ) ^ (-1 - δ) ≤ (((d - 1 : ℕ) : ℝ) ^ (-δ) - (d : ℝ) ^ (-δ)) / δ := by
  set a : ℝ := ((d - 1 : ℕ) : ℝ)
  set b : ℝ := (d : ℝ)
  have ha_pos : 0 < a := by dsimp only [a]; exact_mod_cast (by omega : 0 < d - 1)
  have hab : a < b := by dsimp only [a, b]; exact_mod_cast (by omega : d - 1 < d)
  have hba : b - a = 1 := by
    dsimp only [a, b]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  let f : ℝ → ℝ := fun t => -t ^ (-δ) / δ
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha_pos ht.1)
    exact ((((continuousAt_id.rpow_const (Or.inl ht_ne)).neg).div_const δ).continuousWithinAt)
  have hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (t ^ (-1 - δ)) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt (lt_trans ha_pos ht.1)
    have h1 : HasDerivAt (fun x : ℝ => x ^ (-δ)) ((-δ) * t ^ (-δ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_ne)
    have h2 : HasDerivAt f (-((-δ) * t ^ (-δ - 1)) / δ) t := (h1.neg).div_const δ
    have hsimp : -((-δ) * t ^ (-δ - 1)) / δ = t ^ (-1 - δ) := by
      have hexp : -δ - 1 = -1 - δ := by ring
      rw [hexp]
      field_simp [hδ.ne']
    rwa [hsimp] at h2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (-1 - δ)) hab hf_cont hf_deriv
  have hc_pos : 0 < c := lt_trans ha_pos hc.1
  have hcb : c ≤ b := le_of_lt hc.2
  have hle : b ^ (-1 - δ) ≤ c ^ (-1 - δ) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hcb (by linarith)
  rw [hslope, hba, div_one] at hle
  have hdiff : f b - f a = (a ^ (-δ) - b ^ (-δ)) / δ := by
    dsimp only [f]
    ring
  rwa [hdiff] at hle

private lemma sum_rpow_neg_one_sub_le (N : ℕ) (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-1 - δ) ≤ 1 + 1 / δ := by
  have htail : ∑ d ∈ Finset.Icc 2 N, (d : ℝ) ^ (-1 - δ) ≤ (1 - (N : ℝ) ^ (-δ)) / δ := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · have hemp : Finset.Icc 2 1 = ∅ := by decide
      rw [hemp, Finset.sum_empty]
      simp
    · induction N, hN2 using Nat.le_induction with
      | base =>
        have h : Finset.Icc 2 2 = {2} := by decide
        rw [h, Finset.sum_singleton]
        have h2 := rpow_neg_one_sub_le_diff (d := 2) le_rfl hδ
        simpa using h2
      | succ n hn ih =>
        have hs : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
        have hstep := rpow_neg_one_sub_le_diff (d := n + 1) (by omega) hδ
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub] at hstep
        calc ((n + 1 : ℕ) : ℝ) ^ (-1 - δ) + ∑ d ∈ Finset.Icc 2 n, (d : ℝ) ^ (-1 - δ)
            ≤ ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) / δ + (1 - (n : ℝ) ^ (-δ)) / δ :=
              add_le_add hstep (ih (by omega))
          _ = (1 - ((n + 1 : ℕ) : ℝ) ^ (-δ)) / δ := by ring
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg N) (-δ)
  have hdiv : (1 - (N : ℝ) ^ (-δ)) / δ ≤ 1 / δ :=
    div_le_div_of_nonneg_right (by linarith) hδ.le
  linarith

private lemma rpow_neg_alpha_le_diff {j : ℕ} (hj : 2 ≤ j) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (j : ℝ) ^ (-α) ≤ ((j : ℝ) ^ (1 - α) - ((j - 1 : ℕ) : ℝ) ^ (1 - α)) / (1 - α) := by
  set a : ℝ := ((j - 1 : ℕ) : ℝ)
  set b : ℝ := (j : ℝ)
  have ha_pos : 0 < a := by dsimp only [a]; exact_mod_cast (by omega : 0 < j - 1)
  have hab : a < b := by dsimp only [a, b]; exact_mod_cast (by omega : j - 1 < j)
  have hba : b - a = 1 := by
    dsimp only [a, b]
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    ring
  have h1α_pos : 0 < 1 - α := by linarith
  let f : ℝ → ℝ := fun t => t ^ (1 - α) / (1 - α)
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha_pos ht.1)
    exact (((continuousAt_id.rpow_const (Or.inl ht_ne)).div_const (1 - α)).continuousWithinAt)
  have hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (t ^ (-α)) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt (lt_trans ha_pos ht.1)
    have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - α)) ((1 - α) * t ^ ((1 - α) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_ne)
    have h2 : HasDerivAt f (((1 - α) * t ^ ((1 - α) - 1)) / (1 - α)) t := h1.div_const (1 - α)
    have hsimp : ((1 - α) * t ^ ((1 - α) - 1)) / (1 - α) = t ^ (-α) := by
      have hexp : (1 - α) - 1 = -α := by ring
      rw [hexp]
      field_simp [h1α_pos.ne']
    rwa [hsimp] at h2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (-α)) hab hf_cont hf_deriv
  have hc_pos : 0 < c := lt_trans ha_pos hc.1
  have hcb : c ≤ b := le_of_lt hc.2
  have hle : b ^ (-α) ≤ c ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hcb (by linarith)
  rw [hslope, hba, div_one] at hle
  have hdiff : f b - f a = (b ^ (1 - α) - a ^ (1 - α)) / (1 - α) := by
    dsimp only [f]
    ring
  rwa [hdiff] at hle

private lemma sum_rpow_neg_alpha_le (M : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ (-α) ≤ (M : ℝ) ^ (1 - α) / (1 - α) := by
  have h1α_pos : 0 < 1 - α := by linarith
  induction M with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := by decide
    rw [hemp, Finset.sum_empty, Nat.cast_zero, Real.zero_rpow h1α_pos.ne', zero_div]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · have h1 : Finset.Icc 1 1 = {1} := by decide
      rw [h1, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, Real.one_rpow]
      exact (le_div_iff₀ h1α_pos).mpr (by linarith)
    · have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp)]
      have hstep := rpow_neg_alpha_le_diff (j := m + 1) (by omega) hα0 hα1
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at hstep
      calc ((m + 1 : ℕ) : ℝ) ^ (-α) + ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-α)
          ≤ (((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) / (1 - α) +
              (m : ℝ) ^ (1 - α) / (1 - α) := add_le_add hstep ih
        _ = ((m + 1 : ℕ) : ℝ) ^ (1 - α) / (1 - α) := by ring

private lemma liouvilleSum_bound_of_turan (h2 : H2) {ε' C₁ : ℝ}
    (hε'0 : 0 < ε') (hε'le : ε' ≤ 1 / 4) (hC₁_nn : 0 ≤ C₁)
    (hturan : ∀ Y : ℕ, 1 ≤ Y → |turanSum Y| ≤ C₁ * (Y : ℝ) ^ (-(1 : ℝ) / 2 + ε'))
    {Y : ℕ} (hY : 1 ≤ Y) :
    |liouvilleSum Y| ≤ 3 * C₁ * (Y : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have habel : liouvilleSum Y = (Y : ℝ) * turanSum Y - ∑ j ∈ Finset.Icc 1 (Y - 1), turanSum j :=
    h2 Y hY
  rw [habel]
  have htri : |(Y : ℝ) * turanSum Y - ∑ j ∈ Finset.Icc 1 (Y - 1), turanSum j| ≤
      (Y : ℝ) * |turanSum Y| + ∑ j ∈ Finset.Icc 1 (Y - 1), |turanSum j| := by
    have h1 := abs_sub ((Y : ℝ) * turanSum Y) (∑ j ∈ Finset.Icc 1 (Y - 1), turanSum j)
    have h2' : |(Y : ℝ) * turanSum Y| = (Y : ℝ) * |turanSum Y| := by
      rw [abs_mul, abs_of_pos hY_pos]
    have h3' : |∑ j ∈ Finset.Icc 1 (Y - 1), turanSum j| ≤
        ∑ j ∈ Finset.Icc 1 (Y - 1), |turanSum j| := Finset.abs_sum_le_sum_abs _ _
    linarith
  have hterm1 : (Y : ℝ) * |turanSum Y| ≤ C₁ * (Y : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
    have h1 := mul_le_mul_of_nonneg_left (hturan Y hY) hY_pos.le
    have hpow : (Y : ℝ) * (C₁ * (Y : ℝ) ^ (-(1 : ℝ) / 2 + ε')) =
        C₁ * (Y : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
      calc (Y : ℝ) * (C₁ * (Y : ℝ) ^ (-(1 : ℝ) / 2 + ε'))
          = C₁ * ((Y : ℝ) ^ (1 : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2 + ε')) := by
            rw [Real.rpow_one]; ring
        _ = C₁ * (Y : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
            rw [← Real.rpow_add hY_pos]
            congr 2
            ring
    linarith
  set α : ℝ := (1 : ℝ) / 2 - ε'
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith
  have hnegα : -α = -(1 : ℝ) / 2 + ε' := by dsimp only [α]; ring
  have h1α : 1 - α = (1 : ℝ) / 2 + ε' := by dsimp only [α]; ring
  have hterm2 : ∑ j ∈ Finset.Icc 1 (Y - 1), |turanSum j| ≤
      2 * C₁ * (Y : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
    have hsum1 : ∑ j ∈ Finset.Icc 1 (Y - 1), |turanSum j| ≤
        ∑ j ∈ Finset.Icc 1 (Y - 1), C₁ * (j : ℝ) ^ (-α) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [hnegα]
      exact hturan j hj1
    rw [← Finset.mul_sum] at hsum1
    have hsum2 := sum_rpow_neg_alpha_le (Y - 1) hα0 hα1
    rw [h1α] at hsum2
    have hYm1_le : ((Y - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε') ≤ (Y : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
      exact_mod_cast (by omega : Y - 1 ≤ Y)
    have hdiv_le : ((Y - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε') / ((1 : ℝ) / 2 + ε') ≤
        2 * (Y : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
      have h1 : ((Y - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε') / ((1 : ℝ) / 2 + ε') ≤
          (Y : ℝ) ^ ((1 : ℝ) / 2 + ε') / ((1 : ℝ) / 2) := by
        calc ((Y - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε') / ((1 : ℝ) / 2 + ε')
            ≤ (Y : ℝ) ^ ((1 : ℝ) / 2 + ε') / ((1 : ℝ) / 2 + ε') :=
              div_le_div_of_nonneg_right hYm1_le (by linarith)
          _ ≤ (Y : ℝ) ^ ((1 : ℝ) / 2 + ε') / ((1 : ℝ) / 2) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hY_pos.le _) (by norm_num) (by linarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsum2 hdiv_le) hC₁_nn
    linarith
  linarith

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 ε hε
  set ε' : ℝ := min ε ((1 : ℝ) / 4)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'le_ε : ε' ≤ ε := min_le_left ε ((1 : ℝ) / 4)
  have hε'le : ε' ≤ (1 : ℝ) / 4 := min_le_right ε ((1 : ℝ) / 4)
  obtain ⟨C₀, hC₀⟩ := h3 ε' hε'0
  set C₁ : ℝ := max C₀ 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right C₀ 0
  have hturan : ∀ Y : ℕ, 1 ≤ Y → |turanSum Y| ≤ C₁ * (Y : ℝ) ^ (-(1 : ℝ) / 2 + ε') := by
    intro Y hY
    have hY_nn : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
    exact le_trans (hC₀ Y hY)
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.rpow_nonneg hY_nn _))
  set C : ℝ := 9 * C₁ * (1 + 1 / (2 * ε'))
  refine ⟨C, fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hfac :
      (∑ m ∈ Finset.Icc 1 X,
          (∑ c ∈ m.divisors, (c : ℝ) * (ArithmeticFunction.moebius c : ℝ)) / (m : ℝ)) =
        ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          (ArithmeticFunction.moebius d : ℝ) *
            ∑ r ∈ Finset.Icc 1 (X / d ^ 2),
              (1 / (r : ℝ)) * liouvilleSum (X / (d ^ 2 * r)) := h1 X hX
  rw [hfac]
  have houter_abs :
      |∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          (ArithmeticFunction.moebius d : ℝ) *
            ∑ r ∈ Finset.Icc 1 (X / d ^ 2),
              (1 / (r : ℝ)) * liouvilleSum (X / (d ^ 2 * r))| ≤
        ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          |(ArithmeticFunction.moebius d : ℝ) *
            ∑ r ∈ Finset.Icc 1 (X / d ^ 2),
              (1 / (r : ℝ)) * liouvilleSum (X / (d ^ 2 * r))| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm_d : ∀ d ∈ Finset.Icc 1 (Nat.sqrt X),
      |(ArithmeticFunction.moebius d : ℝ) *
          ∑ r ∈ Finset.Icc 1 (X / d ^ 2),
            (1 / (r : ℝ)) * liouvilleSum (X / (d ^ 2 * r))| ≤
        9 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε') := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdsq : d ≤ Nat.sqrt X := (Finset.mem_Icc.mp hd).2
    have hd2_le : d ^ 2 ≤ X := by
      have := Nat.le_sqrt.mp hdsq
      nlinarith
    have hd2_pos : 0 < d ^ 2 := by positivity
    have hXd2_ge1 : 1 ≤ X / d ^ 2 := Nat.div_pos hd2_le hd2_pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    rw [abs_mul]
    have hinner_abs :
        |∑ r ∈ Finset.Icc 1 (X / d ^ 2),
            (1 / (r : ℝ)) * liouvilleSum (X / (d ^ 2 * r))| ≤
          ∑ r ∈ Finset.Icc 1 (X / d ^ 2),
            (3 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε')) *
              (r : ℝ) ^ (-1 - (1 : ℝ) / 2) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r hr => ?_)
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_le : r ≤ X / d ^ 2 := (Finset.mem_Icc.mp hr).2
      have hd2r_le : d ^ 2 * r ≤ X := by
        calc d ^ 2 * r ≤ d ^ 2 * (X / d ^ 2) := Nat.mul_le_mul_left (d ^ 2) hr_le
          _ ≤ X := Nat.mul_div_le X (d ^ 2)
      have hd2r_pos : 0 < d ^ 2 * r := Nat.mul_pos hd2_pos (by omega)
      have hY1 : 1 ≤ X / (d ^ 2 * r) := Nat.div_pos hd2r_le hd2r_pos
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      rw [abs_mul, abs_of_pos (div_pos one_pos hr_pos)]
      have hL := liouvilleSum_bound_of_turan h2 hε'0 hε'le hC₁_nn hturan hY1
      have hdiv_le : ((X / (d ^ 2 * r) : ℕ) : ℝ) ≤ (X : ℝ) / ((d : ℝ) ^ 2 * (r : ℝ)) := by
        have h : ((X / (d ^ 2 * r) : ℕ) : ℝ) ≤ (X : ℝ) / ((d ^ 2 * r : ℕ) : ℝ) := Nat.cast_div_le
        push_cast at h
        exact h
      have hrpow_div :
          ((X / (d ^ 2 * r) : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε') ≤
            (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε') *
              (r : ℝ) ^ (-(1 : ℝ) / 2 - ε') := by
        have hmono : ((X / (d ^ 2 * r) : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε') ≤
            ((X : ℝ) / ((d : ℝ) ^ 2 * (r : ℝ))) ^ ((1 : ℝ) / 2 + ε') :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le (by linarith)
        have hrew : ((X : ℝ) / ((d : ℝ) ^ 2 * (r : ℝ))) ^ ((1 : ℝ) / 2 + ε') =
            (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε') *
              (r : ℝ) ^ (-(1 : ℝ) / 2 - ε') := by
          rw [Real.div_rpow hX_pos.le (by positivity),
            Real.mul_rpow (by positivity) hr_pos.le,
            ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le]
          have hd_exp : (2 : ℕ) * ((1 : ℝ) / 2 + ε') = 1 + 2 * ε' := by push_cast; ring
          rw [hd_exp, div_eq_mul_inv, mul_inv,
            ← Real.rpow_neg hd_pos.le, ← Real.rpow_neg hr_pos.le]
          have hd_neg : -(1 + 2 * ε') = -1 - 2 * ε' := by ring
          have hr_neg : -((1 : ℝ) / 2 + ε') = -(1 : ℝ) / 2 - ε' := by ring
          rw [hd_neg, hr_neg, mul_assoc]
        linarith
      have hr_comb : (1 / (r : ℝ)) * (r : ℝ) ^ (-(1 : ℝ) / 2 - ε') ≤
          (r : ℝ) ^ (-1 - (1 : ℝ) / 2) := by
        have heq : (1 / (r : ℝ)) * (r : ℝ) ^ (-(1 : ℝ) / 2 - ε') =
            (r : ℝ) ^ (-(3 : ℝ) / 2 - ε') := by
          rw [one_div, ← Real.rpow_neg_one (r : ℝ), ← Real.rpow_add hr_pos]
          congr 1
          ring
        rw [heq]
        exact Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith)
      calc (1 / (r : ℝ)) * |liouvilleSum (X / (d ^ 2 * r))|
          ≤ (1 / (r : ℝ)) * (3 * C₁ * ((X / (d ^ 2 * r) : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε')) :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ ≤ (1 / (r : ℝ)) * (3 * C₁ * ((X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε') *
              (r : ℝ) ^ (-(1 : ℝ) / 2 - ε'))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_div (by positivity))
              (by positivity)
        _ = (3 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε')) *
              ((1 / (r : ℝ)) * (r : ℝ) ^ (-(1 : ℝ) / 2 - ε')) := by ring
        _ ≤ (3 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε')) *
              (r : ℝ) ^ (-1 - (1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hr_comb (by positivity)
    rw [← Finset.mul_sum] at hinner_abs
    have hsum_r : ∑ r ∈ Finset.Icc 1 (X / d ^ 2), (r : ℝ) ^ (-1 - (1 : ℝ) / 2) ≤ 3 := by
      have h := sum_rpow_neg_one_sub_le (X / d ^ 2) hXd2_ge1 (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
      linarith
    have hinner_le : |∑ r ∈ Finset.Icc 1 (X / d ^ 2),
            (1 / (r : ℝ)) * liouvilleSum (X / (d ^ 2 * r))| ≤
          9 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε') := by
      have hfac_nn : 0 ≤ 3 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε') := by
        positivity
      calc |∑ r ∈ Finset.Icc 1 (X / d ^ 2),
              (1 / (r : ℝ)) * liouvilleSum (X / (d ^ 2 * r))|
          ≤ (3 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε')) *
              ∑ r ∈ Finset.Icc 1 (X / d ^ 2), (r : ℝ) ^ (-1 - (1 : ℝ) / 2) := hinner_abs
        _ ≤ (3 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε')) * 3 :=
            mul_le_mul_of_nonneg_left hsum_r hfac_nn
        _ = 9 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε') := by ring
    calc |(ArithmeticFunction.moebius d : ℝ)| *
            |∑ r ∈ Finset.Icc 1 (X / d ^ 2),
              (1 / (r : ℝ)) * liouvilleSum (X / (d ^ 2 * r))|
        ≤ 1 * (9 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε')) :=
          mul_le_mul (abs_moebius_le_one d) hinner_le (abs_nonneg _) zero_le_one
      _ = 9 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε') := one_mul _
  have hsqrt_ge1 : 1 ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    omega
  have hsum_d := sum_rpow_neg_one_sub_le (Nat.sqrt X) hsqrt_ge1 (show (0 : ℝ) < 2 * ε' by linarith)
  have hpow_X : (X : ℝ) ^ ((1 : ℝ) / 2 + ε') ≤ (X : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  calc |∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          (ArithmeticFunction.moebius d : ℝ) *
            ∑ r ∈ Finset.Icc 1 (X / d ^ 2),
              (1 / (r : ℝ)) * liouvilleSum (X / (d ^ 2 * r))|
      ≤ ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          9 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') * (d : ℝ) ^ (-1 - 2 * ε') :=
        le_trans houter_abs (Finset.sum_le_sum hterm_d)
    _ = (9 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε')) *
          ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (d : ℝ) ^ (-1 - 2 * ε') := by
        rw [← Finset.mul_sum]
    _ ≤ (9 * C₁ * (X : ℝ) ^ ((1 : ℝ) / 2 + ε')) * (1 + 1 / (2 * ε')) :=
        mul_le_mul_of_nonneg_left hsum_d (by positivity)
    _ = C * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') := by dsimp only [C]; ring
    _ ≤ C * (X : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
        mul_le_mul_of_nonneg_left hpow_X (by dsimp only [C]; positivity)

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
