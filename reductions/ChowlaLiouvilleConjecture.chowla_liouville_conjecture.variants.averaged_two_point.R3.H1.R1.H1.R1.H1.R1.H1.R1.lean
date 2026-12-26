import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Discrete L2 short sums from the integral form of Matomaki-Radziwill-Tao,
Theorem A.1 (arXiv:1503.05121, Appendix A).

The target bounds `sum over v < X of |sum over r < k of f(v+r+1)|^2` by
`e k^2 X` for `M <= k <= exp(sqrt(log X))` and non-pretentious 1-bounded
completely multiplicative `f`.

* `H1` is the integral MRT bound on `[X, 2X]`, word for word the statement of the
  node `averaged_two_point.R1.H1.R1.H1.R1.H2.R1.H1` of the R1 tree.
* `H2` collects two elementary growth facts about `exp(sqrt(log X))`.

Glue (proved in `main`):
* `f 1` is `0` or `1`; if it is `0`, then `f` vanishes and the bound is trivial.
* Split each sum of length `k` into halves `k/2` and `k - k/2`, so that both lengths
  fit below `exp(sqrt(log Z))` for every dyadic scale `Z >= X / 2^(J+2)`.
* Cover `[0, Y)` by a short initial segment (trivial bound) and `J + 1` dyadic
  blocks `[Z, 2Z)` with `Z <= X`; on each block the integral of the short-interval
  mean square is a sum over unit intervals (`int_to_sum`).
* The prime-distance hypothesis on `[1, X]` passes to `[1, Z]` with a loss of at
  most `2 X / Z <= 2^(J+3)` (`tail_dist`).
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1

open Finset Filter Topology

/-- Matomaki-Radziwill-Tao, Theorem A.1 (arXiv:1503.05121, Appendix A), integral form:
the L2 short-interval mean square bound for non-pretentious 1-bounded completely
multiplicative functions with `10 <= h <= exp(sqrt(log X))`. Same statement as the
node `averaged_two_point.R1.H1.R1.H1.R1.H2.R1.H1`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
      C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-- Elementary growth facts for `exp (sqrt (log X))` at a fixed dyadic depth `J`. -/
def H2 : Prop :=
  ∀ J : ℕ, ∀ᶠ X : ℝ in atTop,
    Real.exp (Real.sqrt (Real.log X)) + 2 ^ J ≤ X / 4 ∧
    ∀ Z : ℝ, X / 2 ^ J ≤ Z →
      (Real.exp (Real.sqrt (Real.log X)) + 1) / 2 ≤ Real.exp (Real.sqrt (Real.log Z))

theorem int_to_sum (f : ℕ → ℂ) (Z h : ℕ) :
    ∫ x in (Z : ℝ)..(2 * (Z : ℝ)), ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Icc ⌈x⌉₊ ⌊x + (h : ℝ)⌋₊, f n‖ ^ 2 =
      ∑ u ∈ Ico Z (2 * Z), ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Ioc u (u + h), f n‖ ^ 2 := by
  set F : ℝ → ℝ := fun x => ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Icc ⌈x⌉₊ ⌊x + (h : ℝ)⌋₊, f n‖ ^ 2 with hFdef
  set c : ℕ → ℝ := fun u => ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Ioc u (u + h), f n‖ ^ 2 with hcdef
  have hF : ∀ u : ℕ, ∀ x ∈ Set.Ioo (u : ℝ) (u + 1), F x = c u := by
    intro u x hx
    have h1 : ⌈x⌉₊ = u + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      push_cast
      constructor <;> linarith [hx.1, hx.2]
    have h2 : ⌊x + (h : ℝ)⌋₊ = u + h := by
      rw [Nat.floor_eq_iff (by linarith [hx.1, (Nat.cast_nonneg u : (0 : ℝ) ≤ u), (Nat.cast_nonneg h : (0 : ℝ) ≤ h)])]
      push_cast
      constructor <;> linarith [hx.1, hx.2]
    have h3 : Icc (u + 1) (u + h) = Ioc u (u + h) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    simp only [hFdef, hcdef, h1, h2, h3]
  have key : ∀ u : ℕ, IntervalIntegrable F MeasureTheory.volume (u : ℝ) ((u : ℝ) + 1) ∧
      ∫ x in (u : ℝ)..((u : ℝ) + 1), F x = c u := by
    intro u
    have hle : (u : ℝ) ≤ u + 1 := by linarith
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle, integrableOn_Ioc_iff_integrableOn_Ioo]
      refine (MeasureTheory.integrableOn_const (C := c u) ?_).congr_fun
        (fun x hx => (hF u x hx).symm) measurableSet_Ioo
      simp
    · rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (hF u)]
      simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (f := F)
    (a := fun k : ℕ => ((Z + k : ℕ) : ℝ)) (n := Z) (fun k _ => by
      have := (key (Z + k)).1
      simpa [Nat.cast_add, add_assoc] using this)
  have e0 : ((Z + 0 : ℕ) : ℝ) = Z := by simp
  have eZ : ((Z + Z : ℕ) : ℝ) = 2 * Z := by push_cast; ring
  simp only [e0, eZ] at hsum
  rw [← hsum, Finset.sum_Ico_eq_sum_range, show 2 * Z - Z = Z by omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := (key (Z + k)).2
  rw [show (((Z + (k + 1) : ℕ)) : ℝ) = ((Z + k : ℕ) : ℝ) + 1 by push_cast; ring]
  exact this

theorem ioc_eq (f : ℕ → ℂ) (v k : ℕ) :
    ∑ n ∈ Ioc v (v + k), f n = ∑ r ∈ range k, f (v + r + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, show v + (k + 1) = (v + k) + 1 by ring,
      Finset.sum_Ioc_succ_top (by omega)]

theorem norm_short_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (v k : ℕ) :
    ‖∑ r ∈ range k, f (v+r+1)‖ ≤ k := by
  calc ‖∑ r ∈ range k, f (v+r+1)‖ ≤ ∑ r ∈ range k, ‖f (v+r+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range k, (1 : ℝ) := Finset.sum_le_sum fun r _ => hf _
    _ = k := by simp

theorem term_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (t : ℝ) (p : ℕ) :
    0 ≤ 1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re ∧
    1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re ≤ 2 := by
  have hn : ‖f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))‖ ≤ 1 := by
    rw [norm_mul]
    have : ‖Complex.exp (-Complex.I * t * Real.log (p : ℝ))‖ = 1 := by
      have : -Complex.I * t * Real.log (p : ℝ) = ((-(t * Real.log p) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [this, mul_one]
    exact hf p
  have h1 := Complex.re_le_norm (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ)))
  have h2 := Complex.abs_re_le_norm (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ)))
  have h3 := neg_abs_le (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re
  constructor <;> linarith

theorem tail_dist (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (t : ℝ) (Z X : ℕ) (hZ : 0 < Z) (hZX : Z ≤ X) :
    ∑ p ∈ (Icc 1 X).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) ≤
    ∑ p ∈ (Icc 1 Z).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) +
      2 * (X : ℝ) / Z := by
  set g : ℕ → ℝ := fun p => if Nat.Prime p then
    (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) else 0 with hg
  rw [Finset.sum_filter, Finset.sum_filter]
  change ∑ p ∈ Icc 1 X, g p ≤ ∑ p ∈ Icc 1 Z, g p + 2 * (X : ℝ) / Z
  rw [show Icc 1 X = Ioc 0 X from rfl, show Icc 1 Z = Ioc 0 Z from rfl,
    ← Finset.sum_Ioc_consecutive g (Nat.zero_le Z) hZX]
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hb : ∀ p ∈ Ioc Z X, g p ≤ 2 / Z := by
    intro p hp
    simp only [Finset.mem_Ioc] at hp
    simp only [hg]
    split_ifs
    · have hpR : (Z : ℝ) < p := by exact_mod_cast hp.1
      have hp0 : (0 : ℝ) < p := by linarith
      obtain ⟨a0, a2⟩ := term_le f hf t p
      calc (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
          ≤ 2 / (p : ℝ) := div_le_div_of_nonneg_right a2 hp0.le
        _ ≤ 2 / Z := div_le_div_of_nonneg_left (by norm_num) hZR hpR.le
    · positivity
  have hs := Finset.sum_le_sum hb
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hs
  have hc : ((X - Z : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.sub_le X Z
  have : ((X - Z : ℕ) : ℝ) * (2 / Z) ≤ 2 * (X : ℝ) / Z := by
    rw [mul_div_assoc', mul_comm]
    exact div_le_div_of_nonneg_right (by nlinarith) hZR.le
  linarith

theorem cover (Φ : ℕ → ℝ) (hΦ : ∀ n, 0 ≤ Φ n) (Z₀ J Y : ℕ) (hY : Y ≤ Z₀ * 2 ^ (J + 1)) :
    ∑ v ∈ range Y, Φ v ≤
      (∑ v ∈ range Z₀, Φ v) + ∑ j ∈ range (J + 1), ∑ n ∈ Ico (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j)), Φ n := by
  have h1 : ∑ v ∈ range Y, Φ v ≤ ∑ v ∈ Ico 0 (Z₀ * 2 ^ (J + 1)), Φ v := by
    rw [← Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hY) (fun _ _ _ => hΦ _)
  have hle : Z₀ ≤ Z₀ * 2 ^ (J + 1) := Nat.le_mul_of_pos_right Z₀ (by positivity)
  rw [← Finset.sum_Ico_consecutive Φ (Nat.zero_le Z₀) hle, ← Finset.range_eq_Ico] at h1
  have hdyad : ∀ m : ℕ, ∑ n ∈ Ico Z₀ (Z₀ * 2 ^ m), Φ n =
      ∑ j ∈ range m, ∑ n ∈ Ico (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j)), Φ n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1' : Z₀ ≤ Z₀ * 2 ^ m := Nat.le_mul_of_pos_right Z₀ (by positivity)
      have h2' : Z₀ * 2 ^ m ≤ Z₀ * 2 ^ (m + 1) := by
        rw [pow_succ]; nlinarith
      rw [← show Z₀ * 2 ^ (m + 1) = 2 * (Z₀ * 2 ^ m) by rw [pow_succ]; ring]
      exact (Finset.sum_Ico_consecutive Φ h1' h2').symm
  rw [hdyad (J + 1)] at h1
  exact h1

theorem sum_dyadic_geom (Z₀ m : ℕ) :
    ∑ j ∈ range m, ((Z₀ * 2 ^ j : ℕ) : ℝ) ≤ (Z₀ * 2 ^ m : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    push_cast at ih ⊢
    linarith

theorem log_log_sq_div_le {h : ℝ} (hh : 3 ≤ h) :
    Real.log (Real.log h) ^ 2 / Real.log h ^ 2 ≤ 4 / Real.log h := by
  have hlog1 : 1 ≤ Real.log h := by
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlogpos : 0 < Real.log h := by linarith
  have hll0 : 0 ≤ Real.log (Real.log h) := Real.log_nonneg hlog1
  have hll_le : Real.log (Real.log h) ≤ 2 * Real.sqrt (Real.log h) := by
    have hsq : Real.log (Real.log h) = 2 * Real.log (Real.sqrt (Real.log h)) := by
      have : Real.log h = Real.sqrt (Real.log h) ^ 2 := (Real.sq_sqrt hlogpos.le).symm
      conv_lhs => rw [this, Real.log_pow]
      ring
    rw [hsq]
    have hself := Real.log_le_self (Real.sqrt_nonneg (Real.log h))
    linarith
  have hsq_le : Real.log (Real.log h) ^ 2 ≤ 4 * Real.log h := by
    have := mul_self_le_mul_self hll0 hll_le
    rw [← sq, ← sq] at this
    calc Real.log (Real.log h) ^ 2 ≤ (2 * Real.sqrt (Real.log h)) ^ 2 := this
      _ = 4 * Real.sqrt (Real.log h) ^ 2 := by ring
      _ = 4 * Real.log h := by rw [Real.sq_sqrt hlogpos.le]
  rw [div_le_div_iff₀ (sq_pos_of_pos hlogpos) hlogpos]
  nlinarith

theorem exp_neg_mul_le {M : ℝ} (hM : 0 < M) :
    Real.exp (-M) * M ≤ 2 / M := by
  have hpow : M ^ 2 / 2 ≤ Real.exp M := by
    have h := Real.sum_le_exp_of_nonneg hM.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
      Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hexp : Real.exp (-M) = (Real.exp M)⁻¹ := Real.exp_neg M
  rw [hexp, mul_comm, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos M) hM]
  nlinarith

theorem log_rpow_bound (δ Z : ℝ) (hδ : 0 < δ) (hZ : Real.exp ((1 / δ) ^ 50) ≤ Z) :
    1 / Real.log Z ^ (1 / 50 : ℝ) ≤ δ := by
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ
  have hl : (1 / δ) ^ 50 ≤ Real.log Z := by
    rw [← Real.log_exp ((1 / δ) ^ 50)]
    exact Real.log_le_log (Real.exp_pos _) hZ
  have h0 : (0 : ℝ) ≤ (1 / δ) ^ 50 := by positivity
  have hr : ((1 / δ) ^ 50) ^ (1 / 50 : ℝ) ≤ Real.log Z ^ (1 / 50 : ℝ) :=
    Real.rpow_le_rpow h0 hl (by norm_num)
  have he : ((1 / δ) ^ 50) ^ (1 / 50 : ℝ) = 1 / δ := by
    rw [show (1 / 50 : ℝ) = ((50 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  rw [he] at hr
  have hpos : 0 < 1 / δ := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hr)]
  calc (1 : ℝ) = δ * (1 / δ) := by field_simp
    _ ≤ δ * Real.log Z ^ (1 / 50 : ℝ) := mul_le_mul_of_nonneg_left hr hδ.le

theorem split_sq (f : ℕ → ℂ) (v k1 k2 : ℕ) :
    ‖∑ r ∈ range (k1 + k2), f (v+r+1)‖ ^ 2 ≤
      2 * ‖∑ r ∈ range k1, f (v+r+1)‖ ^ 2 + 2 * ‖∑ r ∈ range k2, f ((k1 + v)+r+1)‖ ^ 2 := by
  rw [Finset.sum_range_add]
  have he : ∑ r ∈ range k2, f (v + (k1 + r) + 1) = ∑ r ∈ range k2, f ((k1 + v)+r+1) :=
    Finset.sum_congr rfl fun r _ => by congr 1; ring
  rw [he]
  set a := ∑ r ∈ range k1, f (v+r+1)
  set b := ∑ r ∈ range k2, f ((k1 + v)+r+1)
  have h := norm_add_le a b
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro hMR hR e he
  obtain ⟨C, hC, X₀, hMR⟩ := hMR
  set δ : ℝ := e / (24 * C) with hδ
  have hδp : 0 < δ := by positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (8 / e)
  have hJ2 : (8 / e : ℝ) < 2 ^ J := hJ.trans (by exact_mod_cast Nat.lt_two_pow_self)
  set M' : ℝ := max 1 (2 / δ) with hM'
  set H0 : ℝ := max 10 (Real.exp (4 / δ)) with hH0
  set Zmin : ℝ := max (max X₀ 10) (Real.exp ((1 / δ) ^ 50)) with hZmin
  refine ⟨M' + 2 ^ (J + 4), 2 * ⌈H0⌉₊ + 2, ?_⟩
  have hR' := tendsto_natCast_atTop_atTop.eventually (hR (J + 2))
  have hbig := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 ^ (J + 2) * Zmin + 8 / e + 1))
  filter_upwards [hR', hbig] with X hX hXbig
  obtain ⟨hXa, hXb⟩ := hX
  intro k hMk hkexp f hf hmul hK
  have hXR : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have h11 : f 1 * (f 1 - 1) = 0 := by
    have := hmul 1 1
    rw [Nat.mul_one] at this
    linear_combination (-1 : ℂ) * this
  rcases mul_eq_zero.mp h11 with hf0 | hf1
  · have hz : ∀ n, f n = 0 := fun n => by
      have := hmul n 1
      rw [Nat.mul_one, hf0, mul_zero] at this
      exact this
    simp only [hz, Finset.sum_const_zero, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  have hf1 : f 1 = 1 := by linear_combination hf1
  have hZminpos : (10 : ℝ) ≤ Zmin := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX8 : (8 / e : ℝ) ≤ X := by
    have : (0 : ℝ) ≤ 2 ^ (J + 2) * Zmin := by positivity
    linarith
  have hXZ : 2 ^ (J + 2) * Zmin ≤ (X : ℝ) := by
    have : (0 : ℝ) ≤ 8 / e := by positivity
    linarith
  have hsmallR : (k : ℝ) + 2 ^ (J + 2) ≤ X := by
    have : (0 : ℝ) ≤ X / 4 := by positivity
    linarith
  have hsmall : k + 2 ^ (J + 2) ≤ X := by exact_mod_cast hsmallR
  set k1 := k / 2 with hk1
  set k2 := k - k / 2 with hk2
  have hkk : k1 + k2 = k := by omega
  have hc : ⌈H0⌉₊ ≤ k1 := by omega
  have hk1ge : H0 ≤ (k1 : ℝ) := Nat.ceil_le.mp hc
  have hk2ge : H0 ≤ (k2 : ℝ) := hk1ge.trans (by exact_mod_cast (by omega : k1 ≤ k2))
  have hk1le : (k1 : ℝ) ≤ (Real.exp (Real.sqrt (Real.log X)) + 1) / 2 := by
    have : ((2 * k1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * k1 ≤ k)
    push_cast at this
    linarith
  have hk2le : (k2 : ℝ) ≤ (Real.exp (Real.sqrt (Real.log X)) + 1) / 2 := by
    have : ((2 * k2 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : 2 * k2 ≤ k + 1)
    push_cast at this
    linarith
  have hp1 : 2 ^ (J + 2) = 2 * 2 ^ (J + 1) := by ring
  have hp0 : 2 ^ (J + 1) = 2 * 2 ^ J := by ring
  have core : ∀ k' : ℕ, H0 ≤ k' → (k' : ℝ) ≤ (Real.exp (Real.sqrt (Real.log X)) + 1) / 2 →
      ∀ Y : ℕ, X ≤ Y → Y ≤ X + k / 2 →
      (∑ v ∈ range Y, ‖∑ r ∈ range k', f (v+r+1)‖ ^ 2) ≤ e / 2 * (k' : ℝ) ^ 2 * X := by
    intro k' hk'0 hk'1 Y hXY hYX
    have hk'10 : (10 : ℝ) ≤ k' := le_trans (le_max_left _ _) hk'0
    have hk'10n : 10 ≤ k' := by exact_mod_cast hk'10
    have hk'pos : (0 : ℝ) < k' := by linarith
    set Φ : ℕ → ℝ := fun v => ‖∑ r ∈ range k', f (v+r+1)‖ ^ 2 with hΦ
    set Z₀ := Y / 2 ^ (J + 1) + 1 with hZ₀
    have hpow : 0 < 2 ^ (J + 1) := by positivity
    have hcov : Y ≤ Z₀ * 2 ^ (J + 1) := by
      rw [hZ₀, add_mul, one_mul]
      exact (Nat.lt_div_mul_add hpow).le
    have hcov' : Y < Z₀ * 2 ^ (J + 1) := by
      rw [hZ₀, add_mul, one_mul]
      exact Nat.lt_div_mul_add hpow
    have hZ₀up : Z₀ * 2 ^ (J + 1) ≤ 2 * X := by
      have h1 : Z₀ * 2 ^ (J + 1) ≤ Y + 2 ^ (J + 1) := by
        rw [hZ₀, add_mul, one_mul]
        have := Nat.div_mul_le_self Y (2 ^ (J + 1))
        omega
      omega
    have hcv := cover Φ (fun _ => sq_nonneg _) Z₀ J Y hcov
    have hΦle : ∀ v, Φ v ≤ (k' : ℝ) ^ 2 := fun v =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_short_le f hf v k') 2
    have hinit : (∑ v ∈ range Z₀, Φ v) ≤ (Z₀ : ℝ) * (k' : ℝ) ^ 2 := by
      calc (∑ v ∈ range Z₀, Φ v) ≤ ∑ _v ∈ range Z₀, (k' : ℝ) ^ 2 := Finset.sum_le_sum fun v _ => hΦle v
        _ = (Z₀ : ℝ) * (k' : ℝ) ^ 2 := by simp
    have hZ₀R : (Z₀ : ℝ) * 2 ^ (J + 1) ≤ 2 * X := by exact_mod_cast hZ₀up
    have hZ₀lo : (X : ℝ) < (Z₀ : ℝ) * 2 ^ (J + 1) := by
      exact_mod_cast (lt_of_le_of_lt hXY hcov')
    have hZ₀le : (Z₀ : ℝ) ≤ e * X / 8 := by
      have h2 : (Z₀ : ℝ) * 2 ^ J ≤ X := by
        have : (2 : ℝ) ^ (J + 1) = 2 * 2 ^ J := by ring
        rw [this] at hZ₀R
        linarith
      have h3 : 8 ≤ e * 2 ^ J := by
        have := (div_lt_iff₀ he).mp hJ2
        linarith
      have hpJ : (0 : ℝ) < 2 ^ J := by positivity
      nlinarith
    have hblk : ∀ j ∈ range (J + 1),
        (∑ n ∈ Ico (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j)), Φ n) ≤
          (k' : ℝ) ^ 2 * ((Z₀ * 2 ^ j : ℕ) : ℝ) * (C * (3 * δ)) := by
      intro j hj
      have hjJ : j ≤ J := by simp only [Finset.mem_range] at hj; omega
      set Z := Z₀ * 2 ^ j with hZ
      have hZge : Z₀ ≤ Z := Nat.le_mul_of_pos_right Z₀ (by positivity)
      have hZle : Z ≤ Z₀ * 2 ^ J := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hjJ)
      have hZX : Z ≤ X := by
        have : Z₀ * 2 ^ (J + 1) = 2 * (Z₀ * 2 ^ J) := by ring
        omega
      have hZgeR : (Z₀ : ℝ) ≤ Z := by exact_mod_cast hZge
      have hZlow : (X : ℝ) / 2 ^ (J + 2) ≤ Z := by
        have : (X : ℝ) / 2 ^ (J + 2) ≤ Z₀ := by
          rw [div_le_iff₀ (by positivity)]
          have : (2 : ℝ) ^ (J + 2) = 2 * 2 ^ (J + 1) := by ring
          nlinarith [hZ₀lo, (by positivity : (0 : ℝ) ≤ Z₀)]
        linarith
      have hZmin_le : Zmin ≤ Z := by
        have : Zmin ≤ (X : ℝ) / 2 ^ (J + 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        linarith
      have hX0Z : X₀ ≤ (Z : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hZmin_le
      have h10Z : (10 : ℝ) ≤ Z := hZminpos.trans hZmin_le
      have hZpos : 0 < Z := by
        have : (0 : ℝ) < Z := by linarith
        exact_mod_cast this
      have hk'Z : (k' : ℝ) ≤ Real.exp (Real.sqrt (Real.log Z)) := hk'1.trans (hXb Z hZlow)
      have hdist : ∀ t : ℝ, |t| ≤ (Z : ℝ) → M' ≤ ∑ p ∈ (Finset.Icc 1 ⌊(Z : ℝ)⌋₊).filter Nat.Prime,
          (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
        intro t ht
        rw [Nat.floor_natCast]
        have hZXR : (Z : ℝ) ≤ X := by exact_mod_cast hZX
        have h1 := hK t (ht.trans hZXR)
        have h2 := tail_dist f hf t Z X hZpos hZX
        have h3 : 2 * (X : ℝ) / Z ≤ 2 ^ (J + 4) := by
          have hZR : (0 : ℝ) < Z := by exact_mod_cast hZpos
          rw [div_le_iff₀ hZR]
          rw [div_le_iff₀ (by positivity)] at hZlow
          have : (2 : ℝ) ^ (J + 4) * Z = 4 * (Z * 2 ^ (J + 2)) := by ring
          rw [this]
          linarith
        linarith
      have key := hMR Z k' hX0Z hk'10 hk'Z f hf1 (fun m n => hmul m n) hf M' (le_max_left _ _) hdist
      rw [int_to_sum] at key
      have hev : ∀ u, ‖(1 / ((k' : ℝ) : ℂ)) * ∑ n ∈ Ioc u (u + k'), f n‖ ^ 2 =
          Φ u / (k' : ℝ) ^ 2 := by
        intro u
        rw [hΦ]
        simp only
        rw [ioc_eq, norm_mul, mul_pow, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hk'pos]
        ring
      simp_rw [hev, ← Finset.sum_div] at key
      have herr : Real.exp (-M') * M' + Real.log (Real.log k') ^ 2 / Real.log k' ^ 2 +
          1 / Real.log Z ^ (1 / 50 : ℝ) ≤ 3 * δ := by
        have hM'pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_left _ _)
        have e1 : Real.exp (-M') * M' ≤ δ := by
          refine (exp_neg_mul_le hM'pos).trans ?_
          rw [div_le_iff₀ hM'pos]
          have : 2 / δ ≤ M' := le_max_right _ _
          rw [div_le_iff₀ hδp] at this
          linarith
        have e2 : Real.log (Real.log k') ^ 2 / Real.log k' ^ 2 ≤ δ := by
          refine (log_log_sq_div_le (by linarith)).trans ?_
          have hl : 4 / δ ≤ Real.log k' := by
            rw [Real.le_log_iff_exp_le hk'pos]
            exact le_trans (le_max_right _ _) hk'0
          have hlp : 0 < Real.log k' := lt_of_lt_of_le (by positivity) hl
          rw [div_le_iff₀ hlp]
          rw [div_le_iff₀ hδp] at hl
          linarith
        have e3 := log_rpow_bound δ Z hδp (le_trans (le_max_right _ _) hZmin_le)
        linarith
      have hZR : (0 : ℝ) < Z := by exact_mod_cast hZpos
      set S := ∑ n ∈ Ico Z (2 * Z), Φ n with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have key2 : 1 / (Z : ℝ) * (S / (k' : ℝ) ^ 2) ≤ C * (3 * δ) :=
        key.trans (mul_le_mul_of_nonneg_left herr hC.le)
      have : S = (k' : ℝ) ^ 2 * Z * (1 / (Z : ℝ) * (S / (k' : ℝ) ^ 2)) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left key2 (by positivity)
    have hgeom := sum_dyadic_geom Z₀ (J + 1)
    have hsumZ : (∑ j ∈ range (J + 1), (k' : ℝ) ^ 2 * ((Z₀ * 2 ^ j : ℕ) : ℝ) * (C * (3 * δ))) ≤
        (k' : ℝ) ^ 2 * (2 * X) * (C * (3 * δ)) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hZ2 : ((Z₀ * 2 ^ (J + 1) : ℕ) : ℝ) ≤ 2 * X := by exact_mod_cast hZ₀up
      have : (0 : ℝ) ≤ C * (3 * δ) := by positivity
      gcongr
      exact hgeom.trans hZ2
    have hCδ : C * (3 * δ) = e / 8 := by
      rw [hδ]; field_simp; ring
    rw [hCδ] at hsumZ
    have hk2' : (0 : ℝ) ≤ (k' : ℝ) ^ 2 := by positivity
    have hinit' : (Z₀ : ℝ) * (k' : ℝ) ^ 2 ≤ e * X / 8 * (k' : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hZ₀le hk2'
    clear_value Φ
    calc (∑ v ∈ range Y, Φ v) ≤ _ := hcv
      _ ≤ e * X / 8 * (k' : ℝ) ^ 2 + (k' : ℝ) ^ 2 * (2 * X) * (e / 8) := by
        have := Finset.sum_le_sum hblk
        rw [hCδ] at this
        linarith
      _ ≤ e / 2 * (k' : ℝ) ^ 2 * X := by
        have h0 : 0 ≤ e * (k' : ℝ) ^ 2 * X := by positivity
        have h1 : e * X / 8 * (k' : ℝ) ^ 2 + (k' : ℝ) ^ 2 * (2 * X) * (e / 8) =
          3 / 8 * (e * (k' : ℝ) ^ 2 * X) := by ring
        rw [h1]
        linarith
  have hA := core k1 hk1ge hk1le X le_rfl (by omega)
  have hB := core k2 hk2ge hk2le (k1 + X) (by omega) (by omega)
  have hshift : (∑ v ∈ range X, ‖∑ r ∈ range k2, f ((k1 + v)+r+1)‖ ^ 2) ≤
      ∑ v ∈ range (k1 + X), ‖∑ r ∈ range k2, f (v+r+1)‖ ^ 2 := by
    rw [Finset.sum_range_add]
    have : 0 ≤ ∑ v ∈ range k1, ‖∑ r ∈ range k2, f (v+r+1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hsplit : (∑ v ∈ range X, ‖∑ r ∈ range k, f (v+r+1)‖ ^ 2) ≤
      ∑ v ∈ range X, (2 * ‖∑ r ∈ range k1, f (v+r+1)‖ ^ 2 +
        2 * ‖∑ r ∈ range k2, f ((k1 + v)+r+1)‖ ^ 2) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have := split_sq f v k1 k2
    rwa [hkk] at this
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsplit
  have hkR : (k : ℝ) = k1 + k2 := by exact_mod_cast hkk.symm
  have hsq : (k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    rw [hkR]
    nlinarith [Nat.cast_nonneg (α := ℝ) k1, Nat.cast_nonneg (α := ℝ) k2]
  have hfin : e * ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) * X ≤ e * (k : ℝ) ^ 2 * X := by
    gcongr
  nlinarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1
