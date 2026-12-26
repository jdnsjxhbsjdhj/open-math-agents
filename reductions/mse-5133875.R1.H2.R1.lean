import OMAReductions.R_mse_5133875_R1

/-!
# Reduction mse-5133875.R1.H2.R1: polar form and Diophantine separation

We prove unconditionally:
1. `P n = (((1 : ℂ) + (2 * Real.pi : ℝ) * Complex.I) ^ (n + 1)).re` via the binomial theorem.
2. `P n = (Real.sqrt (1 + 4 * Real.pi ^ 2)) ^ (n + 1) * Real.cos ((n + 1) * Real.arctan (2 * Real.pi))`
   via `Real.cos_arctan`, `Real.sin_arctan`, and de Moivre's formula.
3. `4 / Real.sqrt (1 + 4 * Real.pi ^ 2) < 2 / 3` from `3 < Real.pi`.
4. Jordan's inequality gives `|Real.cos x| ≥ (2 / Real.pi) * |x - (2 * ⌊x / Real.pi⌋ + 1) * (Real.pi / 2)|`.

Consequently, `OMA.R_mse_5133875_R1.H2` reduces to a pure exponential Diophantine
separation of `(n + 1) * (Real.arctan (2 * Real.pi) / Real.pi)` from half-integers `k + 1 / 2`.
-/

namespace OMA.R_mse_5133875_R1_H2_R1

open OMA.S_mse_5133875

private lemma re_I_mul_pow (x : ℝ) (k : ℕ) :
    (((x : ℂ) * Complex.I) ^ k).re =
      if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) * x ^ k else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (m + m) % 2 = 0 := by omega
    have hdiv : (m + m) / 2 = m := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    have hmul : ((x : ℂ) * Complex.I) ^ (m + m) = (((-1 : ℝ) ^ m * x ^ (m + m) : ℝ) : ℂ) := by
      rw [show m + m = 2 * m by omega, mul_pow, pow_mul Complex.I 2 m, Complex.I_sq]
      push_cast
      ring
    rw [hmul, Complex.ofReal_re]
  · have hmod : (2 * m + 1) % 2 = 1 := by omega
    simp only [hmod, one_ne_zero, ↓reduceIte]
    have hmul : ((x : ℂ) * Complex.I) ^ (2 * m + 1) =
        (((-1 : ℝ) ^ m * x ^ (2 * m + 1) : ℝ) : ℂ) * Complex.I := by
      rw [pow_succ, mul_pow, pow_mul Complex.I 2 m, Complex.I_sq]
      push_cast
      ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private lemma P_eq_re_pow (n : ℕ) :
    P n = (((1 : ℂ) + (2 * Real.pi : ℝ) * Complex.I) ^ (n + 1)).re := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero, re_I_mul_pow]
  unfold P
  have hzero : ∀ j ∈ Finset.range (n + 2), ¬ (2 * j < n + 2) →
      (-1 : ℝ) ^ j * ((n + 1).choose (2 * j) : ℝ) * (2 * Real.pi) ^ (2 * j) = 0 := by
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [← Finset.sum_filter_of_ne (fun j hj hne => by_contra fun h => hne (hzero j hj h))]
  rw [show (∑ x ∈ Finset.range (n + 1 + 1),
      (if x % 2 = 0 then (-1 : ℝ) ^ (x / 2) * (2 * Real.pi) ^ x else 0) * ((n + 1).choose x : ℝ))
      = ∑ x ∈ (Finset.range (n + 2)).filter (fun x => x % 2 = 0),
          (-1 : ℝ) ^ (x / 2) * (2 * Real.pi) ^ x * ((n + 1).choose x : ℝ) by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring]
  refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.2, by omega⟩
  · intro a _ b _ hab
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨k / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro j _
    simp only [Nat.mul_div_right _ (by norm_num : 0 < 2)]
    ring

private lemma deMoivre (θ : ℝ) (m : ℕ) :
    ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ m =
      (Real.cos (m * θ) : ℂ) + (Real.sin (m * θ) : ℂ) * Complex.I := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    apply Complex.ext <;>
      simp [Nat.cast_succ, add_mul, Real.cos_add, Real.sin_add] <;>
      ring

private lemma P_eq_polar (n : ℕ) :
    P n = (Real.sqrt (1 + 4 * Real.pi ^ 2)) ^ (n + 1) *
      Real.cos ((n + 1 : ℝ) * Real.arctan (2 * Real.pi)) := by
  rw [P_eq_re_pow]
  set r := Real.sqrt (1 + 4 * Real.pi ^ 2)
  set θ := Real.arctan (2 * Real.pi)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hsq : 1 + (2 * Real.pi) ^ 2 = 1 + 4 * Real.pi ^ 2 := by ring
  have hcos : Real.cos θ = 1 / r := by
    rw [Real.cos_arctan, hsq]
  have hsin : Real.sin θ = 2 * Real.pi / r := by
    rw [Real.sin_arctan, hsq]
  have hfactor : (1 : ℂ) + (2 * Real.pi : ℝ) * Complex.I =
      (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [hcos, hr_pos.ne']
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul,
        add_zero, zero_add, hsin]
      field_simp
  rw [hfactor, mul_pow, deMoivre]
  rw [show ((r : ℂ) ^ (n + 1)) = ((r ^ (n + 1) : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  push_cast
  rfl

private lemma base_bound : 4 / Real.sqrt (1 + 4 * Real.pi ^ 2) < 2 / 3 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : (36 : ℝ) < 1 + 4 * Real.pi ^ 2 := by nlinarith
  have h2 : (6 : ℝ) < Real.sqrt (1 + 4 * Real.pi ^ 2) := by
    have : Real.sqrt 36 = 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma abs_cos_add_int_mul_pi (y : ℝ) (k : ℤ) :
    |Real.cos (y + (k : ℝ) * Real.pi)| = |Real.cos y| := by
  rw [Real.cos_add, Real.sin_int_mul_pi, mul_zero, sub_zero, Real.cos_int_mul_pi, abs_mul]
  have h1 : |((-1 : ℝ) ^ k)| = 1 := by
    rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [h1, mul_one]

private lemma abs_cos_ge_two_div_pi (x : ℝ) :
    (2 / Real.pi) * |x - (2 * (⌊x / Real.pi⌋ : ℝ) + 1) * (Real.pi / 2)| ≤ |Real.cos x| := by
  set k₀ : ℤ := ⌊x / Real.pi⌋
  set u : ℝ := x - (2 * (k₀ : ℝ) + 1) * (Real.pi / 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlo : (k₀ : ℝ) ≤ x / Real.pi := Int.floor_le (x / Real.pi)
  have hhi : x / Real.pi < (k₀ : ℝ) + 1 := Int.lt_floor_add_one (x / Real.pi)
  have hlo' : (k₀ : ℝ) * Real.pi ≤ x := (le_div_iff₀ hpi).mp hlo
  have hhi' : x < ((k₀ : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).mp hhi
  have hu_abs : |u| ≤ Real.pi / 2 := by
    rw [abs_le]
    constructor <;> dsimp [u] <;> linarith
  have hx : x = (u + Real.pi / 2) + (k₀ : ℝ) * Real.pi := by
    dsimp [u]
    ring
  have hcos_eq : |Real.cos x| = Real.sin |u| := by
    rw [hx, abs_cos_add_int_mul_pi, Real.cos_add_pi_div_two, abs_neg]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith [hu_abs, abs_of_nonneg hu]))]
    · rw [abs_of_nonpos hu, Real.sin_neg]
      have hpos : 0 ≤ Real.sin (-u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hu_abs, abs_of_nonpos hu])
      have hle : Real.sin u ≤ 0 := by
        rw [Real.sin_neg] at hpos
        linarith
      exact abs_of_nonpos hle
  rw [hcos_eq]
  exact Real.mul_le_sin (abs_nonneg u) hu_abs

/-- Exponential Diophantine separation of `(n + 1) * (arctan(2π) / π)` from half-integers for even `n`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ k : ℤ,
    (2 / 3 : ℝ) ^ (n + 1) ≤
      |(n + 1 : ℝ) * (Real.arctan (2 * Real.pi) / Real.pi) - ((k : ℝ) + 1 / 2)|

/-- Exponential Diophantine separation of `(n + 1) * (arctan(2π) / π)` from half-integers for odd `n`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, Odd n → ∀ k : ℤ,
    (2 / 3 : ℝ) ^ (n + 1) ≤
      |(n + 1 : ℝ) * (Real.arctan (2 * Real.pi) / Real.pi) - ((k : ℝ) + 1 / 2)|

theorem main : H1 → H2 → OMA.R_mse_5133875_R1.H2 := by
  rintro ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hsep : ∀ k : ℤ, (2 / 3 : ℝ) ^ (n + 1) ≤
      |(n + 1 : ℝ) * (Real.arctan (2 * Real.pi) / Real.pi) - ((k : ℝ) + 1 / 2)| := by
    rcases Nat.even_or_odd n with hev | hodd
    · exact hN₁ n (le_trans (le_max_left _ _) hn) hev
    · exact hN₂ n (le_trans (le_max_right _ _) hn) hodd
  have hr_pos : 0 < Real.sqrt (1 + 4 * Real.pi ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hbase : (4 / Real.sqrt (1 + 4 * Real.pi ^ 2)) ^ (n + 1) < (2 / 3 : ℝ) ^ (n + 1) :=
    pow_lt_pow_left₀ base_bound (by positivity) (Nat.succ_ne_zero n)
  set x : ℝ := (n + 1 : ℝ) * Real.arctan (2 * Real.pi)
  set k₀ : ℤ := ⌊x / Real.pi⌋
  have hcos_lb : (2 / Real.pi) * |x - (2 * (k₀ : ℝ) + 1) * (Real.pi / 2)| ≤ |Real.cos x| :=
    abs_cos_ge_two_div_pi x
  have hx_factor : x - (2 * (k₀ : ℝ) + 1) * (Real.pi / 2) =
      Real.pi * ((n + 1 : ℝ) * (Real.arctan (2 * Real.pi) / Real.pi) - ((k₀ : ℝ) + 1 / 2)) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    dsimp [x]
    field_simp
  have habs_eq : |x - (2 * (k₀ : ℝ) + 1) * (Real.pi / 2)| =
      Real.pi * |(n + 1 : ℝ) * (Real.arctan (2 * Real.pi) / Real.pi) - ((k₀ : ℝ) + 1 / 2)| := by
    rw [hx_factor, abs_mul, abs_of_pos Real.pi_pos]
  have hcos_gt : (2 / 3 : ℝ) ^ (n + 1) ≤ |Real.cos x| := by
    have h1 : (2 / Real.pi) * (Real.pi * (2 / 3 : ℝ) ^ (n + 1)) ≤ |Real.cos x| := by
      calc
        (2 / Real.pi) * (Real.pi * (2 / 3 : ℝ) ^ (n + 1))
            ≤ (2 / Real.pi) * (Real.pi * |(n + 1 : ℝ) * (Real.arctan (2 * Real.pi) / Real.pi) - ((k₀ : ℝ) + 1 / 2)|) := by
              have hpi2 : 0 ≤ (2 / Real.pi) * Real.pi := by positivity
              have := mul_le_mul_of_nonneg_left (hsep k₀) hpi2
              linarith
        _ = (2 / Real.pi) * |x - (2 * (k₀ : ℝ) + 1) * (Real.pi / 2)| := by rw [habs_eq]
        _ ≤ |Real.cos x| := hcos_lb
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h2 : (2 / Real.pi) * (Real.pi * (2 / 3 : ℝ) ^ (n + 1)) = 2 * (2 / 3 : ℝ) ^ (n + 1) := by
      field_simp
    have hpos : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (n + 1) := by positivity
    linarith
  have hcos_strict : (4 / Real.sqrt (1 + 4 * Real.pi ^ 2)) ^ (n + 1) < |Real.cos x| :=
    lt_of_lt_of_le hbase hcos_gt
  rw [div_pow] at hcos_strict
  have hrpow_pos : 0 < (Real.sqrt (1 + 4 * Real.pi ^ 2)) ^ (n + 1) := pow_pos hr_pos _
  have h4 : (4 : ℝ) ^ (n + 1) < (Real.sqrt (1 + 4 * Real.pi ^ 2)) ^ (n + 1) * |Real.cos x| := by
    have := (div_lt_iff₀ hrpow_pos).mp hcos_strict
    linarith
  rw [P_eq_polar, abs_mul, abs_of_pos hrpow_pos]
  exact h4

end OMA.R_mse_5133875_R1_H2_R1
