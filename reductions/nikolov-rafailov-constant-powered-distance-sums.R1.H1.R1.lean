import OMAReductions.R_nikolov_rafailov_constant_powered_distance_sums_R1
import Mathlib

-- Reduction nikolov-rafailov-constant-powered-distance-sums.R1.H1.R1
-- Credit: @sbkoth
--
-- Following arXiv:2612.15239 (Sections 2, 3.1, and 7), this reduction proves in full:
--   1. Normalization of the testing circle to the unit circle (c = 0, ρ = 1).
--   2. Proposition 2.1 (Fourier characterization): constancy of ∑_{w ∈ W} ‖z - w‖^(2n-2) on the
--      unit circle implies ∑_{w ∈ W} w^k p_k(‖w‖^2) = 0 for every 1 ≤ k < n, where
--      p_k(x) = ∑_{j=0}^{n-1-k} C(n-1, j) C(n-1, j+k) x^j > 0.
--   3. Proposition 3.1 (Equal-radius classification via the Fejér kernel): if all n points of W
--      lie on a single positive circle ‖w‖ = r and satisfy the Fourier equations, then W is a
--      regular n-gon centered at 0.
--
-- What remains (for 4 ≤ n ≤ 606) is showing that the Fourier equations force equal positive radii:
--   H1: the case where all points lie in the closed unit disk (‖w‖ ≤ 1), proved for all n ≥ 3
--       in Section 7 of arXiv:2612.15239.
--   H2: the case where some point lies strictly outside the unit disk (1 < ‖w‖), proved for
--       3 ≤ n ≤ 606 in Sections 3–5 of arXiv:2612.15239.

namespace OMA.R_nikolov_rafailov_constant_powered_distance_sums_R1_H1_R1

open OMA.S_nikolov_rafailov_constant_powered_distance_sums
open ComplexConjugate Polynomial Finset

/-- The radial weight polynomial `p_k(x) = ∑_{j=0}^{n-1-k} C(n-1, j) C(n-1, j+k) x^j`. -/
private def radPoly (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n - k),
    ((Nat.choose (n - 1) j * Nat.choose (n - 1) (j + k) : ℕ) : ℝ) * x ^ j

/-- For `1 ≤ k < n` and `x ≥ 0`, the radial weight `radPoly n k x` is strictly positive. -/
private lemma radPoly_pos {n k : ℕ} (hk : k < n) {x : ℝ} (hx : 0 ≤ x) : 0 < radPoly n k x := by
  unfold radPoly
  have hmem : 0 ∈ range (n - k) := mem_range.mpr (by omega)
  have hnn : ∀ j ∈ range (n - k),
      0 ≤ ((Nat.choose (n - 1) j * Nat.choose (n - 1) (j + k) : ℕ) : ℝ) * x ^ j := by
    intro j _; positivity
  have h0 : 0 < ((Nat.choose (n - 1) 0 * Nat.choose (n - 1) (0 + k) : ℕ) : ℝ) * x ^ 0 := by
    have hc : 0 < Nat.choose (n - 1) k := Nat.choose_pos (by omega)
    simpa using (Nat.cast_pos.mpr hc : (0 : ℝ) < (Nat.choose (n - 1) k : ℝ))
  exact lt_of_lt_of_le h0 (single_le_sum hnn hmem)

/-! ## Step 1: Fourier characterization (arXiv:2612.15239, Proposition 2.1) -/

private lemma norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  have := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq] at this
  exact this.symm

private lemma unit_mul_term {z w : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    z ^ (n - 1) * ((‖z - w‖ ^ (2 * n - 2) : ℝ) : ℂ) =
      (z - w) ^ (n - 1) * (1 - conj w * z) ^ (n - 1) := by
  have hzc : z * conj z = 1 := by
    have := norm_sq_eq_mul_conj z
    rw [hz] at this
    simpa using this.symm
  have h2n : 2 * n - 2 = 2 * (n - 1) := by omega
  rw [h2n, pow_mul, Complex.ofReal_pow, norm_sq_eq_mul_conj (z - w), ← mul_pow]
  have hinner : z * ((z - w) * conj (z - w)) = (z - w) * (1 - conj w * z) := by
    rw [map_sub]
    linear_combination (z - w) * hzc
  rw [hinner, mul_pow]

private noncomputable def fourierPoly (n : ℕ) (W : Finset ℂ) (C : ℝ) : ℂ[X] :=
  (∑ w ∈ W, (X - Polynomial.C w) ^ (n - 1) * (1 - Polynomial.C (conj w) * X) ^ (n - 1)) -
    Polynomial.C (C : ℂ) * X ^ (n - 1)

private lemma fourierPoly_eval_unit {n : ℕ} {W : Finset ℂ} {C : ℝ}
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2) = C)
    {z : ℂ} (hz : ‖z‖ = 1) : (fourierPoly n W C).eval z = 0 := by
  unfold fourierPoly
  simp only [eval_sub, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  have hsum : ∑ w ∈ W, (z - w) ^ (n - 1) * (1 - conj w * z) ^ (n - 1) =
      z ^ (n - 1) * ∑ w ∈ W, ((‖z - w‖ ^ (2 * n - 2) : ℝ) : ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun w _ => (unit_mul_term hz n).symm
  rw [hsum]
  have hCr : ∑ w ∈ W, ((‖z - w‖ ^ (2 * n - 2) : ℝ) : ℂ) = (C : ℂ) := by
    exact_mod_cast hC z hz
  rw [hCr]
  ring

private lemma fourierPoly_eq_zero {n : ℕ} {W : Finset ℂ} {C : ℝ}
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2) = C) :
    fourierPoly n W C = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
  have hinj : Function.Injective (fun m : ℕ => Complex.exp (((Real.pi / ((m : ℝ) + 2)) : ℝ) * Complex.I)) := by
    intro a b hab
    have hre := congrArg Complex.re hab
    simp only [Complex.exp_ofReal_mul_I_re] at hre
    have ha0 : 0 ≤ Real.pi / ((a : ℝ) + 2) := by positivity
    have hb0 : 0 ≤ Real.pi / ((b : ℝ) + 2) := by positivity
    have ha1 : Real.pi / ((a : ℝ) + 2) ≤ Real.pi := by
      have : (1 : ℝ) ≤ (a : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) a]
      exact div_le_self Real.pi_pos.le this
    have hb1 : Real.pi / ((b : ℝ) + 2) ≤ Real.pi := by
      have : (1 : ℝ) ≤ (b : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) b]
      exact div_le_self Real.pi_pos.le this
    have heq := Real.strictAntiOn_cos.injOn ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ hre
    have ha2 : (a : ℝ) + 2 ≠ 0 := by positivity
    have hb2 : (b : ℝ) + 2 ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hcast : (a : ℝ) = (b : ℝ) := by
      field_simp [ha2, hb2] at heq
      nlinarith [Real.pi_pos]
    exact_mod_cast hcast
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro z ⟨m, rfl⟩
  change (fourierPoly n W C).eval _ = 0
  refine fourierPoly_eval_unit hC ?_
  exact Complex.norm_exp_ofReal_mul_I _

private lemma coeff_term_eq (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (w : ℂ) :
    ((X - Polynomial.C w) ^ (n - 1) * (1 - Polynomial.C (conj w) * X) ^ (n - 1)).coeff (n - 1 - k) =
      (-1 : ℂ) ^ k * (w ^ k * (radPoly n k (‖w‖ ^ 2) : ℂ)) := by
  have h1 : (X - Polynomial.C w) ^ (n - 1) =
      ∑ a ∈ range n, Polynomial.C ((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) * X ^ a := by
    rw [sub_eq_add_neg, add_pow]
    have hlen : n - 1 + 1 = n := by omega
    rw [hlen]
    refine sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_neg, map_natCast]
    ring
  have h2 : (1 - Polynomial.C (conj w) * X) ^ (n - 1) =
      ∑ b ∈ range n, Polynomial.C ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ)) * X ^ b := by
    have hsub : (1 : ℂ[X]) - Polynomial.C (conj w) * X = Polynomial.C (-conj w) * X + 1 := by
      simp [map_neg]; ring
    rw [hsub, add_pow]
    have hlen : n - 1 + 1 = n := by omega
    rw [hlen]
    refine sum_congr rfl fun b _ => ?_
    simp only [one_pow, mul_one, mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [h1, h2, sum_mul_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ a b : ℕ,
      (Polynomial.C ((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) * X ^ a *
        (Polynomial.C ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ)) * X ^ b)).coeff (n - 1 - k) =
        if a + b = n - 1 - k then
          ((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) *
          ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ))
        else 0 := by
    intro a b
    have heq : Polynomial.C ((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) * X ^ a *
        (Polynomial.C ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ)) * X ^ b) =
        Polynomial.C (((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) *
          ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ))) * X ^ (a + b) := by
      simp only [map_mul, pow_add]; ring
    rw [heq, coeff_C_mul_X_pow]
    by_cases h : n - 1 - k = a + b
    · simp [h]
    · have h' : a + b ≠ n - 1 - k := Ne.symm h
      simp [h, h']
  simp_rw [hterm]
  have hcollapse : ∑ a ∈ range n, ∑ b ∈ range n,
      (if a + b = n - 1 - k then
        ((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) *
        ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ))
      else 0) =
      ∑ b ∈ range (n - k),
        ((-w) ^ (b + k) * (Nat.choose (n - 1) (n - 1 - k - b) : ℂ)) *
        ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ)) := by
    rw [sum_comm]
    have hsub : range (n - k) ⊆ range n := range_mono (by omega)
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun b hb => ?_
      have hblt : b < n - k := mem_range.mp hb
      have hamem : n - 1 - k - b ∈ range n := mem_range.mpr (by omega)
      rw [sum_eq_single (n - 1 - k - b)]
      · have hsum_ab : n - 1 - k - b + b = n - 1 - k := by omega
        have hsub_a : n - 1 - (n - 1 - k - b) = b + k := by omega
        simp [hsum_ab, hsub_a]
      · intro a _ hne
        have : a + b ≠ n - 1 - k := by omega
        simp [this]
      · intro hnot; exact absurd hamem hnot
    · intro b _ hbnot
      have hbge : n - k ≤ b := by
        simp only [mem_range, not_lt] at hbnot; exact hbnot
      refine sum_eq_zero fun a _ => ?_
      have : a + b ≠ n - 1 - k := by omega
      simp [this]
  rw [hcollapse]
  unfold radPoly
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hblt : b < n - k := mem_range.mp hb
  have hch : Nat.choose (n - 1) (n - 1 - k - b) = Nat.choose (n - 1) (b + k) := by
    have := Nat.choose_symm (show b + k ≤ n - 1 by omega)
    have hsub : n - 1 - (b + k) = n - 1 - k - b := by omega
    rw [hsub] at this
    exact this
  rw [hch, ← Complex.ofReal_pow, norm_sq_eq_mul_conj w]
  have hsign : (-w) ^ (b + k) * (-conj w) ^ b = (-1 : ℂ) ^ k * w ^ k * (w * conj w) ^ b := by
    rw [pow_add]
    have : (-w) ^ b * (-conj w) ^ b = (w * conj w) ^ b := by
      rw [← mul_pow]; congr 1; ring
    calc (-w) ^ b * (-w) ^ k * (-conj w) ^ b
        = (-w) ^ k * ((-w) ^ b * (-conj w) ^ b) := by ring
      _ = ((-1 : ℂ) * w) ^ k * (w * conj w) ^ b := by rw [this]; congr 2; ring
      _ = (-1 : ℂ) ^ k * w ^ k * (w * conj w) ^ b := by rw [mul_pow]
  push_cast
  calc (-w) ^ (b + k) * (Nat.choose (n - 1) (b + k) : ℂ) * ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ))
      = ((-w) ^ (b + k) * (-conj w) ^ b) * ((Nat.choose (n - 1) b : ℂ) * (Nat.choose (n - 1) (b + k) : ℂ)) := by ring
    _ = (-1 : ℂ) ^ k * w ^ k * (w * conj w) ^ b * ((Nat.choose (n - 1) b : ℂ) * (Nat.choose (n - 1) (b + k) : ℂ)) := by rw [hsign]
    _ = (-1 : ℂ) ^ k * (w ^ k * ((Nat.choose (n - 1) b : ℂ) * (Nat.choose (n - 1) (b + k) : ℂ) * (w * conj w) ^ b)) := by ring

/-- Proposition 2.1: constancy on the unit circle implies the `n - 1` Fourier equations. -/
private theorem fourier_of_const_on_unit_circle {n : ℕ} {W : Finset ℂ} {C : ℝ}
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2) = C)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∑ w ∈ W, w ^ k * (radPoly n k (‖w‖ ^ 2) : ℂ) = 0 := by
  have hzero := congrArg (fun p : ℂ[X] => p.coeff (n - 1 - k)) (fourierPoly_eq_zero hC)
  simp only [fourierPoly, coeff_sub, coeff_zero, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow] at hzero
  have hne : n - 1 - k ≠ n - 1 := by omega
  simp only [hne, ite_false, sub_zero] at hzero
  have hsum : ∑ w ∈ W, (-1 : ℂ) ^ k * (w ^ k * (radPoly n k (‖w‖ ^ 2) : ℂ)) = 0 := by
    simpa [coeff_term_eq n k hk1 hkn] using hzero
  rw [← mul_sum] at hsum
  have hunit : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact (mul_eq_zero.mp hsum).resolve_left hunit

/-! ## Step 2: Equal-radius classification via the Fejér kernel (Proposition 3.1) -/

private lemma fejer_sum_eq {n : ℕ} {W : Finset ℂ}
    (hcard : W.card = n) {w0 : ℂ}
    (hunit : ∀ w ∈ W, ‖w / w0‖ = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → k < n → ∑ w ∈ W, (w / w0) ^ k = 0) :
    ∑ w ∈ W, ((‖∑ ℓ ∈ range n, (w / w0) ^ ℓ‖ ^ 2 : ℝ) : ℂ) = ((n : ℂ) ^ 2) := by
  have hpair : ∀ w ∈ W, ((‖∑ ℓ ∈ range n, (w / w0) ^ ℓ‖ ^ 2 : ℝ) : ℂ) =
      ∑ ℓ ∈ range n, ∑ m ∈ range n, (w / w0) ^ ℓ * (conj (w / w0)) ^ m := by
    intro w _
    rw [norm_sq_eq_mul_conj, map_sum, sum_mul_sum]
    refine sum_congr rfl fun ℓ _ => sum_congr rfl fun m _ => ?_
    rw [map_pow]
  rw [sum_congr rfl hpair, sum_comm]
  have hdiag : ∀ ℓ m : ℕ, ℓ < n → m < n →
      ∑ w ∈ W, (w / w0) ^ ℓ * (conj (w / w0)) ^ m = if ℓ = m then (n : ℂ) else 0 := by
    intro ℓ m hℓ hm
    have hpow : ∀ w ∈ W, (w / w0) ^ ℓ * (conj (w / w0)) ^ m =
        if ℓ = m then 1
        else if m < ℓ then (w / w0) ^ (ℓ - m)
        else conj ((w / w0) ^ (m - ℓ)) := by
      intro w hw
      have huc : (w / w0) * conj (w / w0) = 1 := by
        have := norm_sq_eq_mul_conj (w / w0)
        rw [hunit w hw] at this
        simpa using this.symm
      by_cases heq : ℓ = m
      · subst heq
        simp only [ite_true]
        rw [← mul_pow, huc, one_pow]
      · simp only [heq, ite_false]
        by_cases hlt : m < ℓ
        · simp only [hlt, ite_true]
          conv_lhs => rw [show ℓ = (ℓ - m) + m by omega, pow_add]
          calc (w / w0) ^ (ℓ - m) * (w / w0) ^ m * conj (w / w0) ^ m
              = (w / w0) ^ (ℓ - m) * ((w / w0) * conj (w / w0)) ^ m := by rw [mul_pow]; ring
            _ = (w / w0) ^ (ℓ - m) := by rw [huc, one_pow, mul_one]
        · simp only [hlt, ite_false]
          have hlt' : ℓ < m := by omega
          conv_lhs => rw [show m = (m - ℓ) + ℓ by omega, pow_add]
          calc (w / w0) ^ ℓ * (conj (w / w0) ^ (m - ℓ) * conj (w / w0) ^ ℓ)
              = conj (w / w0) ^ (m - ℓ) * ((w / w0) * conj (w / w0)) ^ ℓ := by rw [mul_pow]; ring
            _ = conj ((w / w0) ^ (m - ℓ)) := by rw [huc, one_pow, mul_one, map_pow]
    rw [sum_congr rfl hpow]
    by_cases heq : ℓ = m
    · simp [heq, hcard]
    · simp only [heq, ite_false]
      by_cases hlt : m < ℓ
      · simp only [hlt, ite_true]
        exact hmom (ℓ - m) (by omega) (by omega)
      · simp only [hlt, ite_false]
        rw [← map_sum, hmom (m - ℓ) (by omega) (by omega), map_zero]
  calc ∑ ℓ ∈ range n, ∑ w ∈ W, ∑ m ∈ range n, (w / w0) ^ ℓ * (conj (w / w0)) ^ m
      = ∑ ℓ ∈ range n, ∑ m ∈ range n, ∑ w ∈ W, (w / w0) ^ ℓ * (conj (w / w0)) ^ m := by
        refine sum_congr rfl fun ℓ _ => sum_comm
    _ = ∑ ℓ ∈ range n, ∑ m ∈ range n, (if ℓ = m then (n : ℂ) else 0) := by
        refine sum_congr rfl fun ℓ hℓ => sum_congr rfl fun m hm =>
          hdiag ℓ m (mem_range.mp hℓ) (mem_range.mp hm)
    _ = ∑ ℓ ∈ range n, (n : ℂ) := by
        refine sum_congr rfl fun ℓ hℓ => by simp [hℓ]
    _ = (n : ℂ) ^ 2 := by simp [sq]

private lemma exists_exp_of_pow_eq_one {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : u ^ n = 1) :
    ∃ k ∈ range n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) = u := by
  have hne : u ≠ 0 := by intro h; rw [h, zero_pow (by omega)] at hu; exact zero_ne_one hu
  have harg := Complex.norm_mul_exp_arg_mul_I u
  have hnorm : ‖u‖ = 1 := by
    have hp : ‖u‖ ^ n = 1 := by rw [← norm_pow, hu, norm_one]
    nlinarith [norm_nonneg u, pow_eq_one_iff_of_nonneg (norm_nonneg u) (by omega : n ≠ 0) |>.mp hp]
  rw [hnorm, Complex.ofReal_one, one_mul] at harg
  have hexp1 : Complex.exp ((n : ℂ) * ((Complex.arg u : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, harg, hu]
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨m, hm⟩ := hexp1
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hθ : (Complex.arg u : ℂ) * Complex.I = 2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ) := by
    have : (n : ℂ) * ((Complex.arg u : ℂ) * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    rw [eq_div_iff hn0]
    linear_combination this
  let k : ℕ := (m % (n : ℤ)).toNat
  have hkm : (m % (n : ℤ)) = (k : ℤ) := by
    have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by exact_mod_cast (by omega : n ≠ 0))
    exact (Int.toNat_of_nonneg hnn).symm
  have hklt : k < n := by
    have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast (by omega : 0 < n))
    omega
  refine ⟨k, mem_range.mpr hklt, ?_⟩
  rw [← harg, hθ]
  have hdiv : (m : ℂ) = (k : ℂ) + ((m / (n : ℤ) : ℤ) : ℂ) * (n : ℂ) := by
    have hz : m = m % (n : ℤ) + (m / (n : ℤ)) * (n : ℤ) := by linarith [Int.emod_add_mul_ediv m (n : ℤ)]
    rw [hkm] at hz
    exact_mod_cast hz
  rw [hdiv]
  have hsplit : 2 * Real.pi * Complex.I * ((k : ℂ) + ((m / (n : ℤ) : ℤ) : ℂ) * (n : ℂ)) / (n : ℂ) =
      2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) + ((m / (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn0]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma regularPolygon_card_le (n : ℕ) (c a : ℂ) : (regularPolygon n c a).card ≤ n := by
  unfold regularPolygon
  exact (card_image_le).trans (by simp)

/-- Proposition 3.1: equal positive radii plus vanishing angular power sums force a regular
`n`-gon centered at `0`. -/
private theorem regularPolygon_of_equal_radius {n : ℕ} (hn : 1 ≤ n) {W : Finset ℂ}
    (hcard : W.card = n) {r : ℝ} (hr : 0 < r)
    (hrad : ∀ w ∈ W, ‖w‖ = r)
    (hmom : ∀ k : ℕ, 1 ≤ k → k < n → ∑ w ∈ W, w ^ k = 0) :
    ∃ a : ℂ, a ≠ 0 ∧ W = regularPolygon n 0 a := by
  have hne : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨w0, hw0⟩ := hne
  have hw0_ne : w0 ≠ 0 := by
    intro h; have := hrad w0 hw0; rw [h, norm_zero] at this; linarith
  have hunit : ∀ w ∈ W, ‖w / w0‖ = 1 := by
    intro w hw; rw [norm_div, hrad w hw, hrad w0 hw0, div_self hr.ne']
  have hmom' : ∀ k : ℕ, 1 ≤ k → k < n → ∑ w ∈ W, (w / w0) ^ k = 0 := by
    intro k hk1 hkn
    have hrew : ∑ w ∈ W, (w / w0) ^ k = (w0 ^ k)⁻¹ * ∑ w ∈ W, w ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ => by rw [div_pow, div_eq_inv_mul]
    rw [hrew, hmom k hk1 hkn, mul_zero]
  have hfejerC := fejer_sum_eq hcard hunit hmom'
  have hfejer : ∑ w ∈ W, ‖∑ ℓ ∈ range n, (w / w0) ^ ℓ‖ ^ 2 = (n : ℝ) ^ 2 := by
    exact_mod_cast hfejerC
  rw [← add_sum_erase _ _ hw0] at hfejer
  have hself : ‖∑ ℓ ∈ range n, (w0 / w0) ^ ℓ‖ ^ 2 = (n : ℝ) ^ 2 := by
    rw [div_self hw0_ne]; simp [sq]
  rw [hself] at hfejer
  have herase_zero : ∑ w ∈ W.erase w0, ‖∑ ℓ ∈ range n, (w / w0) ^ ℓ‖ ^ 2 = 0 := by linarith
  have hpow1 : ∀ w ∈ W, (w / w0) ^ n = 1 := by
    intro w hw
    by_cases hww0 : w = w0
    · rw [hww0, div_self hw0_ne, one_pow]
    · have hmem : w ∈ W.erase w0 := mem_erase.mpr ⟨hww0, hw⟩
      have hterm0 : ‖∑ ℓ ∈ range n, (w / w0) ^ ℓ‖ ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp herase_zero w hmem
      have hgsum : ∑ ℓ ∈ range n, (w / w0) ^ ℓ = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      have hgm := geom_sum_mul (w / w0) n
      rw [hgsum, zero_mul] at hgm
      exact sub_eq_zero.mp hgm.symm
  have hsub : W ⊆ regularPolygon n 0 w0 := by
    intro w hw
    obtain ⟨k, hk, hexp⟩ := exists_exp_of_pow_eq_one hn (hpow1 w hw)
    unfold regularPolygon
    refine mem_image.mpr ⟨k, hk, ?_⟩
    rw [zero_add, hexp, mul_div_cancel₀ _ hw0_ne]
  refine ⟨w0, hw0_ne, eq_of_subset_of_card_le hsub ?_⟩
  exact (regularPolygon_card_le n 0 w0).trans hcard.symm.le

/-! ## Step 3: Normalization and assembly of `main` -/

/-- H1: for `4 ≤ n ≤ 606`, Fourier solutions inside the closed unit disk have a common
positive radius (arXiv:2612.15239, Section 7). -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 606 → ∀ W : Finset ℂ, W.card = n →
    (∀ w ∈ W, ‖w‖ ≤ 1) →
    (∀ k : ℕ, 1 ≤ k → k < n → ∑ w ∈ W, w ^ k * ((∑ j ∈ Finset.range (n - k), ((Nat.choose (n - 1) j * Nat.choose (n - 1) (j + k) : ℕ) : ℝ) * (‖w‖ ^ 2) ^ j : ℝ) : ℂ) = 0) →
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ W, ‖w‖ = r

/-- H2: for `4 ≤ n ≤ 606`, Fourier solutions with at least one point outside the closed unit
disk have a common positive radius (arXiv:2612.15239, Sections 3–5). -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 606 → ∀ W : Finset ℂ, W.card = n →
    (∃ w ∈ W, 1 < ‖w‖) →
    (∀ k : ℕ, 1 ≤ k → k < n → ∑ w ∈ W, w ^ k * ((∑ j ∈ Finset.range (n - k), ((Nat.choose (n - 1) j * Nat.choose (n - 1) (j + k) : ℕ) : ℝ) * (‖w‖ ^ 2) ^ j : ℝ) : ℂ) = 0) →
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ W, ‖w‖ = r
theorem main : H1 → H2 → OMA.R_nikolov_rafailov_constant_powered_distance_sums_R1.H1 := by
  intro h1 h2 n hn4 hn606 W hcard c ρ hρ ⟨C, hC⟩
  let φ : ℂ → ℂ := fun w => (w - c) / (ρ : ℂ)
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have : x - c = y - c := (div_left_inj' hρC).mp hxy
    exact sub_left_inj.mp this
  let W' : Finset ℂ := W.image φ
  have hcard' : W'.card = n := (card_image_of_injective W hφ_inj).trans hcard
  have hconst' : ∀ z : ℂ, ‖z‖ = 1 → ∑ u ∈ W', ‖z - u‖ ^ (2 * n - 2) = C / ρ ^ (2 * n - 2) := by
    intro z hz
    rw [sum_image (fun x _ y _ hxy => hφ_inj hxy)]
    have hzc : ‖c + (ρ : ℂ) * z - c‖ = ρ := by
      have : c + (ρ : ℂ) * z - c = (ρ : ℂ) * z := by ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, hz, mul_one]
    have hsum_orig := hC (c + (ρ : ℂ) * z) hzc
    have hterm : ∀ w ∈ W, ‖z - φ w‖ ^ (2 * n - 2) = ‖c + (ρ : ℂ) * z - w‖ ^ (2 * n - 2) / ρ ^ (2 * n - 2) := by
      intro w _
      have heq : z - φ w = (c + (ρ : ℂ) * z - w) / (ρ : ℂ) := by
        dsimp [φ]; field_simp [hρC]; ring
      rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_pow]
    rw [sum_congr rfl hterm, ← sum_div, hsum_orig]
  have hf : ∀ k : ℕ, 1 ≤ k → k < n → ∑ u ∈ W', u ^ k * (radPoly n k (‖u‖ ^ 2) : ℂ) = 0 :=
    fun k hk1 hkn => fourier_of_const_on_unit_circle hconst' hk1 hkn
  obtain ⟨r, hr, hrad⟩ : ∃ r : ℝ, 0 < r ∧ ∀ u ∈ W', ‖u‖ = r := by
    by_cases hdisk : ∀ u ∈ W', ‖u‖ ≤ 1
    · exact h1 n hn4 hn606 W' hcard' hdisk hf
    · push Not at hdisk
      exact h2 n hn4 hn606 W' hcard' hdisk hf
  have hmom : ∀ k : ℕ, 1 ≤ k → k < n → ∑ u ∈ W', u ^ k = 0 := by
    intro k hk1 hkn
    have hfk := hf k hk1 hkn
    have hrew : ∑ u ∈ W', u ^ k * (radPoly n k (‖u‖ ^ 2) : ℂ) =
        (radPoly n k (r ^ 2) : ℂ) * ∑ u ∈ W', u ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun u hu => by rw [hrad u hu]; ring
    rw [hrew] at hfk
    have hpos : (radPoly n k (r ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (radPoly_pos hkn (sq_nonneg r)).ne'
    exact (mul_eq_zero.mp hfk).resolve_left hpos
  obtain ⟨a', ha', hpoly⟩ := regularPolygon_of_equal_radius (by omega) hcard' hr hrad hmom
  refine ⟨(ρ : ℂ) * a', mul_ne_zero hρC ha', ?_⟩
  ext w
  constructor
  · intro hw
    have hmem : φ w ∈ regularPolygon n 0 a' := hpoly ▸ mem_image_of_mem φ hw
    unfold regularPolygon at hmem ⊢
    obtain ⟨k, hk, heq⟩ := mem_image.mp hmem
    refine mem_image.mpr ⟨k, hk, ?_⟩
    rw [zero_add] at heq
    have : w - c = (ρ : ℂ) * (a' * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) := by
      dsimp [φ] at heq
      rw [mul_comm]
      exact (div_eq_iff hρC).mp heq.symm
    linear_combination -this
  · intro hw
    unfold regularPolygon at hw
    obtain ⟨k, hk, heq⟩ := mem_image.mp hw
    have hmem : φ w ∈ W' := by
      rw [hpoly]; unfold regularPolygon
      refine mem_image.mpr ⟨k, hk, ?_⟩
      rw [zero_add]
      dsimp [φ]; rw [← heq]; field_simp [hρC]; ring
    obtain ⟨w1, hw1, hφeq⟩ := mem_image.mp hmem
    rwa [hφ_inj hφeq] at hw1

end OMA.R_nikolov_rafailov_constant_powered_distance_sums_R1_H1_R1
