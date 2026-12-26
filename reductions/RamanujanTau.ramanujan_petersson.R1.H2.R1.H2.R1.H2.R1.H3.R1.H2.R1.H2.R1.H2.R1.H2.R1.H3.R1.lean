import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @bigdegenenergy

/-!
Rankin-Euler-product and Chebyshev reduction for the squarefree odd symmetric-power
mean-square bound `H3` of `ModularForm.discriminant`.

For every prime `p` and `m >= 2`, the Satake roots `alpha_p`, `beta_p` satisfy
`alpha_p + beta_p = t_p` and `alpha_p * beta_p = p ^ 11` unconditionally, where
`t_p = ((qExpansion 1 ModularForm.discriminant).coeff p).re`. By the Chebyshev recurrence
`S_{d+2} = t_p * S_{d+1} - p ^ 11 * S_d`, we obtain the unconditional bound
`‖S_{2m-1}(p)‖ ^ 2 <= 4 ^ (2m - 1) * (p ^ (22m - 11) + t_p ^ (4m - 2))`.

Multiplying over prime factors of squarefree `s <= N`, applying Rankin's trick with
exponent `1 + eps`, expanding the squarefree Euler product via `Finset.prod_one_add` and
`Real.prod_one_add_le_exp_sum`, and converting prime-moment bounds into prime Dirichlet
series via dyadic blocks reduces `H3` to two clean hypotheses:
* `H1`: identification of the real parts of prime q-expansion coefficients of
  `ModularForm.discriminant` with `RamanujanTau.τ`.
* `H2`: even prime-moment growth bounds for `RamanujanTau.τ`.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Complex

/-- Real parts of the prime q-expansion coefficients of `ModularForm.discriminant`
equal the integer Ramanujan tau function `RamanujanTau.τ`. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re =
      (RamanujanTau.τ p : ℝ)

/-- Even prime-moment growth bounds for `RamanujanTau.τ`: for every `m >= 2` and `eps > 0`,
`sum_{p <= N} tau(p) ^ (4m - 2) <= A * N ^ (22m - 10 + eps)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ A : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) ≤
        A * (N : ℝ) ^ (22 * (m : ℝ) - 10 + ε)

section

private noncomputable def satakeAlpha (p : ℕ) : ℂ :=
  let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩

private noncomputable def satakeBeta (p : ℕ) : ℂ :=
  let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩

private lemma satake_add (p : ℕ) :
    satakeAlpha p + satakeBeta p =
      ((((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re : ℝ) : ℂ) := by
  dsimp [satakeAlpha, satakeBeta]
  set t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  set P : ℝ := (p : ℝ) ^ 11
  split_ifs with h
  · apply Complex.ext
    · simp
      ring
    · simp
  · apply Complex.ext
    · simp
    · simp
      ring

private lemma satake_mul (p : ℕ) :
    satakeAlpha p * satakeBeta p = ((((p : ℝ) ^ 11 : ℝ) : ℂ)) := by
  dsimp [satakeAlpha, satakeBeta]
  set t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  set P : ℝ := (p : ℝ) ^ 11
  split_ifs with h
  · have hnn : 0 ≤ t ^ 2 - 4 * P := by linarith
    have hsq : Real.sqrt (t ^ 2 - 4 * P) ^ 2 = t ^ 2 - 4 * P := Real.sq_sqrt hnn
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith
    · simp
  · have hnn : 0 ≤ 4 * P - t ^ 2 := by linarith
    have hsq : Real.sqrt (4 * P - t ^ 2) ^ 2 = 4 * P - t ^ 2 := Real.sq_sqrt hnn
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re]
      nlinarith
    · simp only [Complex.mul_im, Complex.ofReal_im]
      ring

private lemma symSum_recurrence (α β : ℂ) (d : ℕ) :
    ∑ j ∈ Finset.range (d + 3), α ^ j * β ^ (d + 2 - j) =
      (α + β) * (∑ j ∈ Finset.range (d + 2), α ^ j * β ^ (d + 1 - j)) -
      (α * β) * (∑ j ∈ Finset.range (d + 1), α ^ j * β ^ (d - j)) := by
  have h1 : ∑ j ∈ Finset.range (d + 3), α ^ j * β ^ (d + 2 - j) =
      (∑ j ∈ Finset.range (d + 2), α ^ j * β ^ (d + 2 - j)) + α ^ (d + 2) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  have h2 : ∑ j ∈ Finset.range (d + 2), α ^ j * β ^ (d + 2 - j) =
      β * ∑ j ∈ Finset.range (d + 2), α ^ j * β ^ (d + 1 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : d + 2 - j = (d + 1 - j) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  have h3 : α * ∑ j ∈ Finset.range (d + 2), α ^ j * β ^ (d + 1 - j) =
      α * β * (∑ j ∈ Finset.range (d + 1), α ^ j * β ^ (d - j)) + α ^ (d + 2) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : d + 1 - j = (d - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · ring
  rw [h1, h2, add_mul]
  linear_combination -h3

private lemma symSum_norm_le {α β : ℂ} {t P : ℝ} (hP : 0 ≤ P)
    (hadd : α + β = (t : ℂ)) (hmul : α * β = (P : ℂ)) :
    ∀ d : ℕ, ‖∑ j ∈ Finset.range (d + 1), α ^ j * β ^ (d - j)‖ ≤
      (2 : ℝ) ^ d * (max |t| (Real.sqrt P)) ^ d := by
  set M : ℝ := max |t| (Real.sqrt P)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg t) (le_max_left _ _)
  have ht_le : |t| ≤ M := le_max_left _ _
  have hP_le : P ≤ M ^ 2 := by
    have hs : Real.sqrt P ≤ M := le_max_right _ _
    have hsq : Real.sqrt P ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg P) hs 2
    rwa [Real.sq_sqrt hP] at hsq
  have hpair : ∀ d : ℕ,
      ‖∑ j ∈ Finset.range (d + 1), α ^ j * β ^ (d - j)‖ ≤ (2 : ℝ) ^ d * M ^ d ∧
      ‖∑ j ∈ Finset.range (d + 2), α ^ j * β ^ (d + 1 - j)‖ ≤
        (2 : ℝ) ^ (d + 1) * M ^ (d + 1) := by
    intro d
    induction d with
    | zero =>
      constructor
      · simp
      · have hsum1 : ∑ j ∈ Finset.range 2, α ^ j * β ^ (1 - j) = (t : ℂ) := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp [← hadd, add_comm]
        rw [hsum1, Complex.norm_real, Real.norm_eq_abs, pow_one, pow_one]
        linarith
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [symSum_recurrence α β k, hadd, hmul]
      have htri :
          ‖(t : ℂ) * (∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j)) -
            (P : ℂ) * (∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j))‖ ≤
          |t| * ‖∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j)‖ +
          P * ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖ := by
        calc ‖(t : ℂ) * (∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j)) -
                (P : ℂ) * (∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j))‖
            ≤ ‖(t : ℂ) * (∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j))‖ +
              ‖(P : ℂ) * (∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j))‖ :=
              norm_sub_le _ _
          _ = |t| * ‖∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j)‖ +
              P * ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP]
      have hterm1 : |t| * ‖∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j)‖ ≤
          M * ((2 : ℝ) ^ (k + 1) * M ^ (k + 1)) :=
        mul_le_mul ht_le ih.2 (norm_nonneg _) hM_nn
      have hterm2 : P * ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖ ≤
          M ^ 2 * ((2 : ℝ) ^ k * M ^ k) :=
        mul_le_mul hP_le ih.1 (norm_nonneg _) (sq_nonneg M)
      have hpos : 0 ≤ (2 : ℝ) ^ k * M ^ (k + 2) := by positivity
      have halg : M * ((2 : ℝ) ^ (k + 1) * M ^ (k + 1)) + M ^ 2 * ((2 : ℝ) ^ k * M ^ k) =
          3 * ((2 : ℝ) ^ k * M ^ (k + 2)) := by ring
      have hrhs : (2 : ℝ) ^ (k + 2) * M ^ (k + 2) = 4 * ((2 : ℝ) ^ k * M ^ (k + 2)) := by ring
      linarith
  exact fun d => (hpair d).1

private lemma symSum_norm_sq_le (m p : ℕ) (hm : 2 ≤ m) (hp : 1 ≤ p) :
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    ‖∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖ ^ 2 ≤
      (p : ℝ) ^ (22 * m - 11) *
        ((4 : ℝ) ^ (2 * m - 1) * (1 + t ^ (4 * m - 2) / (p : ℝ) ^ (22 * m - 11))) := by
  intro t
  set d : ℕ := 2 * m - 1
  have hd_succ : d + 1 = 2 * m := by dsimp [d]; omega
  set P : ℝ := (p : ℝ) ^ 11
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : 0 < P := pow_pos hp_pos 11
  have hnorm := symSum_norm_le hP_pos.le (satake_add p) (satake_mul p) d
  rw [hd_succ] at hnorm
  set M : ℝ := max |t| (Real.sqrt P)
  have hsq :
      ‖∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖ ^ 2 ≤
        (4 : ℝ) ^ d * (M ^ 2) ^ d := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : ((2 : ℝ) ^ d * M ^ d) ^ 2 = (4 : ℝ) ^ d * (M ^ 2) ^ d := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2, pow_mul, pow_mul,
        show (2 : ℝ) ^ 2 = (4 : ℝ) by norm_num]
    linarith
  have hM2d : (M ^ 2) ^ d ≤ P ^ d + t ^ (2 * d) := by
    have hP_pow_nn : 0 ≤ P ^ d := pow_nonneg hP_pos.le d
    have ht_pow_nn : 0 ≤ t ^ (2 * d) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg t) d
    rcases le_total |t| (Real.sqrt P) with hle | hle
    · have hM_eq : M = Real.sqrt P := max_eq_right hle
      rw [hM_eq, Real.sq_sqrt hP_pos.le]
      linarith
    · have hM_eq : M = |t| := max_eq_left hle
      rw [hM_eq, sq_abs, ← pow_mul]
      linarith
  have hPd : P ^ d = (p : ℝ) ^ (22 * m - 11) := by
    dsimp [P, d]
    rw [← pow_mul]
    congr 1
    omega
  have h2d : 2 * d = 4 * m - 2 := by dsimp [d]; omega
  have hstep :
      ‖∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖ ^ 2 ≤
        (4 : ℝ) ^ (2 * m - 1) * ((p : ℝ) ^ (22 * m - 11) + t ^ (4 * m - 2)) := by
    have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ d := by positivity
    calc ‖∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖ ^ 2
        ≤ (4 : ℝ) ^ d * (M ^ 2) ^ d := hsq
      _ ≤ (4 : ℝ) ^ d * (P ^ d + t ^ (2 * d)) := mul_le_mul_of_nonneg_left hM2d h4nn
      _ = (4 : ℝ) ^ (2 * m - 1) * ((p : ℝ) ^ (22 * m - 11) + t ^ (4 * m - 2)) := by
          rw [hPd, h2d]
  have hPne : (p : ℝ) ^ (22 * m - 11) ≠ 0 := pow_ne_zero _ hp_pos.ne'
  have hfactor :
      (p : ℝ) ^ (22 * m - 11) *
        ((4 : ℝ) ^ (2 * m - 1) * (1 + t ^ (4 * m - 2) / (p : ℝ) ^ (22 * m - 11))) =
      (4 : ℝ) ^ (2 * m - 1) * ((p : ℝ) ^ (22 * m - 11) + t ^ (4 * m - 2)) := by
    field_simp [hPne]
  linarith

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow ha_nn hs_nn, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma exists_dyadic_block (p : ℕ) (hp : 1 ≤ p) :
    ∃ j : ℕ, j ≤ p ∧ 2 ^ j ≤ p ∧ p < 2 ^ (j + 1) := by
  induction p with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · exact ⟨0, by omega, by norm_num, by norm_num⟩
    · obtain ⟨j, hj_le, hj1, hj2⟩ := ih (by omega)
      by_cases hlt : k' + 2 < 2 ^ (j + 1)
      · exact ⟨j, by omega, by omega, hlt⟩
      · refine ⟨j + 1, by omega, by omega, ?_⟩
        have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
        omega

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := by
  have hmul : (1 - r) * ∑ j ∈ Finset.range n, r ^ j = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpos : 0 < 1 - r := by linarith
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hle : (1 - r) * ∑ j ∈ Finset.range n, r ^ j ≤ 1 := by linarith
  calc ∑ j ∈ Finset.range n, r ^ j
      = (1 - r)⁻¹ * ((1 - r) * ∑ j ∈ Finset.range n, r ^ j) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (1 - r)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    _ = (1 - r)⁻¹ := mul_one _

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (t a \ s.biUnion t) (s.biUnion t) := Finset.sdiff_disjoint
    have hunion : t a ∪ s.biUnion t = (t a \ s.biUnion t) ∪ s.biUnion t := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [hunion, Finset.sum_union hdisj]
    have hsdiff : ∑ x ∈ t a \ s.biUnion t, f x ≤ ∑ x ∈ t a, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ => hf x
    linarith

private lemma prime_rpow_sum_bounded {ε : ℝ} (hε : 0 < ε) :
    ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ N : ℕ,
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) ^ (-(1 + ε)) ≤ B0 := by
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  refine ⟨∑' n : ℕ, ((n : ℝ) ^ (1 + ε))⁻¹,
    tsum_nonneg (fun n => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)),
    fun N => ?_⟩
  have heq : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) ^ (-(1 + ε)) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((p : ℝ) ^ (1 + ε))⁻¹ := by
    refine Finset.sum_congr rfl fun p _ => Real.rpow_neg (Nat.cast_nonneg p) (1 + ε)
  rw [heq]
  exact hsumm.sum_le_tsum _ (fun n _ => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))

private lemma dyadic_prime_dirichlet_bounded (h2 : H2) (m : ℕ) (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B1 : ℝ, 0 ≤ B1 ∧ ∀ N : ℕ,
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / (p : ℝ) ^ (22 * (m : ℝ) - 10 + ε) ≤ B1 := by
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨A, hA⟩ := h2 m hm (ε / 2) hε2
  set A' : ℝ := max A 0
  have hA'_nn : 0 ≤ A' := le_max_right A 0
  set α : ℝ := 22 * (m : ℝ) - 10 + ε / 2
  set β : ℝ := 22 * (m : ℝ) - 10 + ε
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  set r : ℝ := (2 : ℝ) ^ (-(ε / 2))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1r_pos : 0 < 1 - r := by linarith
  refine ⟨A' * (2 : ℝ) ^ α * (1 - r)⁻¹, by positivity, fun N => ?_⟩
  have hterm_nn : ∀ p : ℕ, 0 ≤ (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / (p : ℝ) ^ β := by
    intro p
    have heven : Even (4 * m - 2) := ⟨2 * m - 1, by omega⟩
    exact div_nonneg (heven.pow_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) β)
  let B : ℕ → Finset ℕ := fun j => (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter Nat.Prime
  have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ (Finset.range (N + 1)).biUnion B := by
    intro p hp
    have hp_icc := (Finset.mem_filter.mp hp).1
    have hp_pr := (Finset.mem_filter.mp hp).2
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_icc).1
    have hpN : p ≤ N := (Finset.mem_Icc.mp hp_icc).2
    obtain ⟨j, hj_le, hj1, hj2⟩ := exists_dyadic_block p hp1
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp [B]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj1, by omega⟩, hp_pr⟩
  have hblock : ∀ j : ℕ,
      ∑ p ∈ B j, (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / (p : ℝ) ^ β ≤
        A' * (2 : ℝ) ^ α * r ^ j := by
    intro j
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have h2j_rpow_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos h2j_pos β
    have h1 : ∑ p ∈ B j, (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / (p : ℝ) ^ β ≤
        ∑ p ∈ B j, (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / ((2 ^ j : ℕ) : ℝ) ^ β := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_lo : 2 ^ j ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hp_le : ((2 ^ j : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_lo
      have hpow_le : ((2 ^ j : ℕ) : ℝ) ^ β ≤ (p : ℝ) ^ β :=
        Real.rpow_le_rpow h2j_pos.le hp_le hβ_pos.le
      have hnum_nn : 0 ≤ (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) :=
        (show Even (4 * m - 2) from ⟨2 * m - 1, by omega⟩).pow_nonneg _
      exact div_le_div_of_nonneg_left hnum_nn h2j_rpow_pos hpow_le
    have h2' : ∑ p ∈ B j, (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) ≤
        A' * ((2 ^ (j + 1) : ℕ) : ℝ) ^ α := by
      have hB_sub : B j ⊆ (Finset.Icc 1 (2 ^ (j + 1))).filter Nat.Prime := by
        intro p hp
        have hp_icc := (Finset.mem_filter.mp hp).1
        have hp_pr := (Finset.mem_filter.mp hp).2
        have hp_lo : 2 ^ j ≤ p := (Finset.mem_Icc.mp hp_icc).1
        have hp_hi : p ≤ 2 ^ (j + 1) - 1 := (Finset.mem_Icc.mp hp_icc).2
        have h2j_ge1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hp_pr⟩
      have hmono : ∑ p ∈ B j, (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) ≤
          ∑ p ∈ (Finset.Icc 1 (2 ^ (j + 1))).filter Nat.Prime,
            (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun p _ _ =>
          (show Even (4 * m - 2) from ⟨2 * m - 1, by omega⟩).pow_nonneg _
      have hA_j := hA (2 ^ (j + 1)) Nat.one_le_two_pow
      exact hmono.trans (hA_j.trans (mul_le_mul_of_nonneg_right (le_max_left A 0)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    have h3 : (A' * ((2 ^ (j + 1) : ℕ) : ℝ) ^ α) / ((2 ^ j : ℕ) : ℝ) ^ β =
        A' * (2 : ℝ) ^ α * r ^ j := by
      have hnum : ((2 ^ (j + 1) : ℕ) : ℝ) ^ α = (2 : ℝ) ^ (((j : ℝ) + 1) * α) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        rfl
      have hden : ((2 ^ j : ℕ) : ℝ) ^ β = (2 : ℝ) ^ ((j : ℝ) * β) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hrj : r ^ j = (2 : ℝ) ^ ((j : ℝ) * (-(ε / 2))) := by
        dsimp [r]
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rw [hnum, hden, hrj, mul_div_assoc, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      dsimp [α, β]
      ring
    calc ∑ p ∈ B j, (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / (p : ℝ) ^ β
        ≤ ∑ p ∈ B j, (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / ((2 ^ j : ℕ) : ℝ) ^ β := h1
      _ = (∑ p ∈ B j, (RamanujanTau.τ p : ℝ) ^ (4 * m - 2)) / ((2 ^ j : ℕ) : ℝ) ^ β := by
          rw [Finset.sum_div]
      _ ≤ (A' * ((2 ^ (j + 1) : ℕ) : ℝ) ^ α) / ((2 ^ j : ℕ) : ℝ) ^ β :=
          div_le_div_of_nonneg_right h2' h2j_rpow_pos.le
      _ = A' * (2 : ℝ) ^ α * r ^ j := h3
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / (p : ℝ) ^ β
      ≤ ∑ p ∈ (Finset.range (N + 1)).biUnion B,
          (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / (p : ℝ) ^ β :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hterm_nn p
    _ ≤ ∑ j ∈ Finset.range (N + 1),
          ∑ p ∈ B j, (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / (p : ℝ) ^ β :=
        sum_biUnion_le_sum (Finset.range (N + 1)) B _ hterm_nn
    _ ≤ ∑ j ∈ Finset.range (N + 1), A' * (2 : ℝ) ^ α * r ^ j :=
        Finset.sum_le_sum fun j _ => hblock j
    _ = A' * (2 : ℝ) ^ α * ∑ j ∈ Finset.range (N + 1), r ^ j := by
        rw [Finset.mul_sum]
    _ ≤ A' * (2 : ℝ) ^ α * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv hr_pos.le hr_lt (N + 1)) (by positivity)

private lemma sqfree_prod_primeFactors {s : ℕ} (hs0 : s ≠ 0)
    (hsq : ∀ p ∈ s.primeFactors, s.factorization p = 1) :
    ∏ p ∈ s.primeFactors, p = s := by
  calc ∏ p ∈ s.primeFactors, p
      = ∏ p ∈ s.primeFactors, p ^ (s.factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [hsq p hp, pow_one]
    _ = s := by
          rw [← Nat.support_factorization]
          exact Nat.prod_factorization_pow_eq_self hs0

theorem main :
    H1 → H2 →
      OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 m hm ε hε
  obtain ⟨B0, hB0_nn, hB0⟩ := prime_rpow_sum_bounded hε
  obtain ⟨B1, hB1_nn, hB1⟩ := dyadic_prime_dirichlet_bounded h2 m hm hε
  let w : ℕ → ℝ := fun p =>
    (4 : ℝ) ^ (2 * m - 1) * (1 + (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / (p : ℝ) ^ (22 * m - 11))
  have hw_nn : ∀ p : ℕ, 0 ≤ w p := by
    intro p
    dsimp [w]
    have heven : Even (4 * m - 2) := ⟨2 * m - 1, by omega⟩
    have hdiv : 0 ≤ (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / (p : ℝ) ^ (22 * m - 11) :=
      div_nonneg (heven.pow_nonneg _) (pow_nonneg (Nat.cast_nonneg p) _)
    positivity
  refine ⟨Real.exp ((4 : ℝ) ^ (2 * m - 1) * (B0 + B1)), fun N hN => ?_⟩
  let S : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun s => ∀ p ∈ s.primeFactors, s.factorization p = 1)
  let PN : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_split :
      (N : ℝ) ^ (22 * m - 11) * (N : ℝ) ^ (1 + ε) = (N : ℝ) ^ (22 * (m : ℝ) - 10 + ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN_pos]
    congr 1
    have h11 : 11 ≤ 22 * m := by omega
    rw [Nat.cast_sub h11]
    push_cast
    ring
  have hterm : ∀ s ∈ S,
      ‖∏ p ∈ s.primeFactors,
        ∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖ ^ 2 ≤
      (N : ℝ) ^ (22 * (m : ℝ) - 10 + ε) *
        ∏ p ∈ s.primeFactors, (w p / (p : ℝ) ^ (1 + ε)) := by
    intro s hs
    have hs_icc := (Finset.mem_filter.mp hs).1
    have hs_sq := (Finset.mem_filter.mp hs).2
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_icc).1
    have hsN : s ≤ N := (Finset.mem_Icc.mp hs_icc).2
    have hs0 : s ≠ 0 := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod_s : ∏ p ∈ s.primeFactors, p = s := sqfree_prod_primeFactors hs0 hs_sq
    have hprod_sR : ∏ p ∈ s.primeFactors, (p : ℝ) = (s : ℝ) := by
      rw [← Nat.cast_prod, hprod_s]
    have h1' :
        ‖∏ p ∈ s.primeFactors,
          ∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖ ^ 2 ≤
        (s : ℝ) ^ (22 * m - 11) * ∏ p ∈ s.primeFactors, w p := by
      rw [norm_prod, ← Finset.prod_pow]
      calc ∏ p ∈ s.primeFactors,
              ‖∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖ ^ 2
          ≤ ∏ p ∈ s.primeFactors, ((p : ℝ) ^ (22 * m - 11) * w p) := by
            refine Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun p hp => ?_
            have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
            have hbound := symSum_norm_sq_le m p hm hp_pr.one_le
            dsimp only at hbound
            rw [h1 p hp_pr] at hbound
            exact hbound
        _ = (∏ p ∈ s.primeFactors, (p : ℝ) ^ (22 * m - 11)) * ∏ p ∈ s.primeFactors, w p :=
            Finset.prod_mul_distrib
        _ = (s : ℝ) ^ (22 * m - 11) * ∏ p ∈ s.primeFactors, w p := by
            rw [Finset.prod_pow, hprod_sR]
    have hpow_le1 : (s : ℝ) ^ (22 * m - 11) ≤ (N : ℝ) ^ (22 * m - 11) :=
      pow_le_pow_left₀ hs_pos.le (by exact_mod_cast hsN) _
    have hpow_le2 : (s : ℝ) ^ (1 + ε) ≤ (N : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow hs_pos.le (by exact_mod_cast hsN) (by linarith)
    have hs_rpow_pos : 0 < (s : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hs_pos _
    have h1_le_ratio : (1 : ℝ) ≤ (N : ℝ) ^ (1 + ε) / (s : ℝ) ^ (1 + ε) :=
      (one_le_div hs_rpow_pos).mpr hpow_le2
    have hprod_rpow : ∏ p ∈ s.primeFactors, (p : ℝ) ^ (1 + ε) = (s : ℝ) ^ (1 + ε) := by
      rw [← finset_prod_rpow s.primeFactors (fun p => (p : ℝ)) (1 + ε)
        (fun p _ => Nat.cast_nonneg p), hprod_sR]
    have hprod_div :
        (∏ p ∈ s.primeFactors, w p) / (s : ℝ) ^ (1 + ε) =
          ∏ p ∈ s.primeFactors, (w p / (p : ℝ) ^ (1 + ε)) := by
      rw [← hprod_rpow, Finset.prod_div_distrib]
    have hprod_w_nn : 0 ≤ ∏ p ∈ s.primeFactors, w p := Finset.prod_nonneg fun p _ => hw_nn p
    calc ‖∏ p ∈ s.primeFactors,
            ∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖ ^ 2
        ≤ (s : ℝ) ^ (22 * m - 11) * ∏ p ∈ s.primeFactors, w p := h1'
      _ ≤ (N : ℝ) ^ (22 * m - 11) * ∏ p ∈ s.primeFactors, w p :=
          mul_le_mul_of_nonneg_right hpow_le1 hprod_w_nn
      _ ≤ (N : ℝ) ^ (22 * m - 11) *
            (((N : ℝ) ^ (1 + ε) / (s : ℝ) ^ (1 + ε)) * ∏ p ∈ s.primeFactors, w p) := by
          have hmul1 : ∏ p ∈ s.primeFactors, w p ≤
              ((N : ℝ) ^ (1 + ε) / (s : ℝ) ^ (1 + ε)) * ∏ p ∈ s.primeFactors, w p := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le_ratio hprod_w_nn
          exact mul_le_mul_of_nonneg_left hmul1 (pow_nonneg hN_pos.le _)
      _ = ((N : ℝ) ^ (22 * m - 11) * (N : ℝ) ^ (1 + ε)) *
            ((∏ p ∈ s.primeFactors, w p) / (s : ℝ) ^ (1 + ε)) := by ring
      _ = (N : ℝ) ^ (22 * (m : ℝ) - 10 + ε) *
            ∏ p ∈ s.primeFactors, (w p / (p : ℝ) ^ (1 + ε)) := by
          rw [hexp_split, hprod_div]
  let h : ℕ → ℝ := fun p => w p / (p : ℝ) ^ (1 + ε)
  have hh_nn : ∀ p : ℕ, 0 ≤ h p := fun p =>
    div_nonneg (hw_nn p) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hinj : Set.InjOn Nat.primeFactors (S : Set ℕ) := by
    intro a ha b hb hab
    have ha0 : a ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      omega
    have hb0 : b ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      omega
    rw [← sqfree_prod_primeFactors ha0 (Finset.mem_filter.mp ha).2,
      ← sqfree_prod_primeFactors hb0 (Finset.mem_filter.mp hb).2, hab]
  have himg_sub : S.image Nat.primeFactors ⊆ PN.powerset := by
    intro T hT
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.mem_powerset]
    intro p hp
    have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hs_icc := (Finset.mem_filter.mp hs).1
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_icc).1
    have hsN : s ≤ N := (Finset.mem_Icc.mp hs_icc).2
    have hp_le : p ≤ s := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    dsimp [PN]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_pr.one_le, le_trans hp_le hsN⟩, hp_pr⟩
  have hsum_h : ∑ p ∈ PN, h p ≤ (4 : ℝ) ^ (2 * m - 1) * (B0 + B1) := by
    have hsplit : ∑ p ∈ PN, h p =
        (4 : ℝ) ^ (2 * m - 1) *
          ((∑ p ∈ PN, (p : ℝ) ^ (-(1 + ε))) +
            ∑ p ∈ PN,
              (RamanujanTau.τ p : ℝ) ^ (4 * m - 2) / (p : ℝ) ^ (22 * (m : ℝ) - 10 + ε)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have hpow_comb :
          (p : ℝ) ^ (22 * m - 11) * (p : ℝ) ^ (1 + ε) =
            (p : ℝ) ^ (22 * (m : ℝ) - 10 + ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hp_pos]
        congr 1
        have h11 : 11 ≤ 22 * m := by omega
        rw [Nat.cast_sub h11]
        push_cast
        ring
      have hneg : (p : ℝ) ^ (-(1 + ε)) = 1 / (p : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_neg hp_pos.le, one_div]
      dsimp [h, w]
      rw [hneg, mul_div_assoc, add_div, div_div, hpow_comb]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (add_le_add (hB0 N) (hB1 N)) (by positivity)
  have heuler :
      ∑ s ∈ S, ∏ p ∈ s.primeFactors, h p ≤
        Real.exp ((4 : ℝ) ^ (2 * m - 1) * (B0 + B1)) := by
    calc ∑ s ∈ S, ∏ p ∈ s.primeFactors, h p
        = ∑ T ∈ S.image Nat.primeFactors, ∏ p ∈ T, h p :=
            (Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, h p) hinj).symm
      _ ≤ ∑ T ∈ PN.powerset, ∏ p ∈ T, h p :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun T _ _ =>
            Finset.prod_nonneg fun p _ => hh_nn p
      _ = ∏ p ∈ PN, (1 + h p) := (Finset.prod_one_add PN).symm
      _ ≤ Real.exp (∑ p ∈ PN, h p) := Real.prod_one_add_le_exp_sum PN hh_nn
      _ ≤ Real.exp ((4 : ℝ) ^ (2 * m - 1) * (B0 + B1)) := Real.exp_le_exp.mpr hsum_h
  change ∑ s ∈ S,
      ‖∏ p ∈ s.primeFactors,
        ∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖ ^ 2 ≤
    Real.exp ((4 : ℝ) ^ (2 * m - 1) * (B0 + B1)) * (N : ℝ) ^ (22 * (m : ℝ) - 10 + ε)
  calc ∑ s ∈ S,
          ‖∏ p ∈ s.primeFactors,
            ∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖ ^ 2
      ≤ ∑ s ∈ S, (N : ℝ) ^ (22 * (m : ℝ) - 10 + ε) * ∏ p ∈ s.primeFactors, h p :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) ^ (22 * (m : ℝ) - 10 + ε) * ∑ s ∈ S, ∏ p ∈ s.primeFactors, h p := by
        rw [← Finset.mul_sum]
    _ ≤ (N : ℝ) ^ (22 * (m : ℝ) - 10 + ε) *
          Real.exp ((4 : ℝ) ^ (2 * m - 1) * (B0 + B1)) :=
        mul_le_mul_of_nonneg_left heuler (Real.rpow_nonneg hN_pos.le _)
    _ = Real.exp ((4 : ℝ) ^ (2 * m - 1) * (B0 + B1)) *
          (N : ℝ) ^ (22 * (m : ℝ) - 10 + ε) := mul_comm _ _

end

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
