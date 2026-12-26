import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The division into near and far twists follows the proof of Proposition A.3 in
Matomäki, Radziwiłł, and Tao, An averaged form of Chowla's conjecture,
arXiv:1503.05121v3, Appendix A. The near estimates use the same sieve intervals
throughout the range of summation endpoints. Abel summation passes from these
estimates to the dyadic polynomial. The far estimate needs only the portion of
the far range in the parent statement.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset MeasureTheory
open scoped Classical

noncomputable section

private theorem continuous_poly (S : Finset ℕ) (hS : ∀ n ∈ S, n ≠ 0) (a : ℕ → ℂ) :
    Continuous fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
  apply continuous_finsetSum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hS n hn
  apply Continuous.mul continuous_const
  apply Continuous.const_cpow _ (Or.inl hn0)
  fun_prop

private theorem primeDistance_continuous (X : ℝ) (f : ℕ → ℂ) :
    Continuous
    (fun t : ℝ => ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) := by
  apply continuous_finsetSum
  intro p _
  fun_prop

private theorem twistFactor_bounds (m : ℕ) (c t : ℝ) :
    ‖Complex.exp (((c - t) * Real.log (m : ℝ) : ℝ) * Complex.I) /
      (1 + ((c - t : ℝ) : ℂ) * Complex.I)‖ ≤ 1 ∧ ‖Complex.exp (((c - t) * Real.log (m : ℝ) : ℝ) * Complex.I) /
      (1 + ((c - t : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / (1 + |t - c|) := by
  let d := c - t
  let z : ℂ := 1 + (d : ℂ) * Complex.I
  have hz : ‖z‖ ^ 2 = 1 + d ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two]
  have hn : 1 ≤ ‖z‖ := by
    have hnorm := norm_nonneg z
    nlinarith only [hnorm, hz, sq_nonneg d]
  have hdn : |d| ≤ ‖z‖ := by
    nlinarith only [abs_nonneg d, norm_nonneg z, hz, sq_abs d]
  have hdz : (0 : ℝ) < ‖z‖ := by linarith
  have habs : |t - c| = |d| := by rw [show t - c = -d by dsimp [d]; ring, abs_neg]
  change ‖Complex.exp ((d * Real.log (m : ℝ) : ℝ) * Complex.I) / z‖ ≤ _ ∧ _
  simp only [norm_div, Complex.norm_exp_ofReal_mul_I]
  refine ⟨(div_le_one hdz).mpr hn, ?_⟩
  change 1 / ‖z‖ ≤ _
  rw [div_le_div_iff₀ hdz (by positivity : 0 < 1 + |t - c|), habs]
  linarith

private theorem sum_Icc_eq_sub_boundary (b : ℕ → ℂ) (l m : ℕ) (hl : 1 ≤ l) (hm : l ≤ m) :
    (∑ n ∈ Icc l m, b n) = (∑ n ∈ Icc 1 m, b n) - (∑ n ∈ Icc 1 (l - 1), b n) := by
  rw [eq_sub_iff_add_eq, add_comm]
  have hdisj : Disjoint (Icc 1 (l - 1)) (Icc l m) := by
    apply Finset.disjoint_left.mpr
    intro n hn₁ hn₂
    have h₁ := (Finset.mem_Icc.mp hn₁).2
    have h₂ := (Finset.mem_Icc.mp hn₂).1
    omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext n
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

-- Abel summation argument from the uniform Chowla tree, credited to @bigdegenenergy.
private theorem abelWindow (N0 N1 : ℕ) (hN0 : 1 ≤ N0) (b : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hS : ∀ m : ℕ, N0 ≤ m → m ≤ N1 → ‖∑ n ∈ Finset.Icc N0 m, b n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc N0 N1, b n * (((1 / (n : ℝ)) : ℝ) : ℂ)‖ ≤ B / N0 := by
  have hN0r : (0 : ℝ) < N0 := by exact_mod_cast (show 0 < N0 by omega)
  by_cases hle : N0 ≤ N1
  swap
  · rw [Finset.Icc_eq_empty (by omega)]
    simp only [Finset.sum_empty, norm_zero]
    positivity
  have key : ∀ m : ℕ, N0 ≤ m → m ≤ N1 →
      ‖(∑ n ∈ Finset.Icc N0 m, b n * (((1 / (n : ℝ)) : ℝ) : ℂ)) -
        (∑ n ∈ Finset.Icc N0 m, b n) * (((1 / (m : ℝ)) : ℝ) : ℂ)‖ ≤
          B * (1 / (N0 : ℝ) - 1 / (m : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      simp
    | succ m hm ih =>
      intro hm1
      have ih' := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hS' := hS m hm (by omega)
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hw : (0 : ℝ) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg]
        apply one_div_le_one_div_of_le hmpos
        push_cast
        linarith
      have heq : (∑ n ∈ Finset.Icc N0 m, b n * (((1 / (n : ℝ)) : ℝ) : ℂ) +
            b (m + 1) * (((1 / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) -
          (∑ n ∈ Finset.Icc N0 m, b n + b (m + 1)) * (((1 / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
          ((∑ n ∈ Finset.Icc N0 m, b n * (((1 / (n : ℝ)) : ℝ) : ℂ)) -
            (∑ n ∈ Finset.Icc N0 m, b n) * (((1 / (m : ℝ)) : ℝ) : ℂ)) +
          (∑ n ∈ Finset.Icc N0 m, b n) *
            (((1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      have hmul := mul_le_mul_of_nonneg_right hS' hw
      calc _ ≤ B * (1 / (N0 : ℝ) - 1 / (m : ℝ)) +
            B * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := add_le_add ih' hmul
        _ = _ := by ring
  have hk := key N1 hle le_rfl
  have hSN := hS N1 hle le_rfl
  have hN1r : (0 : ℝ) < N1 := by exact_mod_cast (show 0 < N1 by omega)
  have hsplit := norm_add_le
    ((∑ n ∈ Finset.Icc N0 N1, b n * (((1 / (n : ℝ)) : ℝ) : ℂ)) -
      (∑ n ∈ Finset.Icc N0 N1, b n) * (((1 / (N1 : ℝ)) : ℝ) : ℂ))
    ((∑ n ∈ Finset.Icc N0 N1, b n) * (((1 / (N1 : ℝ)) : ℝ) : ℂ))
  rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hsplit
  have hmul := mul_le_mul_of_nonneg_right hSN (show (0 : ℝ) ≤ 1 / (N1 : ℝ) by positivity)
  calc _ ≤ _ := hsplit
    _ ≤ B * (1 / (N0 : ℝ) - 1 / (N1 : ℝ)) + B * (1 / (N1 : ℝ)) := add_le_add hk hmul
    _ = B / N0 := by ring

private theorem weightedWindow (X : ℝ) (hX : 3 ≤ X) (a : ℕ → ℂ) (t β : ℝ)
    (hβ : 0 ≤ β)
    (hS : ∀ m : ℕ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ‖∑ n ∈ Finset.Icc 1 m, a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ≤ (m : ℝ) * β) :
    ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ≤
      3 * β := by
  let l := ⌈X⌉₊
  let u := ⌊2 * X⌋₊
  let b (n : ℕ) := a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (by
    intro he
    have := Nat.ceil_eq_zero.mp he
    linarith)
  have hlge : X ≤ (l : ℝ) := Nat.le_ceil X
  have hllt : (l : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hul : (u : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hsub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub hl, Nat.cast_one]
  have hbound : ∀ m : ℕ, l ≤ m → m ≤ u → ‖∑ n ∈ Finset.Icc l m, b n‖ ≤ X * (3 * β) := by
    intro m hmlo hmhi
    have hmrlo : (l : ℝ) ≤ m := by exact_mod_cast hmlo
    have hmrhi : (m : ℝ) ≤ u := by exact_mod_cast hmhi
    have hleft := hS (l - 1) (by rw [hsub]; linarith) (by rw [hsub]; linarith)
    have hright := hS m (by linarith) (hmrhi.trans hul)
    rw [sum_Icc_eq_sub_boundary b l m hl hmlo]
    calc
      _ ≤ ‖∑ n ∈ Icc 1 m, b n‖ + ‖∑ n ∈ Icc 1 (l - 1), b n‖ := norm_sub_le _ _
      _ ≤ (2 * X) * β + X * β := add_le_add
        (hright.trans (mul_le_mul_of_nonneg_right (hmrhi.trans hul) hβ))
        (hleft.trans (mul_le_mul_of_nonneg_right (by rw [hsub]; linarith) hβ))
      _ = _ := by ring
  have hsplit : ∀ n ∈ Finset.Icc l u,
      a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) =
        b n * (((1 / (n : ℝ)) : ℝ) : ℂ) := by
    intro n hn
    have hn1 : 1 ≤ n := hl.trans (Finset.mem_Icc.mp hn).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hm1 : (n : ℂ) ^ (-1 : ℂ) = (((1 / (n : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, Complex.cpow_one]
      push_cast
      ring
    rw [show -(1 + (t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) + (-1) by ring,
      Complex.cpow_add _ _ hn0, hm1]
    dsimp [b]
    ring
  rw [Finset.sum_congr rfl hsplit]
  have hab := abelWindow l u hl b (X * (3 * β)) (by positivity) hbound
  have hlpos : (0 : ℝ) < l := by linarith
  refine hab.trans ((div_le_iff₀ hlpos).mpr ?_)
  simpa only [mul_comm (3 * β)] using mul_le_mul_of_nonneg_right hlge (by positivity : 0 ≤ 3 * β)


private theorem squareEnvelope (v C M d r : ℝ) (hv : 0 ≤ v)
    (h : v ≤ C * (Real.exp (-M / 2) / (1 + |d|) + r⁻¹)) :
    v ^ 2 ≤ (2 * C ^ 2 * Real.exp (-M)) * (1 + d ^ 2)⁻¹ + (2 * C ^ 2) * r⁻¹ ^ 2 := by
  let a := Real.exp (-M / 2) / (1 + |d|)
  have hden : 0 < 1 + |d| := by positivity
  have hde : (1 + d ^ 2) ≤ (1 + |d|) ^ 2 := by
    nlinarith only [sq_abs d, abs_nonneg d]
  have he : Real.exp (-M / 2) ^ 2 = Real.exp (-M) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have ha : a ^ 2 ≤ Real.exp (-M) * (1 + d ^ 2)⁻¹ := by
    dsimp [a]
    rw [div_pow, he, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hde
  have hsq : v ^ 2 ≤ (C * (a + r⁻¹)) ^ 2 := pow_le_pow_left₀ hv h 2
  have hsum : (a + r⁻¹) ^ 2 ≤ 2 * a ^ 2 + 2 * r⁻¹ ^ 2 := by
    nlinarith only [sq_nonneg (a - r⁻¹)]
  calc
    _ ≤ C ^ 2 * (a + r⁻¹) ^ 2 := by simpa only [mul_pow] using hsq
    _ ≤ C ^ 2 * (2 * a ^ 2 + 2 * r⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ C ^ 2 * (2 * (Real.exp (-M) * (1 + d ^ 2)⁻¹) + 2 * r⁻¹ ^ 2) := by
      gcongr
    _ = _ := by ring

private theorem scaleRatio {X h : ℝ} (hX : Real.exp 4 ≤ X)
    (hh : h ≤ Real.exp (Real.sqrt (Real.log X))) :
    1 + Real.log X * h / X ≤ 2 := by
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  have hlog : 4 ≤ Real.log X := (Real.le_log_iff_exp_le hXp).mpr hX
  have hlogp : 0 < Real.log X := by linarith
  let u := Real.sqrt (Real.log X)
  have hu : 2 ≤ u := Real.le_sqrt_of_sq_le (by linarith)
  have hup : 0 < u := by linarith
  have hu2 : u ^ 2 = Real.log X := Real.sq_sqrt hlogp.le
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hup
  have huineq : u + 2 * Real.log u ≤ u ^ 2 := by
    nlinarith only [hu, hlogu, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (by linarith : 1 ≤ u))]
  have hL : Real.log X * Real.exp u ≤ X := by
    have hexp := Real.exp_le_exp.mpr huineq
    rwa [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hup, ← pow_two,
      mul_comm (Real.exp u), hu2, Real.exp_log hXp] at hexp
  have hmul : Real.log X * h ≤ X := (mul_le_mul_of_nonneg_left hh hlogp.le).trans hL
  have hdiv : Real.log X * h / X ≤ 1 := (div_le_one hXp).mpr hmul
  linarith

private theorem sieveErrorComparison {h : ℝ} (hh : 10 ≤ h) :
    1 / Real.log h ^ (119 / 3 : ℝ) ≤ (Real.log (Real.log h) / Real.log h)^2 := by
  have hp : 0 < h := by linarith
  have h2 : 2 ≤ Real.log h := (Real.le_log_iff_exp_le hp).mpr (by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_pos (sub_pos.mpr Real.exp_one_lt_three) (add_pos (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3)), hh])
  let u := Real.log h
  have hu : 0 < u := by linarith
  have hhalf : u⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hlog : u⁻¹ ≤ Real.log u := by
    linarith [Real.one_sub_inv_le_log_of_pos hu]
  have ht : (u ^ (4 : ℝ)) ≤ u ^ (119 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc
    _ ≤ 1 / u ^ (4 : ℝ) := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu _) ht
    _ = (u⁻¹ / u)^2 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlog hu.le) 2

/-- The sifted form of the change of twist in Lemma A.7. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    Real.log h ^ (480 : ℕ) ≤ h →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) →
    let d (t : ℝ) := ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    ∀ c : ℝ, c ∈ Set.Icc (-X) X → IsMinOn d (Set.Icc (-X) X) c →
    let r := Real.log X ^ (1 / 16 : ℝ)
    let P (j : ℕ) := if j = 1 then Real.log h ^ (480 : ℕ) else
      Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * Real.log (Real.log h ^ (480 : ℕ)))
    let Q (j : ℕ) := if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)
    let a (n : ℕ) := @ite ℂ
      (∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j)
      (Classical.propDecidable _) (f n) 0
    let S (t : ℝ) (m : ℕ) :=
      ∑ n ∈ Icc 1 m, a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))
    1 ≤ d c → d c < Real.log (Real.log X) / 8 →
    ∀ t ∈ Set.Ioc 1 (Real.log X), |t - c| ≤ r →
      ∀ m : ℕ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
        ‖S t m - (Complex.exp (((c - t) * Real.log (m : ℝ) : ℝ) * Complex.I) /
          (1 + ((c - t : ℝ) : ℂ) * Complex.I)) * S c m‖ ≤ C * (m : ℝ) * r⁻¹

/-- The estimate A.9 at the minimizing twist on the same sieve intervals. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    Real.log h ^ (480 : ℕ) ≤ h →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) →
    let d (t : ℝ) := ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    ∀ c : ℝ, c ∈ Set.Icc (-X) X → IsMinOn d (Set.Icc (-X) X) c →
    let r := Real.log X ^ (1 / 16 : ℝ)
    let P (j : ℕ) := if j = 1 then Real.log h ^ (480 : ℕ) else
      Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * Real.log (Real.log h ^ (480 : ℕ)))
    let Q (j : ℕ) := if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)
    let a (n : ℕ) := @ite ℂ
      (∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j)
      (Classical.propDecidable _) (f n) 0
    let S (t : ℝ) (m : ℕ) :=
      ∑ n ∈ Icc 1 m, a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))
    ∀ M : ℝ, 1 ≤ M → M ≤ d c →
    d c < Real.log (Real.log X) / 8 →
    (∃ t ∈ Set.Ioc 1 (Real.log X), |t - c| ≤ r) →
    ∀ m : ℕ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ‖S c m‖ ≤ C * (m : ℝ) * (Real.exp (-M / 2) + r⁻¹)

/-- The mean square estimate on the far portion of the low-frequency range. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    Real.log h ^ (480 : ℕ) ≤ h →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) →
    let d (t : ℝ) := ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    ∀ c : ℝ, c ∈ Set.Icc (-X) X → IsMinOn d (Set.Icc (-X) X) c →
    let r := Real.log X ^ (1 / 16 : ℝ)
    let P (j : ℕ) := if j = 1 then Real.log h ^ (480 : ℕ) else
      Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * Real.log (Real.log h ^ (480 : ℕ)))
    let Q (j : ℕ) := if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)
    let a (n : ℕ) := @ite ℂ
      (∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j)
      (Classical.propDecidable _) (f n) 0
    1 ≤ d c →
    let W := if d c < Real.log (Real.log X) / 8 then Set.Icc (c - r) (c + r) else ∅
    let F (t : ℝ) :=
      ∑ n ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    (∫ t in Set.Ioc 1 (Real.log X) \ W, ‖F t‖ ^ 2) ≤ C *
      ((1 + Real.log X * h / X) *
        (1 / Real.log h ^ (119 / 3 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ)))

/-- Integrate the translated Cauchy kernel and a constant on a bounded subset. -/
def H4 : Prop :=
    ∀ (S : Set ℝ) (g : ℝ → ℝ) (c r a b : ℝ),
      MeasurableSet S → S ⊆ Set.Icc (c - r) (c + r) →
      0 ≤ r → 0 ≤ a → 0 ≤ b → IntegrableOn g S →
      (∀ t ∈ S, g t ≤ a * (1 + (t - c)^2)⁻¹ + b) →
      (∫ t in S, g t) ≤ Real.pi * a + 2 * r * b


theorem main : H1 → H2 → H3 → H4 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨C₁, hC₁, X₁, h₁⟩ ⟨C₂, hC₂, X₂, h₂⟩ ⟨C₃, hC₃, X₃, h₃⟩ h₄
  let Cnear := 3 * (C₁ + 2 * C₂)
  have hCnear : 0 < Cnear := by dsimp [Cnear]; positivity
  let B := 2 * Cnear ^ 2
  have hBpos : 0 < B := by dsimp [B]; positivity
  refine ⟨(Real.pi + 2) * B + 2 * C₃, by positivity,
    max (max X₁ X₂) (max X₃ (max 3 (Real.exp 4))), ?_⟩
  intro X h hX hh hhX hbig f hf1 hmul hf M hM hd kept₀ D Q₀
  let d (t : ℝ) := ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
  let r := Real.log X ^ (1 / 16 : ℝ)
  let P (j : ℕ) := if j = 1 then Real.log h ^ (480 : ℕ) else
    Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * Real.log (Real.log h ^ (480 : ℕ)))
  let Q (j : ℕ) := if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)
  let a (n : ℕ) := @ite ℂ
    (∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j)
    (Classical.propDecidable _) (f n) 0
  let S (t : ℝ) (m : ℕ) :=
    ∑ n ∈ Icc 1 m, a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))
  have hX₁ : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX₂ : X₂ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX₃ : 3 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hX₄ : Real.exp 4 ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hXfar : X₃ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXp : 0 < X := by linarith
  have hlogX : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hXp).mpr (Real.exp_one_lt_three.le.trans hX₃)
  have hlogXp : 0 < Real.log X := by linarith
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : -X ≤ X)) (primeDistance_continuous X f).continuousOn
  have hMc : M ≤ d c := hd c (abs_le.mpr hc)
  let W := if d c < Real.log (Real.log X) / 8 then Set.Icc (c - r) (c + r) else ∅
  let R := (Set.Ioc 1 (X / h) ∩ {t : ℝ | ‖Q₀ t‖ ≤ 1 / Real.log h}) ∩ Set.Iic (Real.log X)
  let E₀ := (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)
  have hpoly (t : ℝ) : D t =
      ∑ n ∈ Icc ⌈X⌉₊ ⌊2*X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hlo : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
    have hn' : (n : ℝ) ≤ ⌊2 * X⌋₊ := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hhi : (n : ℝ) ≤ 2 * X := hn'.trans (Nat.floor_le (by linarith))
    rw [show kept₀ n = a n by simp only [kept₀, a, P, Q, hlo, hhi, true_and]]
  have hD : Continuous fun t => ‖D t‖ ^ 2 := by
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_poly
    intro n hn
    have hcn := (Finset.mem_Icc.mp hn).1
    have hceil : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro he
      exact hXp.not_ge (Nat.ceil_eq_zero.mp he))
    omega
  have hQ : Continuous fun t => ‖Q₀ t‖ := by
    apply Continuous.norm
    apply continuous_poly
    intro p hp
    exact (Finset.mem_filter.mp hp).2.ne_zero
  have hS : MeasurableSet (R) :=
    (measurableSet_Ioc.inter (isClosed_le hQ continuous_const).measurableSet).inter
      measurableSet_Iic
  have hn : MeasurableSet (W) := by
    unfold W
    split_ifs <;> simp [measurableSet_Icc]
  have hnsub : W ⊆ Set.Icc (c - r) (c + r) := by
    unfold W
    split_ifs <;> simp
  have hint : IntegrableOn (fun t => ‖D t‖ ^ 2) (R) :=
    hD.integrableOn_Icc.mono_set
      (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self))
  have hr : 0 < r := Real.rpow_pos_of_pos hlogXp _
  have hsub : R ⊆ Set.Ioc 1 (Real.log X) := by
    intro t ht
    exact ⟨ht.1.1.1, ht.2⟩
  have hnearBound (t : ℝ) (ht : t ∈ R ∩ W) :
      ‖D t‖ ≤ Cnear * (Real.exp (-M / 2) / (1 + |t - c|) + r⁻¹) := by
    have hclose : d c < Real.log (Real.log X) / 8 := by
      by_contra! hneg
      have ht' := ht.2
      simp [W, not_lt.mpr hneg] at ht'
    have htwindow : |t - c| ≤ r := by
      have hin := hnsub ht.2
      rw [abs_le]
      exact ⟨by linarith [hin.1], by linarith [hin.2]⟩
    let V (m : ℕ) := Complex.exp (((c - t) * Real.log (m : ℝ) : ℝ) * Complex.I) /
      (1 + ((c - t : ℝ) : ℂ) * Complex.I)
    let x := Real.exp (-M / 2) / (1 + |t - c|)
    let y := r⁻¹
    let β := (C₁ + 2 * C₂) * (x + y)
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hβ : 0 ≤ β := by dsimp [β]; positivity
    have htw (m : ℕ) (hmlo : X / 2 ≤ m) (hmhi : (m : ℝ) ≤ 2 * X) :
        ‖S t m‖ ≤ (m : ℝ) * β := by
      have hshift := h₁ X h hX₁ hh hhX hbig f hf1 hmul hf c hc hmin (hM.trans hMc)
        hclose t (hsub ht.1) htwindow m hmlo hmhi
      have hcenter := h₂ X h hX₂ hh hhX hbig f hf1 hmul hf c hc hmin M hM hMc
        hclose ⟨t, hsub ht.1, htwindow⟩ m hmlo hmhi
      have hnorms : ‖V m‖ ≤ 1 ∧ ‖V m‖ ≤ 2 / (1 + |t - c|) := twistFactor_bounds m c t
      have hfactor := norm_nonneg (V m)
      have hfx : ‖V m‖ * Real.exp (-M / 2) ≤ 2 * x := by
        unfold x
        calc
          _ ≤ (2 / (1 + |t - c|)) * Real.exp (-M / 2) :=
            mul_le_mul_of_nonneg_right hnorms.2 (Real.exp_pos _).le
          _ = _ := by ring
      have hfy : ‖V m‖ * y ≤ y := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorms.1 hy
      have hprod : ‖V m * S c m‖ ≤
          (C₂ * (m : ℝ)) * (2 * x + y) := by
        rw [norm_mul]
        calc
          _ ≤ ‖V m‖ * (C₂ * (m : ℝ) * (Real.exp (-M / 2) + y)) :=
            mul_le_mul_of_nonneg_left hcenter hfactor
          _ = (C₂ * (m : ℝ)) *
              (‖V m‖ * Real.exp (-M / 2) + ‖V m‖ * y) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hfx hfy) (by positivity)
      have htri := norm_add_le (S t m - V m * S c m)
        (V m * S c m)
      rw [sub_add_cancel] at htri
      calc
        _ ≤ C₁ * (m : ℝ) * y + (C₂ * (m : ℝ)) * (2 * x + y) :=
          htri.trans (add_le_add hshift hprod)
        _ ≤ (m : ℝ) * β := by
          have hxy : 0 ≤ C₁ * x + C₂ * y := by positivity
          have hm : 0 ≤ (m : ℝ) * (C₁ * x + C₂ * y) := by positivity
          unfold β
          linarith only [hm]
    have hweighted := weightedWindow X hX₃ a t β hβ htw
    rw [hpoly t]
    calc
      _ ≤ 3 * β := hweighted
      _ = _ := by simp only [Cnear, β, x, y, mul_assoc]
  have hb := h₄ (R ∩ W) (fun t => ‖D t‖ ^ 2)
    c r (B * Real.exp (-M)) (B * r⁻¹ ^ 2)
    (hS.inter hn) (Set.inter_subset_right.trans hnsub) hr.le (by positivity) (by positivity)
    (hint.mono_set Set.inter_subset_left)
    (fun t ht => squareEnvelope _ _ _ _ _ (norm_nonneg _)
      (hnearBound t ht))
  have hfar : (∫ t in R \ W, ‖D t‖ ^ 2) ≤
      (2 * C₃) * E₀ := by
    have hcompare : 1 / Real.log h ^ (119 / 3 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ) ≤
        E₀ := add_le_add (sieveErrorComparison hh) le_rfl
    have hnonneg : 0 ≤ 1 / Real.log h ^ (119 / 3 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ) := by
      have : 0 < Real.log h := Real.log_pos (by linarith)
      positivity
    calc
      _ ≤ C₃ * ((1 + Real.log X * h / X) *
          (1 / Real.log h ^ (119 / 3 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ))) :=
        by
          have hfsub : R \ W ⊆ Set.Ioc 1 (Real.log X) \ W :=
            fun _ ht => ⟨hsub ht.1, ht.2⟩
          have hlarge : IntegrableOn (fun t => ‖D t‖ ^ 2) (Set.Ioc 1 (Real.log X) \ W) :=
            hD.integrableOn_Icc.mono_set (Set.sdiff_subset.trans Set.Ioc_subset_Icc_self)
          refine (setIntegral_mono_set hlarge (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
            hfsub.eventuallyLE).trans ?_
          simpa only [hpoly] using h₃ X h hXfar hh hhX hbig f hf1 hmul hf c hc hmin (hM.trans hMc)
      _ ≤ C₃ * (2 * E₀) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (scaleRatio hX₄ hhX) hcompare hnonneg (by norm_num)) hC₃.le
      _ = _ := by ring
  have hB : 0 < Real.log X ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hlogXp _
  have hs : r⁻¹ ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
    rw [← one_div]
    apply one_div_le_one_div_of_le hB
    exact Real.rpow_le_rpow_of_exponent_le hlogX (by norm_num)
  have hrw : 2 * r * (B * r⁻¹ ^ 2) = (2 * B) * r⁻¹ := by
    field_simp [hr.ne']
  have hexp : Real.exp (-M) ≤ Real.exp (-M) * M := by
    nlinarith only [hM, Real.exp_pos (-M), mul_nonneg (Real.exp_pos (-M)).le (sub_nonneg.mpr hM)]
  have hscale : 0 ≤ E₀ := add_nonneg (sq_nonneg _) (by positivity)
  have hsmall : 1 / Real.log X ^ (1 / 50 : ℝ) ≤ E₀ :=
    le_add_of_nonneg_left (sq_nonneg _)
  have he : 0 ≤ Real.exp (-M) * M := mul_nonneg (Real.exp_pos _).le (by linarith)
  let E := Real.exp (-M) * M + E₀
  have hE₁ : Real.exp (-M) ≤ E := hexp.trans (le_add_of_nonneg_right hscale)
  have hE₂ : E₀ ≤ E := le_add_of_nonneg_left he
  have hE₃ : r⁻¹ ≤ E := hs.trans (hsmall.trans hE₂)
  rw [hrw] at hb
  change (∫ t in R, ‖D t‖ ^ 2) ≤
    ((Real.pi + 2) * B + 2 * C₃) *
      (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))
  rw [← integral_inter_add_sdiff hn hint]
  calc
    _ ≤ Real.pi * (B * Real.exp (-M)) + (2 * B) * r⁻¹ +
        (2 * C₃) * E₀ := add_le_add hb hfar
    _ ≤ (Real.pi * B) * E + (2 * B) * E + (2 * C₃) * E := by
      rw [← mul_assoc]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hE₁ (by positivity))
        (mul_le_mul_of_nonneg_left hE₃ (by positivity))) (mul_le_mul_of_nonneg_left hE₂ (by positivity))
    _ = _ := by dsimp [E, E₀]; ring

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
