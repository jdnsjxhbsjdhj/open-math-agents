import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

-- Credit: @bigdegenenergy

/-!
Proof of the classical Rankin-Selberg mean-square bound
`sum_{n=1}^N ‖(qExpansion 1 ModularForm.discriminant).coeff n‖ ^ 2 <= C * N ^ 12`
via Parseval's identity on `[0, 1]` and `CuspFormClass.exists_bound`.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

open Complex ModularForm MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Real ModularForm MatrixGroups

private lemma fourierCoeffOn_discriminant {y : ℝ} (hy : 0 < y) (n : ℕ) :
    fourierCoeffOn (zero_lt_one)
      (fun u : ℝ => ModularForm.discriminant ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩)
      (n : ℤ) =
      Complex.exp (-(2 * ↑π * (n : ℂ) * (y : ℂ))) *
        (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n := by
  have h1 := ModularFormClass.qExpansion_coeff_eq_intervalIntegral
    (f := CuspForm.discriminant) one_pos one_mem_strictPeriods_SL n hy
  rw [CuspForm.coe_discriminant] at h1
  rw [fourierCoeffOn_eq_integral, h1]
  simp only [Complex.ofReal_one, div_one, sub_zero, one_smul, one_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [smul_eq_mul, fourier_coe_apply]
  have hq : 1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * I) ^ n =
      Complex.exp (2 * ↑π * (n : ℂ) * (y : ℂ)) *
        Complex.exp (2 * ↑π * I * ((-(n : ℤ) : ℤ) : ℂ) * (u : ℂ) / (((1 : ℝ) - (0 : ℝ) : ℝ) : ℂ)) := by
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, one_div, ← Complex.exp_neg,
      ← Complex.exp_add]
    congr 1
    simp only [sub_zero, Complex.ofReal_one, div_one, Int.cast_neg, Int.cast_natCast]
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    have hmul : 2 * ↑π * I * ((u : ℂ) + (y : ℂ) * I) =
        2 * ↑π * I * (u : ℂ) + 2 * ↑π * (y : ℂ) * I ^ 2 := by ring
    rw [hmul, hI2]
    ring
  rw [hq]
  have hcancel : Complex.exp (-(2 * ↑π * (n : ℂ) * (y : ℂ))) *
      Complex.exp (2 * ↑π * (n : ℂ) * (y : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  set E : ℂ := Complex.exp (2 * ↑π * I * ((-(n : ℤ) : ℤ) : ℂ) * (u : ℂ) / (((1 : ℝ) - (0 : ℝ) : ℝ) : ℂ))
  calc E * ModularForm.discriminant ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩
      = 1 * (E * ModularForm.discriminant ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩) := (one_mul _).symm
    _ = (Complex.exp (-(2 * ↑π * (n : ℂ) * (y : ℂ))) *
          Complex.exp (2 * ↑π * (n : ℂ) * (y : ℂ))) *
          (E * ModularForm.discriminant ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩) := by rw [hcancel]
    _ = Complex.exp (-(2 * ↑π * (n : ℂ) * (y : ℂ))) *
          (Complex.exp (2 * ↑π * (n : ℂ) * (y : ℂ)) * E *
          ModularForm.discriminant ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩) := by ring

private lemma norm_sq_fourierCoeffOn_discriminant {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ‖fourierCoeffOn (zero_lt_one)
      (fun u : ℝ => ModularForm.discriminant ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩)
      (n : ℤ)‖ ^ 2 =
      Real.exp (-4 * π * (n : ℝ) * y) *
        ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ^ 2 := by
  rw [fourierCoeffOn_discriminant hy n, norm_mul, mul_pow]
  congr 1
  have hexp : Complex.exp (-(2 * ↑π * (n : ℂ) * (y : ℂ))) =
      ((Real.exp (-(2 * π * (n : ℝ) * y)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq,
    ← Real.exp_add]
  congr 1
  ring

private lemma continuous_slice {y : ℝ} (hy : 0 < y) :
    Continuous (fun u : ℝ => ModularForm.discriminant ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩) := by
  have h1 : Continuous (fun u : ℝ => (⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩ : ℍ)) :=
    UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (Complex.continuous_ofReal.add continuous_const)
  exact CuspForm.discriminant.holo'.continuous.comp h1

theorem rankin_selberg_mean_square :
    OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  obtain ⟨M, hM⟩ := CuspFormClass.exists_bound CuspForm.discriminant
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  refine ⟨M' ^ 2 * Real.exp (4 * π), fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set y : ℝ := 1 / (N : ℝ)
  have hy : 0 < y := one_div_pos.mpr hN_pos
  let f : ℝ → ℂ := fun u => ModularForm.discriminant ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩
  have hf_cont : Continuous f := continuous_slice hy
  have hpt_norm : ∀ x : ℝ, ‖f x‖ ≤ M' * (N : ℝ) ^ 6 := by
    intro x
    let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩
    have him : τ.im = y := by simp [τ]
    have h1 : ‖f x‖ ≤ M / y ^ ((12 : ℤ) / 2 : ℝ) := by
      have := hM τ
      rw [CuspForm.coe_discriminant, him] at this
      exact this
    have h1' : ‖f x‖ ≤ M' / y ^ (6 : ℕ) := by
      have hexp : y ^ ((12 : ℤ) / 2 : ℝ) = y ^ (6 : ℕ) := by
        rw [show ((12 : ℤ) / 2 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hexp] at h1
      exact h1.trans (div_le_div_of_nonneg_right (le_max_left M 0) (pow_nonneg hy.le 6))
    have hdiv : M' / y ^ (6 : ℕ) = M' * (N : ℝ) ^ 6 := by
      dsimp [y]
      rw [one_div, inv_pow, div_inv_eq_mul]
    rwa [hdiv] at h1'
  have hpt : ∀ x : ℝ, ‖f x‖ ^ 2 ≤ M' ^ 2 * (N : ℝ) ^ 12 := by
    intro x
    have h3 : ‖f x‖ ^ 2 ≤ (M' * (N : ℝ) ^ 6) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hpt_norm x) 2
    have h4 : (M' * (N : ℝ) ^ 6) ^ 2 = M' ^ 2 * (N : ℝ) ^ 12 := by ring
    linarith
  have hL2 : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    MemLp.of_bound hf_cont.aestronglyMeasurable (M' * (N : ℝ) ^ 6)
      (Filter.Eventually.of_forall hpt_norm)
  have hparseval := hasSum_sq_fourierCoeffOn zero_lt_one hL2
  have hsum_le_int :
      ∑ n ∈ Finset.Icc 1 N, ‖fourierCoeffOn zero_lt_one f (n : ℤ)‖ ^ 2 ≤
        ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
    have hfin : ∑ i ∈ (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)), ‖fourierCoeffOn zero_lt_one f i‖ ^ 2 ≤
        ((1 : ℝ) - 0)⁻¹ • ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 :=
      sum_le_hasSum ((Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ))) (fun _ _ => sq_nonneg _) hparseval
    rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)] at hfin
    simpa only [sub_zero, inv_one, one_smul] using hfin
  have hint_le : ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 ≤ M' ^ 2 * (N : ℝ) ^ 12 := by
    have hcont_sq : Continuous (fun x : ℝ => ‖f x‖ ^ 2) := hf_cont.norm.pow 2
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (hcont_sq.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)
      (fun x _ => hpt x)
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hmono
  have hlower :
      Real.exp (-4 * π) *
        ∑ n ∈ Finset.Icc 1 N, ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N, ‖fourierCoeffOn zero_lt_one f (n : ℤ)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [norm_sq_fourierCoeffOn_discriminant hy n]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hny : (n : ℝ) * y ≤ 1 := by
      dsimp [y]
      rw [mul_one_div, div_le_one hN_pos]
      exact hn_le
    have hpi : 0 < π := Real.pi_pos
    nlinarith
  have hcomb :
      Real.exp (-4 * π) *
        ∑ n ∈ Finset.Icc 1 N, ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ^ 2 ≤
        M' ^ 2 * (N : ℝ) ^ 12 :=
    hlower.trans (hsum_le_int.trans hint_le)
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (4 * π)).le
  have hcancel : Real.exp (4 * π) * Real.exp (-4 * π) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hlhs : Real.exp (4 * π) *
      (Real.exp (-4 * π) *
        ∑ n ∈ Finset.Icc 1 N, ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ^ 2 := by
    rw [← mul_assoc, hcancel, one_mul]
  rw [hlhs] at hmul
  linarith

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.rankin_selberg_mean_square
