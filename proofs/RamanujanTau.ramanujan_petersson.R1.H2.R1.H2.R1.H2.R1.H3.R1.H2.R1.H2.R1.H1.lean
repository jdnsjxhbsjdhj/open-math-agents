import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries

-- Credit: @bigdegenenergy

/-!
Unconditional proof of `H1` for the Hecke-Mellin reduction of
`L(s, Delta x Sym^(2m - 1) Delta)` (`m >= 2`).

Proof outline:
1. From Mathlib's cusp form bound `CuspFormClass.qExpansion_isBigO CuspForm.discriminant`,
   the Satake roots `satakeAlpha p` and `satakeBeta p` satisfy `O(p ^ 6)`, yielding a
   polynomial coefficient bound `‖rs1OddCoeff m n‖ <= n ^ E` for every `m >= 2` and `n : ℕ`.
2. For any `a > 0`, `n ^ E * exp (-a * n)` is summable by `Real.pow_div_factorial_le_exp`
   and geometric series comparison.
3. By `continuousOn_tsum`, the Laplace-theta series `Φ_m(t) = ∑' n, b_m(n) * exp (-n * t)`
   is continuous on `(0, infinity)`.
4. For `t >= 1` and `n >= 1`, `n * t >= n / 2 + t / 2` gives `‖Φ_m(t)‖ <= C * exp (-t / 2)`.
5. For `Re(s) > E + 2`, `MeasureTheory.integral_tsum_of_summable_integral_norm` and
   `Complex.integral_cpow_mul_exp_neg_mul_Ioi` establish the Mellin identity
   `Gamma(s) * LSeries (b m) s = ∫ t in Ioi 0, t ^ (s - 1) * Φ_m(t)`.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

open Complex Filter Asymptotics UpperHalfPlane ModularForm MeasureTheory Set
open scoped Topology ModularForm MatrixGroups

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

private noncomputable def geomSeries (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => z ^ k

private noncomputable def rs1OddLocalSeries (m p : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
    geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (1 - i) *
      satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j))

private noncomputable def rs1OddCoeff (m n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, (rs1OddLocalSeries m p).coeff (n.factorization p)

private noncomputable def thetaSeries (m : ℕ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, rs1OddCoeff m n * Complex.exp (-((n : ℂ) * (t : ℂ)))

/- Section 1: Polynomial bound on `rs1OddCoeff m n` from Hecke's cusp form bound. -/

private lemma hecke_bound_discriminant :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ≤ M * (n : ℝ) ^ 6 := by
  have hbig : (fun n : ℕ => (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (6 : ℝ) := by
    have h0 := CuspFormClass.qExpansion_isBigO CuspForm.discriminant
    rw [Subgroup.strictWidthInfty_SL2Z] at h0
    have h12 : ((12 : ℝ) / 2) = 6 := by norm_num
    simpa [CuspForm.coe_discriminant, h12] using h0
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  let finMax : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩ fun n =>
    ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖
  refine ⟨max 1 (max C finMax), le_max_left _ _, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hn)
  by_cases hge : N ≤ n
  · have h1 := hN n hge
    have hrpow : ‖(n : ℝ) ^ (6 : ℝ)‖ = (n : ℝ) ^ 6 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow] at h1
    have hC_le : C ≤ max 1 (max C finMax) := (le_max_left C finMax).trans (le_max_right _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
  · have hlt : n < N + 1 := by omega
    have hle_fin : ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ≤ finMax :=
      Finset.le_sup' (f := fun k => ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff k‖)
        (Finset.mem_range.mpr hlt)
    have hf_le : finMax ≤ max 1 (max C finMax) := (le_max_right C finMax).trans (le_max_right _ _)
    have hM_nn : 0 ≤ max 1 (max C finMax) := le_trans zero_le_one (le_max_left _ _)
    calc ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖
        ≤ finMax := hle_fin
      _ ≤ max 1 (max C finMax) := hf_le
      _ = max 1 (max C finMax) * 1 := (mul_one _).symm
      _ ≤ max 1 (max C finMax) * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_left hpow_ge1 hM_nn

private lemma satake_norm_bound {M : ℝ} (hM : 1 ≤ M)
    (hhecke : ∀ n : ℕ, 1 ≤ n →
      ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ≤ M * (n : ℝ) ^ 6)
    {p : ℕ} (hp : 1 ≤ p) :
    ‖satakeAlpha p‖ ≤ M * (p : ℝ) ^ 6 ∧ ‖satakeBeta p‖ ≤ M * (p : ℝ) ^ 6 := by
  set t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  set P : ℝ := (p : ℝ) ^ 11
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hP_nn : 0 ≤ P := pow_nonneg (by linarith) 11
  have ht_le : |t| ≤ M * (p : ℝ) ^ 6 :=
    (Complex.abs_re_le_norm _).trans (hhecke p hp)
  have hP_le : P ≤ (M * (p : ℝ) ^ 6) ^ 2 := by
    have hp11 : (p : ℝ) ^ 11 ≤ (p : ℝ) ^ 12 := pow_le_pow_right₀ hp1 (by norm_num)
    have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
    have h12 : (p : ℝ) ^ 12 = ((p : ℝ) ^ 6) ^ 2 := by ring
    dsimp [P]
    rw [mul_pow]
    nlinarith [sq_nonneg ((p : ℝ) ^ 6)]
  by_cases h : 4 * P ≤ t ^ 2
  · have hsq_le : Real.sqrt (t ^ 2 - 4 * P) ≤ |t| := by
      have h1 : t ^ 2 - 4 * P ≤ t ^ 2 := by linarith
      calc Real.sqrt (t ^ 2 - 4 * P)
          ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt h1
        _ = |t| := Real.sqrt_sq_eq_abs t
    have hsq_nn : 0 ≤ Real.sqrt (t ^ 2 - 4 * P) := Real.sqrt_nonneg _
    constructor
    · dsimp [satakeAlpha]
      rw [if_pos h, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |(t + Real.sqrt (t ^ 2 - 4 * P)) / 2| ≤ (|t| + Real.sqrt (t ^ 2 - 4 * P)) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_add_le t (Real.sqrt (t ^ 2 - 4 * P))
        rw [abs_of_nonneg hsq_nn] at this
        linarith
      linarith
    · dsimp [satakeBeta]
      rw [if_pos h, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |(t - Real.sqrt (t ^ 2 - 4 * P)) / 2| ≤ (|t| + Real.sqrt (t ^ 2 - 4 * P)) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_sub t (Real.sqrt (t ^ 2 - 4 * P))
        rw [abs_of_nonneg hsq_nn] at this
        linarith
      linarith
  · have hlt : t ^ 2 < 4 * P := not_le.mp h
    have hsq_eq : (Real.sqrt (4 * P - t ^ 2)) ^ 2 = 4 * P - t ^ 2 := Real.sq_sqrt (by linarith)
    have hM_pos : 0 ≤ M * (p : ℝ) ^ 6 := by positivity
    constructor
    · dsimp [satakeAlpha]
      rw [if_neg h]
      have hnorm_sq : ‖(⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 = P := by
        have h1 := Complex.sq_norm (⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)
        change ‖(⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 =
          (t / 2) * (t / 2) + (Real.sqrt (4 * P - t ^ 2) / 2) * (Real.sqrt (4 * P - t ^ 2) / 2) at h1
        nlinarith [hsq_eq]
      nlinarith [norm_nonneg (⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ), hnorm_sq, hP_le]
    · dsimp [satakeBeta]
      rw [if_neg h]
      have hnorm_sq : ‖(⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 = P := by
        have h1 := Complex.sq_norm (⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)
        change ‖(⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 =
          (t / 2) * (t / 2) + (-Real.sqrt (4 * P - t ^ 2) / 2) * (-Real.sqrt (4 * P - t ^ 2) / 2) at h1
        nlinarith [hsq_eq]
      nlinarith [norm_nonneg (⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ), hnorm_sq, hP_le]

private lemma prod_geomSeries_norm_le {ι : Type*} (s : Finset ι) (w : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ a ∈ s, ‖w a‖ ≤ B) (k : ℕ) :
    ‖(∏ a ∈ s, geomSeries (w a)).coeff k‖ ≤ ((k + 1 : ℕ) : ℝ) ^ s.card * B ^ k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [PowerSeries.coeff_one, hk, pow_nonneg hB]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, PowerSeries.coeff_mul]
    calc ‖∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            (geomSeries (w a)).coeff ab.1 * (∏ x ∈ s, geomSeries (w x)).coeff ab.2‖
        ≤ ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            ‖(geomSeries (w a)).coeff ab.1 * (∏ x ∈ s, geomSeries (w x)).coeff ab.2‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k, ((k + 1 : ℕ) : ℝ) ^ s.card * B ^ k := by
          refine Finset.sum_le_sum fun ab hab => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          rw [norm_mul]
          have h1 : ‖(geomSeries (w a)).coeff ab.1‖ ≤ B ^ ab.1 := by
            dsimp [geomSeries]
            rw [PowerSeries.coeff_mk, norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hw a (Finset.mem_insert_self a s)) ab.1
          have h2 : ‖(∏ x ∈ s, geomSeries (w x)).coeff ab.2‖ ≤
              ((ab.2 + 1 : ℕ) : ℝ) ^ s.card * B ^ ab.2 :=
            ih (fun x hx => hw x (Finset.mem_insert_of_mem hx)) ab.2
          have h3 : ((ab.2 + 1 : ℕ) : ℝ) ^ s.card ≤ ((k + 1 : ℕ) : ℝ) ^ s.card := by
            apply pow_le_pow_left₀ (Nat.cast_nonneg _)
            exact_mod_cast (by omega : ab.2 + 1 ≤ k + 1)
          have h4 : B ^ ab.1 * (((ab.2 + 1 : ℕ) : ℝ) ^ s.card * B ^ ab.2) =
              ((ab.2 + 1 : ℕ) : ℝ) ^ s.card * B ^ k := by
            rw [← hab, pow_add]; ring
          calc ‖(geomSeries (w a)).coeff ab.1‖ * ‖(∏ x ∈ s, geomSeries (w x)).coeff ab.2‖
              ≤ B ^ ab.1 * (((ab.2 + 1 : ℕ) : ℝ) ^ s.card * B ^ ab.2) :=
                mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hB _)
            _ = ((ab.2 + 1 : ℕ) : ℝ) ^ s.card * B ^ k := h4
            _ ≤ ((k + 1 : ℕ) : ℝ) ^ s.card * B ^ k :=
                mul_le_mul_of_nonneg_right h3 (pow_nonneg hB _)
      _ = ((k + 1 : ℕ) : ℝ) ^ (s.card + 1) * B ^ k := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, pow_succ']
          ring

private lemma nat_succ_le_two_pow {k : ℕ} (hk : 1 ≤ k) : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m' =>
      have h1 := ih (Nat.succ_pos m')
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m' + 1) := one_le_pow₀ (by norm_num)
      push_cast at h1 ⊢
      rw [pow_succ]
      linarith

private lemma real_le_two_pow_nat (x : ℝ) : ∃ E : ℕ, x ≤ (2 : ℝ) ^ E := by
  refine ⟨Nat.ceil (max x 1), ?_⟩
  have h1 : x ≤ (Nat.ceil (max x 1) : ℝ) := (le_max_left x 1).trans (Nat.le_ceil _)
  have h2 : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith
  exact h1.trans (h2 _)

private lemma rs1Odd_poly_bound {m : ℕ} (hm : 2 ≤ m) :
    ∃ E : ℕ, ∀ n : ℕ, ‖rs1OddCoeff m n‖ ≤ (n : ℝ) ^ E := by
  obtain ⟨M, hM, hhecke⟩ := hecke_bound_discriminant
  set D : ℕ := 4 * m
  set A : ℝ := (2 : ℝ) ^ D * M ^ (2 * m)
  obtain ⟨E_A, hEA⟩ := real_le_two_pow_nat A
  set expNat : ℕ := E_A + 12 * m
  refine ⟨expNat, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp [rs1OddCoeff]
  · dsimp [rs1OddCoeff]
    rw [if_neg hn, norm_prod]
    have hfactor : ∀ p ∈ n.primeFactors,
        ‖(rs1OddLocalSeries m p).coeff (n.factorization p)‖ ≤
          ((p ^ n.factorization p : ℕ) : ℝ) ^ expNat := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hk_pos : 1 ≤ n.factorization p :=
        Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hp_prime hn
          (Nat.dvd_of_mem_primeFactors hp))
      have hsat := satake_norm_bound hM hhecke hp_prime.one_le
      set B : ℝ := M ^ (2 * m) * (p : ℝ) ^ (12 * m)
      have hB_nn : 0 ≤ B := by positivity
      let w : ℕ × ℕ → ℂ := fun ij =>
        satakeAlpha p ^ ij.1 * satakeBeta p ^ (1 - ij.1) *
          satakeAlpha p ^ ij.2 * satakeBeta p ^ (2 * m - 1 - ij.2)
      have hlocal_eq : rs1OddLocalSeries m p =
          ∏ ij ∈ Finset.range 2 ×ˢ Finset.range (2 * m), geomSeries (w ij) := by
        dsimp [rs1OddLocalSeries, w]
        rw [Finset.prod_product]
      have hw : ∀ ij ∈ Finset.range 2 ×ˢ Finset.range (2 * m), ‖w ij‖ ≤ B := by
        intro ij hij
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
        have hi_le : ij.1 ≤ 1 := by omega
        have hj_le : ij.2 ≤ 2 * m - 1 := by omega
        dsimp [w]
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
        set U : ℝ := M * (p : ℝ) ^ 6
        have hU_nn : 0 ≤ U := by positivity
        have h1 : ‖satakeAlpha p‖ ^ ij.1 ≤ U ^ ij.1 :=
          pow_le_pow_left₀ (norm_nonneg _) hsat.1 _
        have h2 : ‖satakeBeta p‖ ^ (1 - ij.1) ≤ U ^ (1 - ij.1) :=
          pow_le_pow_left₀ (norm_nonneg _) hsat.2 _
        have h3 : ‖satakeAlpha p‖ ^ ij.2 ≤ U ^ ij.2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsat.1 _
        have h4 : ‖satakeBeta p‖ ^ (2 * m - 1 - ij.2) ≤ U ^ (2 * m - 1 - ij.2) :=
          pow_le_pow_left₀ (norm_nonneg _) hsat.2 _
        have hprod12 : ‖satakeAlpha p‖ ^ ij.1 * ‖satakeBeta p‖ ^ (1 - ij.1) ≤ U ^ 1 := by
          calc ‖satakeAlpha p‖ ^ ij.1 * ‖satakeBeta p‖ ^ (1 - ij.1)
              ≤ U ^ ij.1 * U ^ (1 - ij.1) := mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = U ^ (ij.1 + (1 - ij.1)) := (pow_add _ _ _).symm
            _ = U ^ 1 := by rw [Nat.add_sub_of_le hi_le]
        have hprod34 : ‖satakeAlpha p‖ ^ ij.2 * ‖satakeBeta p‖ ^ (2 * m - 1 - ij.2) ≤
            U ^ (2 * m - 1) := by
          calc ‖satakeAlpha p‖ ^ ij.2 * ‖satakeBeta p‖ ^ (2 * m - 1 - ij.2)
              ≤ U ^ ij.2 * U ^ (2 * m - 1 - ij.2) :=
                mul_le_mul h3 h4 (by positivity) (by positivity)
            _ = U ^ (ij.2 + (2 * m - 1 - ij.2)) := (pow_add _ _ _).symm
            _ = U ^ (2 * m - 1) := by rw [Nat.add_sub_of_le hj_le]
        calc ‖satakeAlpha p‖ ^ ij.1 * ‖satakeBeta p‖ ^ (1 - ij.1) *
              ‖satakeAlpha p‖ ^ ij.2 * ‖satakeBeta p‖ ^ (2 * m - 1 - ij.2)
            = (‖satakeAlpha p‖ ^ ij.1 * ‖satakeBeta p‖ ^ (1 - ij.1)) *
              (‖satakeAlpha p‖ ^ ij.2 * ‖satakeBeta p‖ ^ (2 * m - 1 - ij.2)) := by ring
          _ ≤ U ^ 1 * U ^ (2 * m - 1) :=
              mul_le_mul hprod12 hprod34 (by positivity) (by positivity)
          _ = U ^ (1 + (2 * m - 1)) := (pow_add _ _ _).symm
          _ = U ^ (2 * m) := by rw [show 1 + (2 * m - 1) = 2 * m by omega]
          _ = B := by dsimp [U, B]; rw [mul_pow, ← pow_mul]; ring
      rw [hlocal_eq]
      have hgeom := prod_geomSeries_norm_le (Finset.range 2 ×ˢ Finset.range (2 * m))
        w hB_nn hw (n.factorization p)
      have hcard : (Finset.range 2 ×ˢ Finset.range (2 * m)).card = D := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
        dsimp [D]; ring
      rw [hcard] at hgeom
      have h2k : ((n.factorization p + 1 : ℕ) : ℝ) ^ D ≤ ((2 : ℝ) ^ D) ^ (n.factorization p) := by
        rw [show ((2 : ℝ) ^ D) ^ (n.factorization p) = ((2 : ℝ) ^ (n.factorization p)) ^ D by
          rw [← pow_mul, mul_comm, pow_mul]]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_succ_le_two_pow hk_pos) D
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hA_le : A ≤ (p : ℝ) ^ E_A := hEA.trans (pow_le_pow_left₀ (by norm_num) hp2 E_A)
      have hprod_le : (2 : ℝ) ^ D * B ≤ (p : ℝ) ^ expNat := by
        have hAB : (2 : ℝ) ^ D * B = A * (p : ℝ) ^ (12 * m) := by dsimp [A, B]; ring
        rw [hAB, show expNat = E_A + 12 * m by rfl, pow_add]
        exact mul_le_mul_of_nonneg_right hA_le (by positivity)
      refine hgeom.trans ?_
      calc ((n.factorization p + 1 : ℕ) : ℝ) ^ D * B ^ (n.factorization p)
          ≤ ((2 : ℝ) ^ D) ^ (n.factorization p) * B ^ (n.factorization p) :=
            mul_le_mul_of_nonneg_right h2k (pow_nonneg hB_nn _)
        _ = ((2 : ℝ) ^ D * B) ^ (n.factorization p) := (mul_pow _ _ _).symm
        _ ≤ ((p : ℝ) ^ expNat) ^ (n.factorization p) :=
            pow_le_pow_left₀ (by positivity) hprod_le _
        _ = ((p ^ n.factorization p : ℕ) : ℝ) ^ expNat := by
            rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]
    refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfactor).trans_eq ?_
    calc ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ expNat
        = (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ)) ^ expNat :=
          Finset.prod_pow _ _ _
      _ = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) ^ expNat := by
          rw [Nat.cast_prod]
      _ = (n : ℝ) ^ expNat := by
          have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
            rw [← Nat.support_factorization]
            exact Nat.prod_factorization_pow_eq_self hn
          rw [hprod]

/- Section 2: Exponential summability, continuity on `(0, infinity)`, and tail decay. -/

private lemma norm_exp_neg_nat_mul (n : ℕ) (t : ℝ) :
    ‖Complex.exp (-((n : ℂ) * (t : ℂ)))‖ = Real.exp (-((n : ℝ) * t)) := by
  rw [Complex.norm_exp]
  simp

private lemma summable_nat_pow_mul_exp (E : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => (n : ℝ) ^ E * Real.exp (-a * (n : ℝ))) := by
  set c : ℝ := a / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hgeom : Summable (fun n : ℕ => ((E.factorial : ℝ) / c ^ E) * (Real.exp (-c)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hfact_pos : (0 : ℝ) < (E.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos E)
  have hcE_pos : 0 < c ^ E := pow_pos hc_pos E
  have hle : (c * (n : ℝ)) ^ E / (E.factorial : ℝ) ≤ Real.exp (c * (n : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (n : ℝ)) (by positivity) E
  have hpow : (n : ℝ) ^ E ≤ ((E.factorial : ℝ) / c ^ E) * Real.exp (c * (n : ℝ)) := by
    rw [mul_pow] at hle
    have h1 : c ^ E * (n : ℝ) ^ E ≤ Real.exp (c * (n : ℝ)) * (E.factorial : ℝ) :=
      (div_le_iff₀ hfact_pos).mp hle
    have h2 : (n : ℝ) ^ E ≤ ((E.factorial : ℝ) * Real.exp (c * (n : ℝ))) / c ^ E :=
      (le_div_iff₀ hcE_pos).mpr (by linarith)
    linarith [show ((E.factorial : ℝ) * Real.exp (c * (n : ℝ))) / c ^ E =
      ((E.factorial : ℝ) / c ^ E) * Real.exp (c * (n : ℝ)) by ring]
  have hexp_mul : Real.exp (c * (n : ℝ)) * Real.exp (-a * (n : ℝ)) = (Real.exp (-c)) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    dsimp [c]
    ring
  calc (n : ℝ) ^ E * Real.exp (-a * (n : ℝ))
      ≤ (((E.factorial : ℝ) / c ^ E) * Real.exp (c * (n : ℝ))) * Real.exp (-a * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = ((E.factorial : ℝ) / c ^ E) * (Real.exp (-c)) ^ n := by rw [mul_assoc, hexp_mul]

private lemma thetaSeries_summable {m E : ℕ} (hE : ∀ n : ℕ, ‖rs1OddCoeff m n‖ ≤ (n : ℝ) ^ E)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => rs1OddCoeff m n * Complex.exp (-((n : ℂ) * (t : ℂ)))) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_nat_pow_mul_exp E ht)
  rw [norm_mul, norm_exp_neg_nat_mul]
  have heq : -((n : ℝ) * t) = -t * (n : ℝ) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hE n) (Real.exp_pos _).le

private lemma thetaSeries_continuousOn {m E : ℕ} (hE : ∀ n : ℕ, ‖rs1OddCoeff m n‖ ≤ (n : ℝ) ^ E) :
    ContinuousOn (thetaSeries m) (Set.Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  set δ : ℝ := t₀ / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hcont_Ioi : ContinuousOn (thetaSeries m) (Set.Ioi δ) := by
    refine continuousOn_tsum (u := fun n : ℕ => (n : ℝ) ^ E * Real.exp (-δ * (n : ℝ)))
      (fun n => ?_) (summable_nat_pow_mul_exp E hδ_pos) (fun n t ht => ?_)
    · exact (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal).neg)).continuousOn
    · have ht_gt : δ < t := ht
      rw [norm_mul, norm_exp_neg_nat_mul]
      have hexp_le : Real.exp (-((n : ℝ) * t)) ≤ Real.exp (-δ * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc ‖rs1OddCoeff m n‖ * Real.exp (-((n : ℝ) * t))
          ≤ (n : ℝ) ^ E * Real.exp (-((n : ℝ) * t)) :=
            mul_le_mul_of_nonneg_right (hE n) (Real.exp_pos _).le
        _ ≤ (n : ℝ) ^ E * Real.exp (-δ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hmem : Set.Ioi δ ∈ 𝓝 t₀ := Ioi_mem_nhds (by dsimp [δ]; linarith)
  exact (hcont_Ioi.continuousAt hmem).continuousWithinAt

private lemma thetaSeries_tail_bound {m E : ℕ} (hE : ∀ n : ℕ, ‖rs1OddCoeff m n‖ ≤ (n : ℝ) ^ E) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖thetaSeries m t‖ ≤ C * Real.exp (-t / 2) := by
  have hsum_half : Summable (fun n : ℕ => (n : ℝ) ^ E * Real.exp (-(1 / 2 : ℝ) * (n : ℝ))) :=
    summable_nat_pow_mul_exp E (by norm_num)
  refine ⟨∑' n : ℕ, (n : ℝ) ^ E * Real.exp (-(1 / 2 : ℝ) * (n : ℝ)), fun t ht => ?_⟩
  have ht_pos : 0 < t := by linarith
  have hsum_norm : Summable (fun n : ℕ =>
      ‖rs1OddCoeff m n * Complex.exp (-((n : ℂ) * (t : ℂ)))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_nat_pow_mul_exp E ht_pos)
    rw [norm_mul, norm_exp_neg_nat_mul]
    have heq : -((n : ℝ) * t) = -t * (n : ℝ) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hE n) (Real.exp_pos _).le
  have hle_term : ∀ n : ℕ,
      ‖rs1OddCoeff m n * Complex.exp (-((n : ℂ) * (t : ℂ)))‖ ≤
        ((n : ℝ) ^ E * Real.exp (-(1 / 2 : ℝ) * (n : ℝ))) * Real.exp (-t / 2) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [rs1OddCoeff, ↓reduceIte, zero_mul, norm_zero]
      positivity
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [norm_mul, norm_exp_neg_nat_mul, mul_assoc, ← Real.exp_add]
      have hexp_le : Real.exp (-((n : ℝ) * t)) ≤ Real.exp (-(1 / 2 : ℝ) * (n : ℝ) + -t / 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      calc ‖rs1OddCoeff m n‖ * Real.exp (-((n : ℝ) * t))
          ≤ (n : ℝ) ^ E * Real.exp (-((n : ℝ) * t)) :=
            mul_le_mul_of_nonneg_right (hE n) (Real.exp_pos _).le
        _ ≤ (n : ℝ) ^ E * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) + -t / 2) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
  calc ‖thetaSeries m t‖
      ≤ ∑' n : ℕ, ‖rs1OddCoeff m n * Complex.exp (-((n : ℂ) * (t : ℂ)))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, ((n : ℝ) ^ E * Real.exp (-(1 / 2 : ℝ) * (n : ℝ))) * Real.exp (-t / 2) :=
        hsum_norm.tsum_le_tsum hle_term (hsum_half.mul_right _)
    _ = (∑' n : ℕ, (n : ℝ) ^ E * Real.exp (-(1 / 2 : ℝ) * (n : ℝ))) * Real.exp (-t / 2) :=
        tsum_mul_right

/- Section 3: Right-half-plane Mellin identity. -/

private lemma integrableOn_cpow_mul_exp_neg_nat_mul {s : ℂ} (hs : 0 < s.re) {n : ℕ}
    (hn : 1 ≤ n) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) * (t : ℂ))))
      (Set.Ioi (0 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbase : MellinConvergent (fun x : ℝ => Complex.exp (-(x : ℂ))) s := by
    rw [MellinConvergent]
    have h0 := Complex.GammaIntegral_convergent hs
    refine h0.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]
  have hscaled := (MellinConvergent.comp_mul_left (f := fun x : ℝ => Complex.exp (-(x : ℂ)))
    (s := s) hn_pos).mpr hbase
  refine hscaled.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]

private lemma integral_norm_cpow_mul_exp_neg_nat_mul {s : ℂ} (hs : 0 < s.re) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) * (t : ℂ)))‖ =
      (n : ℝ) ^ (-s.re) * ‖Complex.Gamma (s.re : ℂ)‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let g : ℝ → ℝ := fun t => t ^ (s.re - 1) * Real.exp (-((n : ℝ) * t))
  have hnorm_eq : Set.EqOn
      (fun t : ℝ => ‖(t : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) * (t : ℂ)))‖)
      g (Set.Ioi (0 : ℝ)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    dsimp [g]
    rw [norm_mul, norm_exp_neg_nat_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
      Complex.sub_re, Complex.one_re]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hnorm_eq]
  have hofReal_eq : Set.EqOn (fun t : ℝ => (g t : ℂ))
      (fun t : ℝ => (t : ℂ) ^ ((s.re : ℂ) - 1) * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    dsimp [g]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht_pos.le, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_exp, Complex.ofReal_neg]
  have hC_int : ((∫ t : ℝ in Set.Ioi (0 : ℝ), g t : ℝ) : ℂ) =
      (1 / ((n : ℝ) : ℂ)) ^ (s.re : ℂ) * Complex.Gamma (s.re : ℂ) := by
    rw [← integral_complex_ofReal, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hofReal_eq]
    simpa [Complex.ofReal_mul] using
      Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (s.re : ℂ)) (r := (n : ℝ))
        (by simpa using hs) hn_pos
  have hnn : 0 ≤ ∫ t : ℝ in Set.Ioi (0 : ℝ), g t := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    dsimp [g]
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  have hnorm_lhs : ‖((∫ t : ℝ in Set.Ioi (0 : ℝ), g t : ℝ) : ℂ)‖ =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), g t := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [← hnorm_lhs, hC_int, norm_mul]
  congr 1
  have h1n_pos : 0 < 1 / (n : ℝ) := div_pos zero_lt_one hn_pos
  have hcast : (1 / ((n : ℝ) : ℂ)) = ((1 / (n : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos h1n_pos, Complex.ofReal_re, one_div,
    Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]

private lemma mellin_identity {m E : ℕ} (hE : ∀ n : ℕ, ‖rs1OddCoeff m n‖ ≤ (n : ℝ) ^ E) :
    ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re →
      Complex.Gamma s * LSeries (rs1OddCoeff m) s =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * thetaSeries m t := by
  refine ⟨(E : ℝ) + 2, fun s hs => ?_⟩
  have hs_pos : 0 < s.re := by
    have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    linarith
  let F : ℕ → ℝ → ℂ := fun n t =>
    (t : ℂ) ^ (s - 1) * (rs1OddCoeff m n * Complex.exp (-((n : ℂ) * (t : ℂ))))
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi (0 : ℝ)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have hzero : F 0 = 0 := by funext t; simp [F, rs1OddCoeff]
      rw [hzero]
      exact integrableOn_zero
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hbase := integrableOn_cpow_mul_exp_neg_nat_mul hs_pos hn1
      have hmul : IntegrableOn
          (fun t : ℝ => rs1OddCoeff m n * ((t : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) * (t : ℂ)))))
          (Set.Ioi (0 : ℝ)) := hbase.const_mul (rs1OddCoeff m n)
      refine hmul.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp [F]
      ring
  have hF_sum : Summable fun n : ℕ => ∫ t : ℝ in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    have hdom : Summable fun n : ℕ => ‖Complex.Gamma (s.re : ℂ)‖ * (n : ℝ) ^ ((E : ℝ) - s.re) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    refine Summable.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hdom
    by_cases hn : n = 0
    · subst hn
      have hzero : (fun t : ℝ => ‖F 0 t‖) = fun _ => 0 := by funext t; simp [F, rs1OddCoeff]
      rw [hzero, MeasureTheory.integral_zero]
      have hneg : ((E : ℝ) - s.re) ≠ 0 := by linarith
      simp [Real.zero_rpow hneg]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hnorm_rew : (fun t : ℝ => ‖F n t‖) = fun t : ℝ =>
          ‖rs1OddCoeff m n‖ * ‖(t : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) * (t : ℂ)))‖ := by
        funext t
        dsimp [F]
        rw [show (t : ℂ) ^ (s - 1) * (rs1OddCoeff m n * Complex.exp (-((n : ℂ) * (t : ℂ)))) =
          rs1OddCoeff m n * ((t : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) * (t : ℂ)))) by ring,
          norm_mul]
      rw [hnorm_rew, MeasureTheory.integral_const_mul,
        integral_norm_cpow_mul_exp_neg_nat_mul hs_pos hn1]
      have hpow_eq : (n : ℝ) ^ E * (n : ℝ) ^ (-s.re) = (n : ℝ) ^ ((E : ℝ) - s.re) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos, sub_eq_add_neg]
      calc ‖rs1OddCoeff m n‖ * ((n : ℝ) ^ (-s.re) * ‖Complex.Gamma (s.re : ℂ)‖)
          ≤ (n : ℝ) ^ E * ((n : ℝ) ^ (-s.re) * ‖Complex.Gamma (s.re : ℂ)‖) :=
            mul_le_mul_of_nonneg_right (hE n) (by positivity)
        _ = ‖Complex.Gamma (s.re : ℂ)‖ * ((n : ℝ) ^ E * (n : ℝ) ^ (-s.re)) := by ring
        _ = ‖Complex.Gamma (s.re : ℂ)‖ * (n : ℝ) ^ ((E : ℝ) - s.re) := by rw [hpow_eq]
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpoint : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * thetaSeries m t)
      (fun t : ℝ => ∑' n : ℕ, F n t) (Set.Ioi (0 : ℝ)) := by
    intro t ht
    dsimp [thetaSeries, F]
    rw [← tsum_mul_left]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint, ← htsum_eq]
  have hterm : ∀ n : ℕ,
      ∫ t : ℝ in Set.Ioi (0 : ℝ), F n t = Complex.Gamma s * LSeries.term (rs1OddCoeff m) s n := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have hzero : F 0 = fun _ => 0 := by funext t; simp [F, rs1OddCoeff]
      rw [hzero, MeasureTheory.integral_zero, LSeries.term_zero, mul_zero]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hrew : F n = fun t : ℝ =>
          rs1OddCoeff m n * ((t : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) * (t : ℂ)))) := by
        funext t
        dsimp [F]
        ring
      have hint := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs_pos hn_pos
      simp only [Complex.ofReal_natCast] at hint
      rw [hrew, MeasureTheory.integral_const_mul, hint, LSeries.term_of_ne_zero hn]
      have hdiv_pow : (1 / (n : ℂ)) ^ s = 1 / (n : ℂ) ^ s := by
        rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
          show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
          Complex.div_cpow_ofReal_nonneg zero_le_one (Nat.cast_nonneg n) s]
        simp [Complex.one_cpow]
      rw [hdiv_pow]
      ring
  simp_rw [hterm, tsum_mul_left]
  rfl

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro m hm
  obtain ⟨E, hE⟩ :=
    OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1.rs1Odd_poly_bound
      hm
  exact ⟨
    OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1.thetaSeries_continuousOn
      hE,
    OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1.thetaSeries_tail_bound
      hE,
    OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1.mellin_identity
      hE⟩
