import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @bigdegenenergy

/-!
Unconditional proof of `H1`: summability and uniform `O(1)` tail bound beyond the cutoff
`N = floor(t ^ (-(1 + delta)))` for the Laplace-theta series of
`L(s, Delta x Sym^(2m - 1) Delta)` (`m >= 2`).

Using Hecke's cusp-form bound from Mathlib (`CuspFormClass.qExpansion_isBigO`), we bound the
Satake roots `alpha_p, beta_p` by `M * p ^ 6` and deduce a polynomial bound
`‖b m n‖ <= n ^ E` for every `n >= 1`. Combining `x ^ K * exp (-x) <= K !` with the
convergence of `∑' n, 1 / n ^ 2` gives both summability for every `t > 0` and a uniform
constant upper bound on the tail `n >= N + 1` for all `t in (0, 1]`.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

open Complex Filter Asymptotics UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups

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

noncomputable def rs1OddCoeff (m n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, (rs1OddLocalSeries m p).coeff (n.factorization p)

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

lemma rs1OddCoeff_poly_bound (m : ℕ) :
    ∃ E : ℕ, ∀ n : ℕ, 1 ≤ n → ‖rs1OddCoeff m n‖ ≤ (n : ℝ) ^ E := by
  obtain ⟨M, hM, hhecke⟩ := hecke_bound_discriminant
  let D : ℕ := 4 * m
  let A : ℝ := (2 : ℝ) ^ D * M ^ (2 * m)
  obtain ⟨E0, hE0⟩ := real_le_two_pow_nat A
  let E : ℕ := E0 + 12 * m
  refine ⟨E, fun n hn => ?_⟩
  have hn_ne : n ≠ 0 := by omega
  dsimp [rs1OddCoeff]
  rw [if_neg hn_ne, norm_prod]
  have hfactor : ∀ p ∈ n.primeFactors,
      ‖(rs1OddLocalSeries m p).coeff (n.factorization p)‖ ≤
        ((p ^ n.factorization p : ℕ) : ℝ) ^ E := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp1 : 1 ≤ p := hp_prime.one_le
    have hk_pos : 1 ≤ n.factorization p := by
      have hmem : p ∈ n.factorization.support := by
        simpa [Nat.support_factorization] using hp
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    obtain ⟨hα, hβ⟩ := satake_norm_bound hM hhecke hp1
    let B : ℝ := M ^ (2 * m) * (p : ℝ) ^ (12 * m)
    have hB_nn : 0 ≤ B := by positivity
    have hprod_eq :
        rs1OddLocalSeries m p =
          ∏ ij ∈ Finset.range 2 ×ˢ Finset.range (2 * m),
            geomSeries (satakeAlpha p ^ ij.1 * satakeBeta p ^ (1 - ij.1) *
              satakeAlpha p ^ ij.2 * satakeBeta p ^ (2 * m - 1 - ij.2)) := by
      unfold rs1OddLocalSeries
      rw [Finset.prod_product]
    have hw : ∀ ij ∈ Finset.range 2 ×ˢ Finset.range (2 * m),
        ‖satakeAlpha p ^ ij.1 * satakeBeta p ^ (1 - ij.1) *
          satakeAlpha p ^ ij.2 * satakeBeta p ^ (2 * m - 1 - ij.2)‖ ≤ B := by
      intro ij hij
      have hi : ij.1 < 2 := Finset.mem_range.mp (Finset.mem_product.mp hij).1
      have hj : ij.2 < 2 * m := Finset.mem_range.mp (Finset.mem_product.mp hij).2
      have hsum_exp : ij.1 + (1 - ij.1) + ij.2 + (2 * m - 1 - ij.2) = 2 * m := by omega
      have hR_nn : 0 ≤ M * (p : ℝ) ^ 6 := by positivity
      calc ‖satakeAlpha p ^ ij.1 * satakeBeta p ^ (1 - ij.1) *
              satakeAlpha p ^ ij.2 * satakeBeta p ^ (2 * m - 1 - ij.2)‖
          = ‖satakeAlpha p‖ ^ ij.1 * ‖satakeBeta p‖ ^ (1 - ij.1) *
              ‖satakeAlpha p‖ ^ ij.2 * ‖satakeBeta p‖ ^ (2 * m - 1 - ij.2) := by
            simp only [norm_mul, norm_pow]
        _ ≤ (M * (p : ℝ) ^ 6) ^ ij.1 * (M * (p : ℝ) ^ 6) ^ (1 - ij.1) *
              (M * (p : ℝ) ^ 6) ^ ij.2 * (M * (p : ℝ) ^ 6) ^ (2 * m - 1 - ij.2) := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hα ij.1
            have h2 := pow_le_pow_left₀ (norm_nonneg _) hβ (1 - ij.1)
            have h3 := pow_le_pow_left₀ (norm_nonneg _) hα ij.2
            have h4 := pow_le_pow_left₀ (norm_nonneg _) hβ (2 * m - 1 - ij.2)
            have h12 := mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR_nn _)
            have h123 := mul_le_mul h12 h3 (pow_nonneg (norm_nonneg _) _) (by positivity)
            exact mul_le_mul h123 h4 (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = (M * (p : ℝ) ^ 6) ^ (ij.1 + (1 - ij.1) + ij.2 + (2 * m - 1 - ij.2)) := by
            simp only [← pow_add]
        _ = (M * (p : ℝ) ^ 6) ^ (2 * m) := by rw [hsum_exp]
        _ = B := by dsimp [B]; rw [mul_pow, ← pow_mul]; ring
    have hgeom := prod_geomSeries_norm_le (Finset.range 2 ×ˢ Finset.range (2 * m))
      (fun ij => satakeAlpha p ^ ij.1 * satakeBeta p ^ (1 - ij.1) *
        satakeAlpha p ^ ij.2 * satakeBeta p ^ (2 * m - 1 - ij.2)) hB_nn hw (n.factorization p)
    rw [← hprod_eq] at hgeom
    have hcard : (Finset.range 2 ×ˢ Finset.range (2 * m)).card = D := by
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
      dsimp [D]
      ring
    rw [hcard] at hgeom
    have h2k : ((n.factorization p + 1 : ℕ) : ℝ) ^ D ≤ ((2 : ℝ) ^ D) ^ (n.factorization p) := by
      calc ((n.factorization p + 1 : ℕ) : ℝ) ^ D
          ≤ ((2 : ℝ) ^ (n.factorization p)) ^ D :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_succ_le_two_pow hk_pos) D
        _ = ((2 : ℝ) ^ D) ^ (n.factorization p) := by
            rw [← pow_mul, mul_comm, pow_mul]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hA_le : A ≤ (p : ℝ) ^ E0 := hE0.trans (pow_le_pow_left₀ (by norm_num) hp2 E0)
    have hprod_le : (2 : ℝ) ^ D * B ≤ (p : ℝ) ^ E := by
      have hAB : (2 : ℝ) ^ D * B = A * (p : ℝ) ^ (12 * m) := by dsimp [A, B]; ring
      rw [hAB, show E = E0 + 12 * m by rfl, pow_add]
      exact mul_le_mul_of_nonneg_right hA_le (by positivity)
    refine hgeom.trans ?_
    calc ((n.factorization p + 1 : ℕ) : ℝ) ^ D * B ^ (n.factorization p)
        ≤ ((2 : ℝ) ^ D) ^ (n.factorization p) * B ^ (n.factorization p) :=
          mul_le_mul_of_nonneg_right h2k (pow_nonneg hB_nn _)
      _ = ((2 : ℝ) ^ D * B) ^ (n.factorization p) := (mul_pow _ _ _).symm
      _ ≤ ((p : ℝ) ^ E) ^ (n.factorization p) :=
          pow_le_pow_left₀ (by positivity) hprod_le _
      _ = ((p ^ n.factorization p : ℕ) : ℝ) ^ E := by
          rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfactor).trans_eq ?_
  calc ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ E
      = (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ)) ^ E :=
        Finset.prod_pow _ _ _
    _ = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) ^ E := by
        rw [Nat.cast_prod]
    _ = (n : ℝ) ^ E := by
        have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
          rw [← Nat.support_factorization]
          exact Nat.prod_factorization_pow_eq_self hn_ne
        rw [hprod]

private lemma pow_mul_exp_neg_le (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ K * Real.exp (-x) ≤ (K.factorial : ℝ) := by
  have h1 : x ^ K / (K.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx K
  have hfac_pos : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have h2 : x ^ K ≤ Real.exp x * (K.factorial : ℝ) := (div_le_iff₀ hfac_pos).mp h1
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-x)).le
  calc x ^ K * Real.exp (-x)
      ≤ Real.exp x * (K.factorial : ℝ) * Real.exp (-x) := h3
    _ = (Real.exp x * Real.exp (-x)) * (K.factorial : ℝ) := by ring
    _ = (K.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

lemma pow_mul_exp_neg_half_le (E : ℕ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (n : ℝ) ^ E * Real.exp (-((n : ℝ) * t / 2)) ≤
      (((E + 2).factorial : ℝ) * (2 : ℝ) ^ (E + 2) * (t⁻¹) ^ (E + 2)) * (1 / (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_nn : 0 ≤ (n : ℝ) * t / 2 := by positivity
  have h1 := pow_mul_exp_neg_le (E + 2) hx_nn
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 * (t / 2) ^ (E + 2) := by positivity
  have hmul :
      ((n : ℝ) ^ E * Real.exp (-((n : ℝ) * t / 2))) * ((n : ℝ) ^ 2 * (t / 2) ^ (E + 2)) =
        ((n : ℝ) * t / 2) ^ (E + 2) * Real.exp (-((n : ℝ) * t / 2)) := by
    have hpow : ((n : ℝ) * t / 2) ^ (E + 2) = (n : ℝ) ^ E * (n : ℝ) ^ 2 * (t / 2) ^ (E + 2) := by
      rw [show (n : ℝ) * t / 2 = (n : ℝ) * (t / 2) by ring, mul_pow, pow_add]
    rw [hpow]
    ring
  have hle :
      ((n : ℝ) ^ E * Real.exp (-((n : ℝ) * t / 2))) * ((n : ℝ) ^ 2 * (t / 2) ^ (E + 2)) ≤
        ((E + 2).factorial : ℝ) := by
    rw [hmul]
    exact h1
  have hdiv :
      (n : ℝ) ^ E * Real.exp (-((n : ℝ) * t / 2)) ≤
        ((E + 2).factorial : ℝ) / ((n : ℝ) ^ 2 * (t / 2) ^ (E + 2)) :=
    (le_div_iff₀ hden_pos).mpr hle
  refine hdiv.trans_eq ?_
  have ht_ne : t ≠ 0 := ht.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [div_pow, inv_pow]
  field_simp [ht_ne, hn_ne]

lemma norm_exp_neg_eq (n : ℕ) (t : ℝ) :
    ‖Complex.exp (-((n : ℂ) * (t : ℂ)))‖ = Real.exp (-((n : ℝ) * t)) := by
  have h1 : Complex.exp (-((n : ℂ) * (t : ℂ))) = ((Real.exp (-((n : ℝ) * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma inv_pow_mul_exp_neg_rpow_le (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      (t⁻¹) ^ K * Real.exp (-((1 / 2 : ℝ) * t ^ (-δ))) ≤ C := by
  let M : ℕ := Nat.ceil ((K : ℝ) / δ)
  have hKM : (K : ℝ) ≤ (M : ℝ) * δ := by
    have h1 : (K : ℝ) / δ ≤ (M : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hδ).mp h1
  refine ⟨(M.factorial : ℝ) * (2 : ℝ) ^ M, by positivity, fun t ht ht1 => ?_⟩
  have hpow1 : (t⁻¹) ^ K = t ^ (-(K : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast t K, ← Real.rpow_neg ht.le]
  have hpow2 : t ^ (-(K : ℝ)) ≤ t ^ (-((M : ℝ) * δ)) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have hpow3 : t ^ (-((M : ℝ) * δ)) = (t ^ (-δ)) ^ M := by
    rw [← Real.rpow_natCast (t ^ (-δ)) M, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have hstep1 : (t⁻¹) ^ K ≤ (t ^ (-δ)) ^ M := by
    rw [hpow1, ← hpow3]
    exact hpow2
  have hy_nn : 0 ≤ (1 / 2 : ℝ) * t ^ (-δ) := by positivity
  have hexp := pow_mul_exp_neg_le M hy_nn
  have hmul :
      ((1 / 2 : ℝ) * t ^ (-δ)) ^ M * Real.exp (-((1 / 2 : ℝ) * t ^ (-δ))) * (2 : ℝ) ^ M =
        (t ^ (-δ)) ^ M * Real.exp (-((1 / 2 : ℝ) * t ^ (-δ))) := by
    rw [mul_pow]
    have h2 : (1 / 2 : ℝ) ^ M * (2 : ℝ) ^ M = 1 := by
      rw [← mul_pow]
      norm_num
    calc (1 / 2 : ℝ) ^ M * (t ^ (-δ)) ^ M * Real.exp (-((1 / 2 : ℝ) * t ^ (-δ))) * (2 : ℝ) ^ M
        = ((1 / 2 : ℝ) ^ M * (2 : ℝ) ^ M) *
            ((t ^ (-δ)) ^ M * Real.exp (-((1 / 2 : ℝ) * t ^ (-δ)))) := by ring
      _ = (t ^ (-δ)) ^ M * Real.exp (-((1 / 2 : ℝ) * t ^ (-δ))) := by rw [h2, one_mul]
  have hstep2 :
      (t ^ (-δ)) ^ M * Real.exp (-((1 / 2 : ℝ) * t ^ (-δ))) ≤
        (M.factorial : ℝ) * (2 : ℝ) ^ M := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hexp (by positivity)
  calc (t⁻¹) ^ K * Real.exp (-((1 / 2 : ℝ) * t ^ (-δ)))
      ≤ (t ^ (-δ)) ^ M * Real.exp (-((1 / 2 : ℝ) * t ^ (-δ))) :=
        mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
    _ ≤ (M.factorial : ℝ) * (2 : ℝ) ^ M := hstep2

private lemma summable_exp_of_poly_bound {f : ℕ → ℂ} (hf0 : f 0 = 0) {E : ℕ}
    (hE : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n : ℝ) ^ E) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => f n * Complex.exp (-((n : ℂ) * (t : ℂ)))) := by
  have hsum_inv2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine Summable.of_norm_bounded
    (g := fun n : ℕ =>
      (((E + 2).factorial : ℝ) * (2 : ℝ) ^ (E + 2) * (t⁻¹) ^ (E + 2)) * (1 / (n : ℝ) ^ 2))
    (hsum_inv2.mul_left _) fun n => ?_
  rw [norm_mul, norm_exp_neg_eq]
  by_cases hn : n = 0
  · subst hn
    simp [hf0]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hexp_le : Real.exp (-((n : ℝ) * t)) ≤ Real.exp (-((n : ℝ) * t / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    calc ‖f n‖ * Real.exp (-((n : ℝ) * t))
        ≤ (n : ℝ) ^ E * Real.exp (-((n : ℝ) * t / 2)) :=
          mul_le_mul (hE n hn1) hexp_le (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg n) E)
      _ ≤ (((E + 2).factorial : ℝ) * (2 : ℝ) ^ (E + 2) * (t⁻¹) ^ (E + 2)) * (1 / (n : ℝ) ^ 2) :=
          pow_mul_exp_neg_half_le E hn1 ht

private lemma tail_term_bound_of_poly_bound {f : ℕ → ℂ} {E : ℕ}
    (hE : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n : ℝ) ^ E) {δ C_exp : ℝ}
    (hC_exp : ∀ t : ℝ, 0 < t → t ≤ 1 → (t⁻¹) ^ (E + 2) * Real.exp (-((1 / 2 : ℝ) * t ^ (-δ))) ≤ C_exp)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    let N : ℕ := Nat.floor (t ^ (-(1 + δ)))
    ‖f (n + (N + 1)) * Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ)))‖ ≤
      (((E + 2).factorial : ℝ) * (2 : ℝ) ^ (E + 2) * C_exp) *
        (1 / ((n + (N + 1) : ℕ) : ℝ) ^ 2) := by
  dsimp only
  set N : ℕ := Nat.floor (t ^ (-(1 + δ)))
  set k : ℕ := n + (N + 1)
  have hk1 : 1 ≤ k := by omega
  have hK0_nn : 0 ≤ ((E + 2).factorial : ℝ) * (2 : ℝ) ^ (E + 2) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have hinv_nn : 0 ≤ (1 : ℝ) / (k : ℝ) ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
  rw [norm_mul, norm_exp_neg_eq]
  have hfloor : t ^ (-(1 + δ)) < (k : ℝ) := by
    have h1 : t ^ (-(1 + δ)) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (N : ℝ) + 1 ≤ (k : ℝ) := by
      dsimp [k]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hkt : (1 / 2 : ℝ) * t ^ (-δ) ≤ (k : ℝ) * t / 2 := by
    have h1 : t ^ (-δ) = t ^ (-(1 + δ)) * t := by
      calc t ^ (-δ) = t ^ (-(1 + δ) + 1) := by congr 1; ring
        _ = t ^ (-(1 + δ)) * t ^ (1 : ℝ) := Real.rpow_add ht _ _
        _ = t ^ (-(1 + δ)) * t := by rw [Real.rpow_one]
    have h2 : t ^ (-(1 + δ)) * t ≤ (k : ℝ) * t :=
      mul_le_mul_of_nonneg_right hfloor.le ht.le
    linarith
  have hexp_split :
      Real.exp (-((k : ℝ) * t)) =
        Real.exp (-((k : ℝ) * t / 2)) * Real.exp (-((k : ℝ) * t / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_tail :
      Real.exp (-((k : ℝ) * t / 2)) ≤ Real.exp (-((1 / 2 : ℝ) * t ^ (-δ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hstep1 := pow_mul_exp_neg_half_le E hk1 ht
  have hstep2 := hC_exp t ht ht1
  have hA_nn : 0 ≤ (k : ℝ) ^ E * Real.exp (-((k : ℝ) * t / 2)) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg k) E) (Real.exp_pos _).le
  calc ‖f k‖ * Real.exp (-((k : ℝ) * t))
      = (‖f k‖ * Real.exp (-((k : ℝ) * t / 2))) *
          Real.exp (-((k : ℝ) * t / 2)) := by rw [hexp_split]; ring
    _ ≤ ((k : ℝ) ^ E * Real.exp (-((k : ℝ) * t / 2))) *
          Real.exp (-((1 / 2 : ℝ) * t ^ (-δ))) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (hE k hk1) (Real.exp_pos _).le)
          hexp_tail (Real.exp_pos _).le hA_nn
    _ ≤ ((((E + 2).factorial : ℝ) * (2 : ℝ) ^ (E + 2) * (t⁻¹) ^ (E + 2)) * (1 / (k : ℝ) ^ 2)) *
          Real.exp (-((1 / 2 : ℝ) * t ^ (-δ))) :=
        mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
    _ = (((E + 2).factorial : ℝ) * (2 : ℝ) ^ (E + 2)) *
          ((t⁻¹) ^ (E + 2) * Real.exp (-((1 / 2 : ℝ) * t ^ (-δ)))) * (1 / (k : ℝ) ^ 2) := by
        ring
    _ ≤ (((E + 2).factorial : ℝ) * (2 : ℝ) ^ (E + 2) * C_exp) * (1 / (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep2 hK0_nn) hinv_nn

private lemma tsum_shift_bound (f : ℕ → ℂ) (C0 : ℝ) (hC0 : 0 ≤ C0) (N : ℕ) (t : ℝ)
    (htail : ∀ n : ℕ,
      ‖f (n + (N + 1)) * Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ)))‖ ≤
        C0 * (1 / ((n + (N + 1) : ℕ) : ℝ) ^ 2)) :
    ‖∑' n : ℕ, f (n + (N + 1)) *
      Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ)))‖ ≤
      C0 * ∑' n : ℕ, (1 / (n : ℝ) ^ 2) := by
  have hsum_inv2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum_shift_inv2 : Summable (fun n : ℕ => 1 / ((n + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) (N + 1)).mpr hsum_inv2
  have hsum_norm_shift :
      Summable (fun n : ℕ =>
        ‖f (n + (N + 1)) * Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ)))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail (hsum_shift_inv2.mul_left C0)
  have htsum_shift_le :
      (∑' n : ℕ, 1 / ((n + (N + 1) : ℕ) : ℝ) ^ 2) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
    have hsplit := hsum_inv2.sum_add_tsum_nat_add (N + 1)
    have hfin_nn : 0 ≤ ∑ n ∈ Finset.range (N + 1), 1 / (n : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (sq_nonneg _)
    calc (∑' n : ℕ, 1 / ((n + (N + 1) : ℕ) : ℝ) ^ 2)
        = 0 + ∑' n : ℕ, 1 / ((n + (N + 1) : ℕ) : ℝ) ^ 2 := (zero_add _).symm
      _ ≤ (∑ n ∈ Finset.range (N + 1), 1 / (n : ℝ) ^ 2) +
            ∑' n : ℕ, 1 / ((n + (N + 1) : ℕ) : ℝ) ^ 2 := add_le_add hfin_nn le_rfl
      _ = ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := hsplit
  calc ‖∑' n : ℕ, f (n + (N + 1)) *
          Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ)))‖
      ≤ ∑' n : ℕ, ‖f (n + (N + 1)) *
          Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ)))‖ :=
        norm_tsum_le_tsum_norm hsum_norm_shift
    _ ≤ ∑' n : ℕ, C0 * (1 / ((n + (N + 1) : ℕ) : ℝ) ^ 2) :=
        hsum_norm_shift.tsum_le_tsum htail (hsum_shift_inv2.mul_left C0)
    _ = C0 * ∑' n : ℕ, 1 / ((n + (N + 1) : ℕ) : ℝ) ^ 2 := tsum_mul_left
    _ ≤ C0 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left htsum_shift_le hC0

lemma tail_bound_of_poly_bound {f : ℕ → ℂ} (hf0 : f 0 = 0) {E : ℕ}
    (hE : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n : ℝ) ^ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      let N : ℕ := Nat.floor (t ^ (-(1 + δ)))
      Summable (fun n : ℕ => f n * Complex.exp (-((n : ℂ) * (t : ℂ)))) ∧
      ‖∑' n : ℕ, f (n + (N + 1)) *
        Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ)))‖ ≤ C := by
  obtain ⟨C_exp, hC_exp_nn, hC_exp⟩ := inv_pow_mul_exp_neg_rpow_le (E + 2) hδ
  have hK0_nn : 0 ≤ ((E + 2).factorial : ℝ) * (2 : ℝ) ^ (E + 2) * C_exp :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) hC_exp_nn
  use (((E + 2).factorial : ℝ) * (2 : ℝ) ^ (E + 2) * C_exp) * ∑' n : ℕ, (1 / (n : ℝ) ^ 2)
  intro t ht ht1
  dsimp only
  exact ⟨summable_exp_of_poly_bound hf0 hE ht,
    tsum_shift_bound f _ hK0_nn (Nat.floor (t ^ (-(1 + δ)))) t
      (tail_term_bound_of_poly_bound hE hC_exp ht ht1)⟩

lemma h1_aux :
    ∀ m : ℕ, 2 ≤ m → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        let N : ℕ := Nat.floor (t ^ (-(1 + δ)))
        Summable (fun n : ℕ => rs1OddCoeff m n * Complex.exp (-((n : ℂ) * (t : ℂ)))) ∧
        ‖∑' n : ℕ, rs1OddCoeff m (n + (N + 1)) *
          Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ)))‖ ≤ C := by
  intro m _ δ hδ
  obtain ⟨E, hE⟩ := rs1OddCoeff_poly_bound m
  exact tail_bound_of_poly_bound (by simp [rs1OddCoeff]) hE hδ

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  h1_aux
