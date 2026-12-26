import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# The Hecke identity for an imprimitive series

Separate the prime-power part of each index. The two local parameters
give a second-order recurrence. Averaging the Fourier expansion over
translations then gives the identity on the upper half-plane.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/887e081818c0f66a085c9e2d3ff317ea2d53f32c/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9427ec42ee75075d981f7b2850db2d4a3dba014c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.lean

namespace WeightOneSeries

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups ModularForm

open NumberField
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/339f5c780ed2c3174ed554954946a4a4ee7b866f/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.lean
private lemma sum_roots_of_unity {p m : ℕ} (hp : p.Prime) :
    ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j =
      if p ∣ m then (1 : ℂ) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) with hζ_def
  by_cases hdvd : p ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ_def]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((p * k : ℕ) : ℂ)) / (p : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hp0]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(k : ℤ), by push_cast; rfl⟩
    simp [hζ1, hp0]
  · have hζne : ζ ≠ 1 := by
      intro h1
      rw [hζ_def, Complex.exp_eq_one_iff] at h1
      obtain ⟨r, hr⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm_eq : (m : ℂ) = (r : ℂ) * (p : ℂ) := by
        have hmul := congrArg (fun z : ℂ => z * (p : ℂ)) hr
        have hlhs : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ) * (p : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
          field_simp [hp0]
        have hrhs : (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (p : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((r : ℂ) * (p : ℂ)) := by ring
        rw [hlhs, hrhs] at hmul
        exact mul_left_cancel₀ h2piI hmul
      have hm_int : (m : ℤ) = r * (p : ℤ) := by exact_mod_cast hm_eq
      have hpdvd_int : (p : ℤ) ∣ (m : ℤ) := ⟨r, by linarith⟩
      exact hdvd (Int.ofNat_dvd.mp hpdvd_int)
    have hζp : ζ ^ p = 1 := by
      rw [hζ_def, ← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hp0]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(m : ℤ), by push_cast; rfl⟩
    rw [if_neg hdvd, geom_sum_eq hζne, hζp, sub_self, zero_div, mul_zero]

private lemma hasSum_weight1_hecke_qExpansion {K p : ℕ} [NeZero K] (hp : p.Prime)
    (χ : ℂ) (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (τ : ℍ) :
    let c : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
    HasSum
      (fun n : ℕ =>
        (c (p * n) + (if ¬ p ∣ K ∧ p ∣ n then χ * c (n / p) else 0)) •
          (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
      ((if p ∣ K then 0 else χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
  intro c
  let Γ := (Gamma1 K).map (mapGL ℝ)
  have hh : 0 < Γ.strictWidthInfty := Γ.strictWidthInfty_pos
  have hΓ : Γ.strictWidthInfty ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  have hwidth : Γ.strictWidthInfty = 1 := strictWidthInfty_Gamma1 K
  have hsum_all : ∀ z : ℍ,
      HasSum (fun m : ℕ => c m * (Function.Periodic.qParam (1 : ℝ) z) ^ m) (f z) := by
    intro z
    have hs := ModularForm.hasSum_qExpansion f hh hΓ z
    rw [hwidth] at hs
    exact hs
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_inj : Function.Injective (fun n : ℕ => p * n) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp.pos hab
  set q : ℂ := Function.Periodic.qParam (1 : ℝ) τ with hq_def
  have hpart1 :
      HasSum
        (fun n : ℕ => (if ¬ p ∣ K ∧ p ∣ n then χ * c (n / p) else 0) * q ^ n)
        (if p ∣ K then 0 else χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
    by_cases hdiv : p ∣ K
    · simp only [hdiv, ↓reduceIte, not_true_eq_false, false_and, zero_mul]
      exact hasSum_zero
    · simp only [hdiv, ↓reduceIte, not_false_eq_true, true_and]
      have him1 : 0 < ((p : ℂ) * (τ : ℂ)).im := by
        rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
        exact mul_pos hp_pos τ.im_pos
      have hq1 : Function.Periodic.qParam (1 : ℝ) (ofComplex ((p : ℂ) * (τ : ℂ))) = q ^ p := by
        rw [hq_def, Function.Periodic.qParam, Function.Periodic.qParam,
          ofComplex_apply_of_im_pos him1, ← Complex.exp_nat_mul]
        congr 1
        simp only [Complex.ofReal_one, div_one]
        ring
      have h1_base : HasSum (fun m : ℕ => χ * c m * q ^ (p * m))
          (χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
        have hs := (hsum_all (ofComplex ((p : ℂ) * (τ : ℂ)))).mul_left χ
        refine hs.congr_fun fun m => ?_
        rw [hq1, ← pow_mul]
        ring
      have hcomp :
          ((fun n : ℕ => (if p ∣ n then χ * c (n / p) else 0) * q ^ n) ∘
            (fun m : ℕ => p * m)) =
            fun m : ℕ => χ * c m * q ^ (p * m) := by
        funext m
        simp [Nat.mul_div_right m hp.pos]
      rw [← hcomp] at h1_base
      refine (hp_inj.hasSum_iff ?_).mp h1_base
      intro n hn
      have hndvd : ¬ p ∣ n := by
        intro hd
        obtain ⟨m, rfl⟩ := hd
        exact hn ⟨m, rfl⟩
      simp [hndvd]
  have hpart2 :
      HasSum
        (fun n : ℕ => c (p * n) * q ^ n)
        (((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
    have hsum_j : ∀ j ∈ Finset.range p,
        HasSum
          (fun m : ℕ =>
            c m * (Function.Periodic.qParam (1 : ℝ)
              (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m)
          (f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) :=
      fun j _ => hsum_all _
    have hsum_all_j := (hasSum_sum hsum_j).mul_left ((p : ℂ)⁻¹)
    have hterm_eq : ∀ m : ℕ,
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
            c m * (Function.Periodic.qParam (1 : ℝ)
              (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m =
          c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
            (if p ∣ m then (1 : ℂ) else 0) := by
      intro m
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hfactor : ∀ j ∈ Finset.range p,
          c m * (Function.Periodic.qParam (1 : ℝ)
              (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m =
            (c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j := by
        intro j _
        have him_j : 0 < (((τ : ℂ) + (j : ℂ)) / (p : ℂ)).im := by
          rw [div_eq_mul_inv, Complex.mul_im]
          have hinv_im : ((p : ℂ)⁻¹).im = 0 := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
          have hinv_re : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
          rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
          exact mul_pos τ.im_pos (inv_pos.mpr hp_pos)
        rw [Function.Periodic.qParam, ofComplex_apply_of_im_pos him_j,
          ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc (c m), ← Complex.exp_add]
        congr 2
        simp only [Complex.ofReal_one, div_one]
        field_simp [hp0]
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      calc ((p : ℂ)⁻¹) *
            ((c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              ∑ j ∈ Finset.range p,
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j)
          = (c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              (((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j) := by ring
        _ = c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
              (if p ∣ m then (1 : ℂ) else 0) := by rw [sum_roots_of_unity hp]
    have hsum_simp := hsum_all_j.congr_fun fun m => (hterm_eq m).symm
    have hsupp : ∀ m ∉ Set.range (fun n : ℕ => p * n),
        c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
          (if p ∣ m then (1 : ℂ) else 0) = 0 := by
      intro m hm
      have hndvd : ¬ p ∣ m := by
        intro hd
        obtain ⟨n, rfl⟩ := hd
        exact hm ⟨n, rfl⟩
      simp [hndvd]
    have hcomp2 := (hp_inj.hasSum_iff hsupp).mpr hsum_simp
    refine hcomp2.congr_fun fun n => ?_
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, mul_one]
    congr 1
    rw [hq_def, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simp only [Complex.ofReal_one, div_one]
    push_cast
    field_simp [hp0]
  have hcomb := hpart1.add hpart2
  refine hcomb.congr_fun fun n => ?_
  simp only [smul_eq_mul]
  ring

private lemma function_of_recurrence {K p : ℕ} [NeZero K] (hp : p.Prime)
    (χ : ℂ) (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℂ)
    (hrec : ∀ n : ℕ, (qExpansion 1 f).coeff (p * n) +
      (if ¬ p ∣ K ∧ p ∣ n then χ * (qExpansion 1 f).coeff (n / p) else 0) =
        lam * (qExpansion 1 f).coeff n) (τ : ℍ) :
    (if p ∣ K then 0 else χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
      lam * f τ := by
  have per : (1 : ℝ) ∈ ((Gamma1 K).map (mapGL ℝ)).strictPeriods := by
    have h := ((Gamma1 K).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h
  have hsum := hasSum_weight1_hecke_qExpansion hp χ f τ
  dsimp only at hsum
  apply hsum.unique
  refine ((ModularForm.hasSum_qExpansion f one_pos per τ).mul_left lam).congr_fun fun n => ?_
  rw [hrec n, smul_eq_mul, mul_assoc]

private def oct_symm (x y : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j)

private lemma oct_symm_zero (x y : ℂ) : oct_symm x y 0 = 1 := by
  simp [oct_symm]

private lemma oct_symm_succ (x y : ℂ) (k : ℕ) :
    oct_symm x y (k + 1) = y * oct_symm x y k + x ^ (k + 1) := by
  unfold oct_symm
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < k + 1 := Finset.mem_range.mp hj
  rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
  ring

private lemma oct_symm_rec (x y : ℂ) (k : ℕ) :
    oct_symm x y (k + 1 + 1) + x * y * oct_symm x y k =
      (x + y) * oct_symm x y (k + 1) := by
  rw [oct_symm_succ x y (k + 1), oct_symm_succ x y k, pow_succ x (k + 1)]
  ring

private def oct_value (S : ℕ) (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Coprime S then
    ∏ q ∈ n.primeFactors, oct_symm (a q) (b q) (n.factorization q)
  else 0

private lemma oct_split (S : ℕ) (a b : ℕ → ℂ) {p m : ℕ} (hp : p.Prime)
    (hpS : ¬ p ∣ S) (hm : ¬ p ∣ m) (k : ℕ) :
    oct_value S a b (p ^ k * m) = oct_symm (a p) (b p) k * oct_value S a b m := by
  cases k with
  | zero => rw [pow_zero, one_mul, oct_symm_zero, one_mul]
  | succ k =>
    have hm0 : m ≠ 0 := fun h => hm (by rw [h]; exact dvd_zero p)
    have hnmem : p ∉ m.primeFactors := fun h => hm (Nat.dvd_of_mem_primeFactors h)
    have hpc : (p ^ (k + 1)).Coprime S := (hp.coprime_iff_not_dvd.mpr hpS).pow_left _
    unfold oct_value
    by_cases hms : m.Coprime S
    · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨hpc,hms⟩), if_pos hms, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm0,
        Nat.primeFactors_pow_succ, hp.primeFactors, Finset.singleton_union,
        Finset.prod_insert hnmem, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0,
        hp.factorization_pow, Finsupp.add_apply, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := fun h => hnmem (h ▸ hq)
      simp only [Finsupp.add_apply, Finsupp.single_apply, hqp, Ne.symm hqp, if_false, zero_add]
    · rw [if_neg (fun h => hms (Nat.coprime_mul_iff_left.mp h).2), if_neg hms, mul_zero]

private lemma oct_step (S : ℕ) (a b : ℕ → ℂ) {p m : ℕ} (hp : p.Prime)
    (hpS : ¬ p ∣ S) (hm : ¬ p ∣ m) (k : ℕ) :
    oct_value S a b (p * (p ^ k * m)) + a p * b p *
      (if p ∣ p ^ k * m then oct_value S a b (p ^ k * m / p) else 0) =
      (a p + b p) * oct_value S a b (p ^ k * m) := by
  have hs := oct_split S a b hp hpS hm
  have hmul (j : ℕ) : p * (p ^ j * m) = p ^ (j + 1) * m := by
    rw [pow_succ', mul_assoc]
  rw [hmul k, hs (k + 1), hs k]
  cases k with
  | zero =>
    rw [pow_zero, one_mul, if_neg hm, oct_symm_succ, oct_symm_zero, pow_one]
    ring
  | succ k =>
    have hdiv : p ^ (k + 1) * m / p = p ^ k * m := by
      rw [← hmul k, Nat.mul_div_cancel_left _ hp.pos]
    have hdvd : p ∣ p ^ (k + 1) * m := by rw [← hmul k]; exact dvd_mul_right _ _
    rw [if_pos hdvd, hdiv, hs k]
    linear_combination oct_value S a b m * oct_symm_rec (a p) (b p) k

lemma oct_rec (S : ℕ) (hS : 3 ∣ S) (a b : ℕ → ℂ) :
    let f := fun n : ℕ => if n.Coprime S then
      ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1),
        a p ^ j * b p ^ (n.factorization p - j)
      else (0 : ℂ)
    f 1 = 1 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ S → ∀ n : ℕ,
      f (p*n) + a p * b p * (if p ∣ n then f (n / p) else 0) = (a p + b p) * f n := by
  change oct_value S a b 1 = 1 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ S → ∀ n : ℕ,
    oct_value S a b (p*n) + a p * b p * (if p ∣ n then oct_value S a b (n / p) else 0) =
      (a p + b p) * oct_value S a b n
  constructor
  · simp [oct_value]
  intro p hp hpS n
  by_cases hn : n = 0
  · have hne : S ≠ 1 := by
      intro h
      rw [h] at hS
      exact (by decide : ¬ (3 : ℕ) ∣ 1) hS
    have hf0 : oct_value S a b 0 = 0 := by simp [oct_value, Nat.coprime_zero_left, hne]
    simp [hn, hf0]
  let k := n.factorization p
  let m := n / p ^ k
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn
  have hkm : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have h := oct_step S a b hp hpS hm k
  rw [hkm] at h
  exact h

theorem b_hecke : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro S K h3 hK hSK a b f hcoeff p hp hd τ
  letI : NeZero K := ⟨hK.ne'⟩
  have hd' : ¬ p ∣ S := fun h => hd (dvd_trans h hSK)
  have h := function_of_recurrence hp (a p * b p) f (a p + b p) (fun n => ?_) τ
  · rwa [if_neg hd] at h
  · simp only [hcoeff]
    simpa only [hd, not_false_eq_true, true_and, mul_ite, mul_zero] using
      (oct_rec S h3 a b).2 p hp hd' n

end

end WeightOneSeries

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := WeightOneSeries.b_hecke
