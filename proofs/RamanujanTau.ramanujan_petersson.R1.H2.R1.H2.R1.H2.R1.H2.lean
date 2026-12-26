import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @bigdegenenergy

/-!
Right half-plane absolute convergence of every symmetric-power Rankin-Selberg L-series for Delta.

From Hecke's cusp form bound `‖c(n)‖ = O(n ^ 6)` in `Mathlib.NumberTheory.ModularForms.Bounds`,
both Satake roots satisfy `‖alpha_p‖, ‖beta_p‖ <= M * p ^ 6` for a uniform constant `M >= 1`.
Induction on the `(r + 1) ^ 2` local Euler factors gives a polynomial bound
`‖symPowRSCoeff r n‖ <= n ^ (E + 12 * r)` for all `n >= 1`, whence the Dirichlet series
converges absolutely for `Re(s) > E + 12 * r + 1`.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2

open Complex Filter Asymptotics UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups

noncomputable def satakeAlpha (p : ℕ) : ℂ :=
  let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩

noncomputable def satakeBeta (p : ℕ) : ℂ :=
  let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩

noncomputable def geomSeries (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => z ^ k

lemma hecke_bound_discriminant :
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

lemma satake_norm_bound {M : ℝ} (hM : 1 ≤ M)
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

lemma prod_geomSeries_norm_le {ι : Type*} (s : Finset ι) (w : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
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

lemma nat_succ_le_two_pow {k : ℕ} (hk : 1 ≤ k) : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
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

lemma real_le_two_pow_nat (x : ℝ) : ∃ E : ℕ, x ≤ (2 : ℝ) ^ E := by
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

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro r
  obtain ⟨M, hM, hhecke⟩ :=
    OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.hecke_bound_discriminant
  set D : ℕ := (r + 1) ^ 2
  set A : ℝ := (2 : ℝ) ^ D * M ^ (2 * r)
  obtain ⟨E, hE⟩ :=
    OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.real_le_two_pow_nat A
  set expNat : ℕ := E + 12 * r
  refine ⟨(expNat : ℝ) + 1, fun s hs => ?_⟩
  have hbound : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 →
      ‖(if n = 0 then (0 : ℂ) else ∏ p ∈ n.primeFactors,
        (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (r + 1),
          OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.geomSeries
            (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ i *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - i) *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ j *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - j))).coeff
          (n.factorization p))‖ ≤ C * (n : ℝ) ^ (expNat : ℝ) := by
    refine ⟨1, fun n hn => ?_⟩
    rw [if_neg hn, one_mul, Real.rpow_natCast, norm_prod]
    have hfactor : ∀ p ∈ n.primeFactors,
        ‖(∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (r + 1),
          OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.geomSeries
            (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ i *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - i) *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ j *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - j))).coeff
          (n.factorization p)‖ ≤
        ((p ^ n.factorization p : ℕ) : ℝ) ^ expNat := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hk_pos : 1 ≤ n.factorization p :=
        Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hp_prime hn (Nat.dvd_of_mem_primeFactors hp))
      have hsat :=
        OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satake_norm_bound
          hM hhecke hp_prime.one_le
      set B : ℝ := M ^ (2 * r) * (p : ℝ) ^ (12 * r)
      have hB_nn : 0 ≤ B := by positivity
      set idx := Finset.range (r + 1) ×ˢ Finset.range (r + 1)
      have hidx_card : idx.card = D := by
        dsimp [idx, D]
        rw [Finset.card_product, Finset.card_range, sq]
      have hprod_eq :
          (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (r + 1),
            OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.geomSeries
              (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ i *
                OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - i) *
                OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ j *
                OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - j))) =
          ∏ ij ∈ idx, OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.geomSeries
            (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ ij.1 *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - ij.1) *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ ij.2 *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - ij.2)) := by
        dsimp [idx]
        rw [Finset.prod_product]
      rw [hprod_eq]
      have hw : ∀ ij ∈ idx,
          ‖OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ ij.1 *
            OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - ij.1) *
            OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ ij.2 *
            OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - ij.2)‖ ≤ B := by
        intro ij hij
        have hi : ij.1 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hij).1)
        have hj : ij.2 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hij).2)
        have h1 : ‖OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ ij.1 *
            OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - ij.1)‖ ≤
            (M * (p : ℝ) ^ 6) ^ r := by
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p‖ ^ ij.1 *
                ‖OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p‖ ^ (r - ij.1)
              ≤ (M * (p : ℝ) ^ 6) ^ ij.1 * (M * (p : ℝ) ^ 6) ^ (r - ij.1) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsat.1 _)
                  (pow_le_pow_left₀ (norm_nonneg _) hsat.2 _) (by positivity) (by positivity)
            _ = (M * (p : ℝ) ^ 6) ^ r := by rw [← pow_add, Nat.add_sub_of_le hi]
        have h2 : ‖OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ ij.2 *
            OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - ij.2)‖ ≤
            (M * (p : ℝ) ^ 6) ^ r := by
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p‖ ^ ij.2 *
                ‖OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p‖ ^ (r - ij.2)
              ≤ (M * (p : ℝ) ^ 6) ^ ij.2 * (M * (p : ℝ) ^ 6) ^ (r - ij.2) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsat.1 _)
                  (pow_le_pow_left₀ (norm_nonneg _) hsat.2 _) (by positivity) (by positivity)
            _ = (M * (p : ℝ) ^ 6) ^ r := by rw [← pow_add, Nat.add_sub_of_le hj]
        have h3 : (M * (p : ℝ) ^ 6) ^ r * (M * (p : ℝ) ^ 6) ^ r = B := by
          dsimp [B]
          rw [← pow_add, show r + r = 2 * r by omega, mul_pow, ← pow_mul, show 6 * (2 * r) = 12 * r by omega]
        rw [show OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ ij.1 *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - ij.1) *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ ij.2 *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - ij.2) =
            (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ ij.1 *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - ij.1)) *
            (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ ij.2 *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - ij.2)) by ring]
        rw [norm_mul, ← h3]
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      have hgeom :=
        OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.prod_geomSeries_norm_le
          idx _ hB_nn hw (n.factorization p)
      rw [hidx_card] at hgeom
      have h2k : ((n.factorization p + 1 : ℕ) : ℝ) ^ D ≤ ((2 : ℝ) ^ D) ^ (n.factorization p) := by
        have hstep := OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.nat_succ_le_two_pow hk_pos
        calc ((n.factorization p + 1 : ℕ) : ℝ) ^ D
            ≤ ((2 : ℝ) ^ (n.factorization p)) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) hstep D
          _ = ((2 : ℝ) ^ D) ^ (n.factorization p) := by rw [← pow_mul, mul_comm, pow_mul]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hA_le : A ≤ (p : ℝ) ^ E := hE.trans (pow_le_pow_left₀ (by norm_num) hp2 E)
      have hprod_le : (2 : ℝ) ^ D * B ≤ (p : ℝ) ^ expNat := by
        have hAB : (2 : ℝ) ^ D * B = A * (p : ℝ) ^ (12 * r) := by dsimp [A, B]; ring
        rw [hAB, show expNat = E + 12 * r by rfl, pow_add]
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
  have habsc : LSeries.abscissaOfAbsConv
      (fun n => if n = 0 then (0 : ℂ) else ∏ p ∈ n.primeFactors,
        (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (r + 1),
          OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.geomSeries
            (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ i *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - i) *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeAlpha p ^ j *
              OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H2.satakeBeta p ^ (r - j))).coeff
          (n.factorization p)) ≤ ((expNat : ℝ) + 1 : EReal) := by
    exact LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow hbound
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (habsc.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
