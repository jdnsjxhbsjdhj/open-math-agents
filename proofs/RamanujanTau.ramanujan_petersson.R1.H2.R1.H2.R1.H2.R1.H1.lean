import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @bigdegenenergy

/-!
Non-negativity of all symmetric-power Rankin-Selberg Dirichlet coefficients for Delta.

For every prime `p`, the local Euler factor `F(X) = prod_{i,j} (1 - lambda_i * lambda_j * X)^(-1)`
satisfies the formal logarithmic-derivative identity `F'(X) = F(X) * G(X)` where
`G.coeff m = (sum_i lambda_i^(m+1))^2`. Since `{lambda_i}` is closed under complex conjugation,
`sum_i lambda_i^(m+1)` is real, so `G.coeff m >= 0`. Strong induction on `k` gives `F.coeff k >= 0`.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H1

open Complex
open scoped ComplexOrder ComplexConjugate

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

lemma geomSeries_coeff_zero (z : ℂ) : (geomSeries z).coeff 0 = 1 := by
  simp [geomSeries]

lemma deriv_geomSeries (z : ℂ) :
    PowerSeries.derivative ℂ (geomSeries z) =
      geomSeries z * (PowerSeries.C z * geomSeries z) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      (geomSeries z).coeff x.1 * (PowerSeries.C z * geomSeries z).coeff x.2 = z ^ (n + 1) := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    dsimp [geomSeries]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    calc z ^ x.1 * (z * z ^ x.2) = z ^ (x.1 + x.2 + 1) := by
            rw [pow_succ, pow_add]; ring
      _ = z ^ (n + 1) := by rw [hx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  dsimp [geomSeries]
  rw [PowerSeries.coeff_mk]
  push_cast
  ring

lemma deriv_prod_geomSeries {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    PowerSeries.derivative ℂ (∏ a ∈ s, geomSeries (w a)) =
      (∏ a ∈ s, geomSeries (w a)) * ∑ a ∈ s, (PowerSeries.C (w a) * geomSeries (w a)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, ih, deriv_geomSeries]
    simp only [smul_eq_mul]
    ring

lemma prod_geomSeries_coeff_zero {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    (∏ a ∈ s, geomSeries (w a)).coeff 0 = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      geomSeries_coeff_zero, ih, one_mul]

lemma power_sum_im_zero (r p m : ℕ) :
    (∑ i ∈ Finset.range (r + 1),
      (satakeAlpha p ^ i * satakeBeta p ^ (r - i)) ^ (m + 1)).im = 0 := by
  set t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  set P : ℝ := (p : ℝ) ^ 11
  apply Complex.conj_eq_iff_im.mp
  rw [map_sum]
  by_cases h : 4 * P ≤ t ^ 2
  · have hα : conj (satakeAlpha p) = satakeAlpha p := by
      dsimp [satakeAlpha]
      rw [if_pos h, Complex.conj_ofReal]
    have hβ : conj (satakeBeta p) = satakeBeta p := by
      dsimp [satakeBeta]
      rw [if_pos h, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hα, hβ]
  · have hα : conj (satakeAlpha p) = satakeBeta p := by
      dsimp [satakeAlpha, satakeBeta]
      rw [if_neg h, if_neg h]
      apply Complex.ext <;> simp [neg_div]
    have hβ : conj (satakeBeta p) = satakeAlpha p := by
      dsimp [satakeAlpha, satakeBeta]
      rw [if_neg h, if_neg h]
      apply Complex.ext <;> simp [neg_div]
    have hterm : ∀ i ∈ Finset.range (r + 1),
        conj ((satakeAlpha p ^ i * satakeBeta p ^ (r - i)) ^ (m + 1)) =
          (satakeAlpha p ^ (r - i) * satakeBeta p ^ (r - (r - i))) ^ (m + 1) := by
      intro i hi
      have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_pow, map_mul, map_pow, map_pow, hα, hβ, Nat.sub_sub_self hi_le, mul_comm]
    rw [Finset.sum_congr rfl hterm]
    simpa [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun i => (satakeAlpha p ^ i * satakeBeta p ^ (r - i)) ^ (m + 1)) (r + 1)

lemma complex_nonneg_mul {x y : ℂ} (hx : (0 : ℂ) ≤ x) (hy : (0 : ℂ) ≤ y) :
    (0 : ℂ) ≤ x * y := by
  rw [Complex.le_def] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · simp [Complex.mul_re, ← hx.2, ← hy.2]
    exact mul_nonneg hx.1 hy.1
  · simp [Complex.mul_im, ← hx.2, ← hy.2]

lemma complex_nonneg_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, (0 : ℂ) ≤ f i) : (0 : ℂ) ≤ ∑ i ∈ s, f i := by
  rw [Complex.le_def]
  constructor
  · rw [Complex.zero_re, Complex.re_sum]
    exact Finset.sum_nonneg fun i hi => (Complex.le_def.mp (hf i hi)).1
  · rw [Complex.zero_im, Complex.im_sum]
    exact (Finset.sum_eq_zero fun i hi => (Complex.le_def.mp (hf i hi)).2.symm).symm

lemma complex_nonneg_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, (0 : ℂ) ≤ f i) : (0 : ℂ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact complex_nonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma local_coeff_nonneg (r p k : ℕ) :
    (0 : ℂ) ≤ (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (r + 1),
      geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (r - i) *
        satakeAlpha p ^ j * satakeBeta p ^ (r - j))).coeff k := by
  set lam : ℕ → ℂ := fun i => satakeAlpha p ^ i * satakeBeta p ^ (r - i)
  set s := Finset.range (r + 1) ×ˢ Finset.range (r + 1)
  set w : ℕ × ℕ → ℂ := fun ij => lam ij.1 * lam ij.2
  set F : PowerSeries ℂ := ∏ ij ∈ s, geomSeries (w ij)
  set G : PowerSeries ℂ := ∑ ij ∈ s, (PowerSeries.C (w ij) * geomSeries (w ij))
  have hF_eq : (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (r + 1),
      geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (r - i) *
        satakeAlpha p ^ j * satakeBeta p ^ (r - j))) = F := by
    dsimp [F, s, w, lam]
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    congr 1
    ring
  rw [hF_eq]
  have hderiv : PowerSeries.derivative ℂ F = F * G := deriv_prod_geomSeries s w
  have hG_nonneg : ∀ m : ℕ, (0 : ℂ) ≤ G.coeff m := by
    intro m
    have hGm : G.coeff m = (∑ i ∈ Finset.range (r + 1), lam i ^ (m + 1)) ^ 2 := by
      dsimp [G, s, w]
      rw [map_sum, Finset.sum_product]
      have hterm : ∀ i j,
          (PowerSeries.C (lam i * lam j) * geomSeries (lam i * lam j)).coeff m =
            lam i ^ (m + 1) * lam j ^ (m + 1) := by
        intro i j
        dsimp [geomSeries]
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← pow_succ', mul_pow]
      simp_rw [hterm]
      rw [sq, Finset.sum_mul_sum]
    rw [hGm]
    set S : ℂ := ∑ i ∈ Finset.range (r + 1), lam i ^ (m + 1)
    have hSim : S.im = 0 := power_sum_im_zero r p m
    have hSeq : S = (S.re : ℂ) := Complex.ext rfl (by simp [hSim])
    rw [hSeq, ← Complex.ofReal_pow, Complex.le_def, Complex.zero_re, Complex.zero_im,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg S.re, rfl⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [prod_geomSeries_coeff_zero]
      simp
    | succ m =>
      have hcoeff : F.coeff (m + 1) * ((m + 1 : ℕ) : ℂ) = (F * G).coeff m := by
        rw [← hderiv, PowerSeries.coeff_derivative]
        push_cast
        rfl
      have hmul_nonneg : (0 : ℂ) ≤ F.coeff (m + 1) * ((m + 1 : ℕ) : ℂ) := by
        rw [hcoeff, PowerSeries.coeff_mul]
        apply complex_nonneg_sum
        intro ab hab
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        exact complex_nonneg_mul (ih ab.1 (by omega)) (hG_nonneg ab.2)
      rw [Complex.le_def] at hmul_nonneg ⊢
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hre : (F.coeff (m + 1) * ((m + 1 : ℕ) : ℂ)).re =
          (F.coeff (m + 1)).re * ((m + 1 : ℕ) : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have him : (F.coeff (m + 1) * ((m + 1 : ℕ) : ℂ)).im =
          (F.coeff (m + 1)).im * ((m + 1 : ℕ) : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre] at hmul_nonneg
      rw [him] at hmul_nonneg
      constructor
      · simp only [Complex.zero_re] at hmul_nonneg ⊢
        nlinarith [hmul_nonneg.1]
      · simp only [Complex.zero_im] at hmul_nonneg ⊢
        have hzero : (F.coeff (m + 1)).im * ((m + 1 : ℕ) : ℝ) = 0 := hmul_nonneg.2.symm
        exact ((mul_eq_zero.mp hzero).resolve_right hpos.ne').symm

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [if_neg hn]
    apply OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H1.complex_nonneg_prod
    intro p _
    exact OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H1.local_coeff_nonneg
      r p (n.factorization p)
