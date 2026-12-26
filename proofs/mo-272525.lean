import OMAStatements.S_mo_272525
import Mathlib

open MeasureTheory

namespace OMA_Helpers

lemma integrable_mul_cont {r : ℝ} {psi F : ℝ → ℂ} (hpsi : Integrable psi)
    (hs : ∀ y : ℝ, r < |y| → psi y = 0) (hF : Continuous F) :
    Integrable (fun y => psi y * F y) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    hF.continuousOn
  refine Integrable.mono' (hpsi.norm.mul_const C)
    (hpsi.aestronglyMeasurable.mul hF.aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
  intro y
  by_cases hy : r < |y|
  · simp [hs y hy]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC y (abs_le.mp (not_lt.mp hy))) (norm_nonneg _)

lemma integral_shift {r : ℝ} {psi : ℝ → ℂ} (hpsi : Integrable psi)
    (hs : ∀ y : ℝ, r < |y| → psi y = 0) (M : ℕ)
    (hm : ∀ k < M, ∫ y, psi y * ((y : ℝ) : ℂ) ^ k = 0) (k : ℕ) (hk : k < M) (c : ℂ) :
    ∫ y, psi y * (((r - y : ℝ) : ℂ) ^ k * c) = 0 := by
  have h : ∀ y : ℝ, psi y * (((r - y : ℝ) : ℂ) ^ k * c) =
      ∑ j ∈ Finset.range (k + 1),
        (psi y * ((y : ℝ) : ℂ) ^ j) * ((-1) ^ j * (r : ℂ) ^ (k - j) * (k.choose j : ℂ) * c) := by
    intro y
    have : ((r - y : ℝ) : ℂ) = -(y : ℂ) + r := by push_cast; ring
    rw [this, add_pow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow]
    ring
  simp_rw [h]
  rw [integral_finset_sum]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [integral_mul_const, hm j (by have := Finset.mem_range.mp hj; omega), zero_mul]
  · intro j _
    exact (integrable_mul_cont hpsi hs (by fun_prop)).mul_const _

lemma exp_split (xi0 x y : ℝ) : Complex.exp (((xi0 * (x - y) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((xi0 * x : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(xi0 * y) : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_272525.main := by
  constructor
  · intro M r A xi0 phi G hM hr hphi hsupp hmom hG hA x
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
    set psi : ℝ → ℂ := fun y => phi y * Complex.exp (((-(xi0 * y) : ℝ) : ℂ) * Complex.I)
      with hpsidef
    have hnorm : ∀ y, ‖psi y‖ = ‖phi y‖ := by
      intro y
      simp only [hpsidef]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hs : ∀ y : ℝ, r < |y| → psi y = 0 := by
      intro y hy
      simp [hpsidef, hsupp y hy]
    have hpsi : Integrable psi := by
      refine Integrable.mono' hphi.norm (hphi.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))) (Filter.Eventually.of_forall ?_)
      intro y
      exact (hnorm y).le
    set S := Set.Icc (x - r) (x + r) with hS
    set c : ℕ → ℂ := fun k => ((k.factorial : ℝ)⁻¹ : ℝ) • iteratedDerivWithin k G S (x - r)
      with hc
    set P : ℝ → ℂ := fun y => ∑ k ∈ Finset.range (n + 1), ((r - y : ℝ) : ℂ) ^ k * c k with hP
    have hPc : Continuous P := by
      simp only [hP]
      fun_prop
    have hPt : ∀ y, P y = taylorWithinEval G n S (x - r) (x - y) := by
      intro y
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : x - y - (x - r) = r - y := by ring
      rw [this]
      simp only [hc, Complex.real_smul]
      push_cast
      ring
    have hRc : Continuous fun y => G (x - y) - P y :=
      (hG.continuous.comp (by fun_prop)).sub hPc
    have hP0 : ∫ y, psi y * P y = 0 := by
      simp only [hP, Finset.mul_sum]
      rw [integral_finset_sum]
      · refine Finset.sum_eq_zero fun k hk => ?_
        exact integral_shift hpsi hs (n + 1) hmom k (Finset.mem_range.mp hk) _
      · intro k _
        exact integrable_mul_cont hpsi hs (by fun_prop)
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    have key : S_mo_272525.modConv phi xi0 G x =
        Complex.exp (((xi0 * x : ℝ) : ℂ) * Complex.I) * ∫ y, psi y * (G (x - y) - P y) := by
      have h1 : ∫ y, psi y * G (x - y) = ∫ y, psi y * (G (x - y) - P y) := by
        have := integral_add (integrable_mul_cont hpsi hs hRc) (integrable_mul_cont hpsi hs hPc)
        rw [hP0, add_zero] at this
        rw [← this]
        congr 1
        funext y
        ring
      rw [← h1, ← integral_const_mul]
      unfold S_mo_272525.modConv
      congr 1
      funext y
      rw [exp_split]
      simp only [hpsidef]
      ring
    rw [key, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hphi.norm.const_mul _) (Filter.Eventually.of_forall ?_)
    intro y
    by_cases hy : r < |y|
    · simp [hs y hy, hsupp y hy]
    · have hy' := abs_le.mp (not_lt.mp hy)
      rw [norm_mul, hnorm, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [hPt]
      have hb := taylor_mean_remainder_bound (f := G) (a := x - r) (b := x + r) (C := A)
        (x := x - y) (n := n) (by linarith) (by exact_mod_cast hG.contDiffOn)
        ⟨by linarith [hy'.2], by linarith [hy'.1]⟩ (by
          intro z hz
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
            hG.contDiffAt hz]
          exact hA z)
      refine hb.trans ?_
      simp only [Nat.add_sub_cancel]
      have h2 : (x - y - (x - r)) ^ (n + 1) ≤ (2 * r) ^ (n + 1) :=
        pow_le_pow_left₀ (by linarith [hy'.2]) (by linarith [hy'.1]) _
      gcongr
  · intro M C xi0 phi hM h
    have h1 := h (fun _ => 1) 0 contDiff_const (by
      intro t
      rw [iteratedDeriv_const]
      simp [hM.ne'])
    rw [mul_zero] at h1
    have h2 := norm_le_zero_iff.mp h1
    rw [← h2]
    unfold S_mo_272525.moment S_mo_272525.modConv
    congr 1
    funext y
    simp
