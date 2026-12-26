import OMAStatements.S_mo_359913
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_359913

lemma quad1 {n : ℕ} (a b : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ k, ‖a k + t • b k‖ ^ 2)
      (∑ k, 2 * inner ℝ (a k + t • b k) (b k)) t := by
  apply HasDerivAt.fun_sum
  intro k _
  have h : HasDerivAt (fun t : ℝ => a k + t • b k) (b k) t := by
    simpa using ((hasDerivAt_id t).smul_const (b k)).const_add (a k)
  exact h.norm_sq

lemma quad2 {n : ℕ} (a b : Fin n → ℂ) (c : ℝ) :
    deriv (deriv (fun t : ℝ => c * ∑ k, ‖a k + t • b k‖ ^ 2)) 0
      = c * (2 * ∑ k, ‖b k‖ ^ 2) := by
  have e : deriv (fun t : ℝ => c * ∑ k, ‖a k + t • b k‖ ^ 2)
      = fun t => c * ∑ k, 2 * inner ℝ (a k + t • b k) (b k) := by
    funext t
    exact ((quad1 a b t).const_mul c).deriv
  rw [e, Finset.mul_sum]
  refine (HasDerivAt.const_mul c (HasDerivAt.fun_sum ?_)).deriv
  intro k _
  have h : HasDerivAt (fun t : ℝ => a k + t • b k) (b k) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (b k)).const_add (a k)
  have h2 := (h.inner ℝ (hasDerivAt_const (0:ℝ) (b k))).const_mul 2
  simpa [real_inner_self_eq_norm_sq] using h2

lemma line (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z d : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ) * d)) (deriv f (z + (t : ℂ) * d) * d) t := by
  have h1 : HasDerivAt (fun s : ℂ => z + s * d) d (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const d).const_add z
  exact (HasDerivAt.comp (t : ℂ) (hf _).hasDerivAt h1).comp_ofReal

lemma lap {n : ℕ} (γ : ℂ → Fin n → ℂ) (h : ∀ k, Differentiable ℂ (fun ζ => γ ζ k)) (z d : ℂ) :
    deriv (deriv (fun t : ℝ => ∑ k, ‖γ (z + (t : ℂ) * d) k‖ ^ 2)) 0
      = ∑ k, 2 * (inner ℝ (γ z k) (deriv (deriv (fun ζ => γ ζ k)) z * d * d)
          + ‖deriv (fun ζ => γ ζ k) z * d‖ ^ 2) := by
  have e : deriv (fun t : ℝ => ∑ k, ‖γ (z + (t : ℂ) * d) k‖ ^ 2)
      = fun t : ℝ => ∑ k, 2 * inner ℝ (γ (z + (t : ℂ) * d) k)
          (deriv (fun ζ => γ ζ k) (z + (t : ℂ) * d) * d) := by
    funext t
    refine (HasDerivAt.fun_sum ?_).deriv
    intro k _
    exact (line _ (h k) z d t).norm_sq
  rw [e]
  refine (HasDerivAt.fun_sum ?_).deriv
  intro k _
  have h1 := line _ (h k) z d 0
  have h2 := (line _ (h k).deriv z d 0).mul_const d
  have h3 := (h1.inner ℝ h2).const_mul 2
  simpa [real_inner_self_eq_norm_sq] using h3

lemma metric_self {n : ℕ} (v : HKSpace n) :
    hkMetric v v = ∑ k, ‖v.1 k‖ ^ 2 + ∑ k, ‖v.2 k‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.sq_norm, Complex.normSq_apply]

lemma sdd {n : ℕ} (x v : HKSpace n) :
    secondDirDeriv (fun y => -hklrMoment y) x v = ∑ k, ‖v.2 k‖ ^ 2 := by
  have e : (fun t : ℝ => -hklrMoment (x + t • v))
      = fun t : ℝ => (1/2 : ℝ) * ∑ k, ‖x.2 k + t • v.2 k‖ ^ 2 := by
    funext t
    simp [hklrMoment]
  unfold secondDirDeriv
  rw [e, quad2]
  ring

lemma leviJ {n : ℕ} (x v : HKSpace n) :
    leviForm hkJ (fun y => -hklrMoment y) x v = (1 / 4 : ℝ) * hkMetric v v := by
  rw [leviForm, sdd, sdd, metric_self]
  simp [hkJ, add_comm]

lemma metric_pos {n : ℕ} (v : HKSpace n) (hv : v ≠ 0) : 0 < hkMetric v v := by
  rw [metric_self]
  have h1 : 0 ≤ ∑ k, ‖v.1 k‖ ^ 2 := by positivity
  have h2 : 0 ≤ ∑ k, ‖v.2 k‖ ^ 2 := by positivity
  by_contra hc
  have e1 : ∑ k, ‖v.1 k‖ ^ 2 = 0 := by linarith
  have e2 : ∑ k, ‖v.2 k‖ ^ 2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at e1 e2
  apply hv
  ext k
  · simpa using e1 k (Finset.mem_univ k)
  · simpa using e2 k (Finset.mem_univ k)

lemma Omega_eq {n : ℕ} (u v : HKSpace n) :
    OmegaI u v = ∑ k, (u.1 k * v.2 k - u.2 k * v.1 k) := by
  simp only [OmegaI, omegaJ, omegaK, hkMetric, Complex.ofReal_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply Complex.ext <;> simp [hkJ, hkK, hkI] <;> ring

end OMA_Helpers

open OMA.S_mo_359913 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_359913.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n x u v lam
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · ext k <;> simp [hkI, ← mul_assoc]
    · ext k <;> simp [hkJ]
    · ext k <;> simp [hkK, hkJ, hkI, ← mul_assoc]
    · ext k <;> simp [hkK, hkJ, hkI]
    · intro hl
      have hl2 : lam.re * lam.re + lam.im * lam.im = 1 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, hl]; norm_num
      unfold omegaI hkMetric
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hkI, u1Act]
      linear_combination ((u.2 k).re * (v.2 k).im - (u.2 k).im * (v.2 k).re) * hl2
    · intro _
      rw [Omega_eq, Omega_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [u1Act]
      ring
    · have h := ((quad1 x.2 v.2 0).const_mul (-(1/2:ℝ))).deriv
      refine Eq.trans h ?_
      rw [Finset.mul_sum]
      unfold omegaI hkMetric
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hkI, u1Vec, Complex.inner]
      ring
  · intro n x v
    refine ⟨leviJ x v, ?_, fun hv => ?_⟩
    · rw [leviForm, sdd, sdd]
      simp [hkI]
      ring
    · rw [leviJ]
      have := metric_pos v hv
      positivity
  · intro N γ h z
    have h1 := lap γ h z 1
    have h2 := lap γ h z Complex.I
    simp only [mul_one] at h1
    unfold realLaplacian stdExhaustion
    rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc _ Complex.I Complex.I, Complex.I_mul_I, mul_neg_one, inner_neg_right,
      norm_mul, Complex.norm_I]
    ring
  · intro N X hX R
    have hc : Continuous (stdExhaustion N) := by unfold stdExhaustion; fun_prop
    refine (isCompact_closedBall (0 : Fin N → ℂ) (|R| + 1)).of_isClosed_subset
      (hX.inter (isClosed_le hc continuous_const)) ?_
    rintro z ⟨_, hz⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have h1 : ‖z k‖ ^ 2 ≤ stdExhaustion N z :=
      Finset.single_le_sum (f := fun k => ‖z k‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ k)
    have h2 : stdExhaustion N z ≤ R := hz
    nlinarith [le_abs_self R, abs_nonneg R, norm_nonneg (z k)]
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp [a1Cone]
  · intro v
    have e : (fun t : ℝ => (t • v) 0 * (t • v) 1 - ((t • v) 2) ^ 2)
        = fun t : ℝ => (t ^ 2) • (v 0 * v 1 - v 2 ^ 2) := by
      funext t
      simp
      ring
    rw [e]
    have := ((hasDerivAt_pow 2 (0:ℝ)).smul_const (v 0 * v 1 - v 2 ^ 2)).deriv
    simpa using this
  · intro p _ hp
    simp [naiveBadFn, hp]
  · intro r h0 h1 ζ hζ
    have hz : ζ ≠ 0 := by
      rintro rfl
      simp at hζ
      linarith
    refine ⟨by simp [axesSpace], ?_⟩
    simp [naiveBadFn, hz, hζ]
    rw [abs_of_pos h0]
    exact h1
