import OMAStatements.S_mo_236019
import Mathlib

open OMA.S_mo_236019

theorem OMA.solution : type_of% @OMA.S_mo_236019.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Unimodularity of Haar sum on finite groups
    intro G _ _ R _ f h
    refine ⟨?_, ?_, ?_⟩
    · exact Equiv.sum_comp (Equiv.mulLeft h) f
    · exact Equiv.sum_comp (Equiv.mulRight h) f
    · exact Equiv.sum_comp (Equiv.inv G) f
  · -- (2) Plancherel/Parseval identity (f* * f)(1) = sum ||f(g)||^2
    intro G _ _ f
    have hval : gConv (gStar f) f 1 = ((∑ g : G, ‖f g‖ ^ 2 : ℝ) : ℂ) := by
      unfold gConv gStar
      have h1 : (∑ g : G, starRingEnd ℂ (f g⁻¹) * f (g⁻¹ * 1)) =
          ∑ g : G, starRingEnd ℂ (f g) * f g := by
        simpa only [mul_one, Equiv.inv_apply] using
          Equiv.sum_comp (Equiv.inv G) (fun g : G => starRingEnd ℂ (f g) * f g)
      rw [h1, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    refine ⟨hval, ?_⟩
    rw [hval, Complex.ofReal_eq_zero]
    constructor
    · intro h0 g
      have hg := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ‖f x‖).mp h0
        g (Finset.mem_univ g)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hg)
    · intro hall; exact Finset.sum_eq_zero fun g _ => by simp [hall g]
  · -- (3) Self-adjoint real eigenvalues and eigenvector orthogonality
    intro E _ _ A hsym
    have hreal : ∀ (lam : ℂ) (v : E), v ≠ 0 → A v = lam • v → lam.im = 0 := fun lam v hv heig => by
      have h1 : inner ℂ (A v) v = starRingEnd ℂ lam * inner ℂ v v := by
        rw [heig, inner_smul_left]
      have h2 : inner ℂ v (A v) = lam * inner ℂ v v := by
        rw [heig, inner_smul_right]
      have heq : (starRingEnd ℂ lam - lam) * inner ℂ v v = 0 := by
        linear_combination h1.symm.trans ((hsym v v).trans h2)
      have hvv_ne : inner ℂ v v ≠ 0 := by
        intro h0
        exact hv (inner_self_eq_zero.mp h0)
      have hconj : starRingEnd ℂ lam = lam := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hvv_ne)
      have him := congr_arg Complex.im hconj
      simp only [Complex.conj_im] at him
      linarith
    refine ⟨hreal, fun lam₁ lam₂ u v hu hv hne => ?_⟩
    have h1 : inner ℂ (A u) v = starRingEnd ℂ lam₁ * inner ℂ u v := by
      rw [hu, inner_smul_left]
    have h2 : inner ℂ u (A v) = lam₂ * inner ℂ u v := by
      rw [hv, inner_smul_right]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have him := hreal lam₁ u hu0 hu
      have hconj1 : starRingEnd ℂ lam₁ = lam₁ := by
        apply Complex.ext <;> simp [him]
      rw [hconj1] at h1
      have hsub : (lam₁ - lam₂) * inner ℂ u v = 0 := by
        linear_combination h1.symm.trans ((hsym u v).trans h2)
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  · -- (4) Nonnegativity of sum-of-squares Laplacian L = sum_k X_k* X_k
    intro E _ _ m X Xs hadj u
    have hinner : inner ℂ (∑ k : Fin m, Xs k (X k u)) u =
        ((∑ k : Fin m, ‖X k u‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : inner ℂ (Xs k (X k u)) u = inner ℂ (X k u) (X k u) := by
        rw [← inner_conj_symm (Xs k (X k u)) u, ← hadj k u (X k u), inner_conj_symm]
      rw [h1, inner_self_eq_norm_sq_to_K]
      simp [sq]
    refine ⟨by rw [hinner, Complex.ofReal_re], fun lam hu heig => ?_⟩
    rw [heig, inner_smul_left] at hinner
    have hnorm_pos : 0 < ‖u‖ ^ 2 := by
      have : 0 < ‖u‖ := norm_pos_iff.mpr hu
      positivity
    have huu : inner ℂ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [huu] at hinner
    have hre := congr_arg Complex.re hinner
    have him := congr_arg Complex.im hinner
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre him
    have hsum_nn : 0 ≤ ∑ k : Fin m, ‖X k u‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    exact ⟨by nlinarith, by nlinarith⟩
