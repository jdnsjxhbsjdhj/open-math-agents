import OMAStatements.S_mo_372916
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_372916

lemma alt_eq {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (f : (Fin 3 → R) [⋀^Fin 3]→ₗ[R] N) (v : Fin 3 → (Fin 3 → R)) :
    f v = (Pi.basisFun R (Fin 3)).det v • f (Pi.basisFun R (Fin 3)) := by
  have h : f = (LinearMap.toSpanSingleton R N (f (Pi.basisFun R (Fin 3)))).compAlternatingMap
      (Pi.basisFun R (Fin 3)).det := by
    refine Module.Basis.ext_alternating (Pi.basisFun R (Fin 3)) fun i hi => ?_
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change f (Pi.basisFun R (Fin 3) ∘ σ) = (Pi.basisFun R (Fin 3)).det
      (Pi.basisFun R (Fin 3) ∘ σ) • f (Pi.basisFun R (Fin 3))
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Module.Basis.det_self, smul_assoc,
      one_smul]
  exact congrArg (fun k => k v) h

lemma map_eq (R : Type) [CommRing R] (g : Module.End R (Fin 3 → R))
    (x : ⋀[R]^3 (Fin 3 → R)) : exteriorPower.map 3 g x = LinearMap.det g • x := by
  have h : exteriorPower.map 3 g = LinearMap.det g • LinearMap.id := by
    apply exteriorPower.linearMap_ext
    ext1 v
    change exteriorPower.map 3 g (exteriorPower.ιMulti R 3 v) =
      LinearMap.det g • exteriorPower.ιMulti R 3 v
    rw [exteriorPower.map_apply_ιMulti, alt_eq _ (g ∘ v), Module.Basis.det_comp, mul_smul,
      ← alt_eq]
  rw [h]; rfl

lemma det_J : J.det = -1 := by
  simp [J, Matrix.det_diagonal, Fin.prod_univ_three]

lemma simil_det {A : Matrix (Fin 3) (Fin 3) ℂ} {nu : ℝ} (h : IsSimil A nu) :
    star A.det * A.det = (nu : ℂ) ^ 3 := by
  have := congrArg Matrix.det h.1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, det_J] at this
  simp only [Fintype.card_fin] at this
  linear_combination -this

lemma simil_mul {A B : Matrix (Fin 3) (Fin 3) ℂ} {nu mu : ℝ} (hA : IsSimil A nu)
    (hB : IsSimil B mu) : IsSimil (A * B) (nu * mu) := by
  refine ⟨?_, mul_ne_zero hA.2 hB.2⟩
  calc (A * B).conjTranspose * J * (A * B)
      = B.conjTranspose * (A.conjTranspose * J * A) * B := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [hA.1, Matrix.mul_smul, Matrix.smul_mul, hB.1, smul_smul]
        push_cast; rfl

lemma simil_unit {A : Matrix (Fin 3) (Fin 3) ℂ} {nu : ℝ} (h : IsSimil A nu) :
    IsUnit A.det := by
  have h1 := simil_det h
  have h2 : (nu : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast h.2)
  rw [← h1] at h2
  exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h2)

lemma simil_inv {A : Matrix (Fin 3) (Fin 3) ℂ} {nu : ℝ} (h : IsSimil A nu) :
    IsSimil A⁻¹ nu⁻¹ := by
  refine ⟨?_, inv_ne_zero h.2⟩
  have hn : (nu : ℂ) ≠ 0 := by exact_mod_cast h.2
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (simil_unit h)
  have h2 : (A⁻¹).conjTranspose * A.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  have h3 : (A⁻¹).conjTranspose * (A.conjTranspose * J * A) * A⁻¹ = J := by
    calc _ = ((A⁻¹).conjTranspose * A.conjTranspose) * J * (A * A⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = J := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  rw [h.1, Matrix.mul_smul, Matrix.smul_mul] at h3
  rw [Complex.ofReal_inv, eq_inv_smul_iff₀ hn, h3]

lemma simil_hodge {z : ℂ} (hz : z ≠ 0) : IsSimil (hodge z) (Complex.normSq z) := by
  refine ⟨?_, fun h => hz (Complex.normSq_eq_zero.1 h)⟩
  rw [Complex.normSq_eq_conj_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodge, J, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, mul_comm]

lemma theta_hodge {z : ℂ} (hz : z ≠ 0) : (hodge z).det / (Complex.normSq z : ℂ) = z := by
  have hs : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).2 hz
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [hodge, Matrix.det_diagonal, Fin.prod_univ_three]
  simp
  field_simp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_372916 in
theorem OMA.solution : type_of% @OMA.S_mo_372916.main := by
  refine ⟨fun R _ g x => map_eq R g x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _
    rw [exteriorPower.finrank_eq]
    simp
  · intro A B nu mu hA hB
    refine ⟨simil_mul hA hB, ?_⟩
    simp only [theta, Matrix.det_mul, Complex.ofReal_mul]
    exact mul_div_mul_comm _ _ _ _
  · intro A nu h
    have hn : (nu : ℂ) ≠ 0 := by exact_mod_cast h.2
    have h1 := simil_det h
    have h2 : star (nu : ℂ) = nu := Complex.conj_ofReal nu
    rw [theta, star_div₀, h2, div_mul_div_comm, h1]
    field_simp
  · intro z hz
    exact ⟨simil_hodge hz, theta_hodge hz⟩
  · intro g mu hg z hz
    constructor
    · have := simil_mul (simil_mul hg (simil_hodge hz)) (simil_inv hg)
      rwa [mul_comm mu, mul_inv_cancel_right₀ hg.2] at this
    · rw [theta, Matrix.det_conj ((Matrix.isUnit_iff_isUnit_det g).2 (simil_unit hg))]
      exact theta_hodge hz
  · intro k hk
    constructor
    · intro h
      have hz : (1 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
      have h1 := h _ hz
      have hs : star (1 + Complex.I) = 1 - Complex.I := by
        simp [sub_eq_add_neg]
      have h2 : (1 + Complex.I) * (1 - Complex.I) = 2 := by
        linear_combination -Complex.I_sq
      rw [hs, h2, div_eq_iff two_ne_zero] at h1
      interval_cases k
      · have := congrArg Complex.re h1
        norm_num [pow_succ] at this
      · have := congrArg Complex.im h1
        norm_num [pow_succ] at this
      · rfl
      · have := congrArg Complex.re h1
        norm_num [pow_succ] at this
    · rintro rfl z hz
      have hs : star z ≠ 0 := star_ne_zero.2 hz
      rw [div_eq_iff (mul_ne_zero hz hs)]
      ring
