import OMAStatements.S_mo_481937
import Mathlib

namespace OMA.P_mo_481937

open OMA.S_mo_481937

private lemma pseudoRefl_monomial {k : Type*} [Field k] (ζ : k) (e : Fin 2 →₀ ℕ) (c : k) :
    pseudoRefl ζ (MvPolynomial.monomial e c) =
      MvPolynomial.monomial e (ζ ^ e 0 * c) := by
  unfold pseudoRefl
  rw [MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_pow,
    ← map_pow, MvPolynomial.algebraMap_eq]
  rw [MvPolynomial.monomial_eq]
  rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rw [Fin.prod_univ_two]
  simp only [map_mul]
  ring

private lemma pseudoRefl_coeff {k : Type*} [Field k] (ζ : k) (p : MvPolynomial (Fin 2) k)
    (e : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff e (pseudoRefl ζ p) = ζ ^ e 0 * MvPolynomial.coeff e p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [pseudoRefl_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d = e
    · subst h; simp
    · simp [h]
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, hp, hq, mul_add]

end OMA.P_mo_481937

open OMA.P_mo_481937 OMA.S_mo_481937 in
theorem OMA.solution : type_of% @OMA.S_mo_481937.main := by
  intro k _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N _ inter kY qStarKY R C qPushC hram hproj hpos
    have hsum : inter qStarKY C + inter R C = 0 := by
      have h1 : inter (qStarKY + R) C = 0 := by rw [hram]; simp
      simpa only [map_add, AddMonoidHom.add_apply] using h1
    have heq : inter (-kY) qPushC = inter R C := by
      rw [map_neg, AddMonoidHom.neg_apply, hproj]; linarith
    exact ⟨heq, by linarith⟩
  · intro n _ ζ hζ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      rw [← pow_add, hζ.pow_eq_one_iff_dvd]
    · intro a b ha hb h
      interval_cases a <;> interval_cases b
      · norm_num at h
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · norm_num at h
    · intro p
      constructor
      · intro h e he
        have hc : MvPolynomial.coeff e p ≠ 0 := MvPolynomial.mem_support_iff.mp he
        have heq : MvPolynomial.coeff e (pseudoRefl ζ p) = MvPolynomial.coeff e p := by rw [h]
        rw [pseudoRefl_coeff] at heq
        have hz : ζ ^ e 0 = 1 := mul_right_cancel₀ hc (by rwa [one_mul])
        exact hζ.dvd_of_pow_eq_one (e 0) hz
      · intro h
        ext e
        rw [pseudoRefl_coeff]
        by_cases he : e ∈ p.support
        · rw [(hζ.pow_eq_one_iff_dvd _).mpr (h e he), one_mul]
        · rw [MvPolynomial.notMem_support_iff.mp he, mul_zero]
    · intro i j
      constructor
      · intro h
        have h1 := h 1 1
        simp only [monomAct, mul_one, one_pow, mul_one, ← pow_add] at h1
        exact hζ.dvd_of_pow_eq_one (i + j) h1
      · intro hd x y
        simp only [monomAct, mul_pow]
        have heq : ζ ^ i * x ^ i * (ζ ^ j * y ^ j) = ζ ^ (i + j) * (x ^ i * y ^ j) := by
          rw [pow_add]; ring
        rw [heq, (hζ.pow_eq_one_iff_dvd _).mpr hd, one_mul]
    · intro x
      rw [Polynomial.derivative_X_pow]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    · intro m
      constructor
      · rintro ⟨z, hz, h⟩
        have h1 : ζ ^ m = 1 := mul_right_cancel₀ hz (by rwa [one_mul])
        exact hζ.dvd_of_pow_eq_one m h1
      · intro hd
        exact ⟨1, one_ne_zero, by rw [(hζ.pow_eq_one_iff_dvd _).mpr hd, mul_one]⟩
  · intro x y
    refine ⟨by ring, fun u v w h => ⟨?_, ?_⟩⟩
    · intro hu; rw [hu, zero_mul] at h; exact eq_zero_of_pow_eq_zero h.symm
    · intro hw; rw [hw, mul_zero] at h; exact eq_zero_of_pow_eq_zero h.symm
  · intro r g
    dsimp only
    have hR : ∑ i : Fin r, (2 * (g i : ℤ) - 2) = -∑ i : Fin r, (2 - 2 * (g i : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    refine ⟨hR, fun kY2 eY hk he => by omega⟩
  · intro g kY2 eY hk he
    omega
