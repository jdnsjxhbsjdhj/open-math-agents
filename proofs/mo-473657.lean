import OMAStatements.S_mo_473657
import Mathlib

open OMA.S_mo_473657

theorem OMA.solution : type_of% @OMA.S_mo_473657.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) S_k-symmetry of summation Abel-Jacobi map
    intro X J _ ψ k x σ
    exact Equiv.sum_comp σ (fun i => ψ (x i))
  · -- (2) Concatenation additivity
    intro X J _ ψ k l x y
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  · -- (3) Diagonal contrast between subtraction and summation
    intro X J _ ψ x
    exact ⟨sub_self _, (two_nsmul (ψ x)).symm⟩
  · -- (4) Genus-0 Abel theorem: affine fiber C^{k-1} of fixed-trace monic polynomials
    intro k s hk
    have hcoeff_sum : ∀ (a : Fin (k - 1) → ℂ) (m : ℕ),
        (∑ j : Fin (k - 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)).coeff m =
          if h : m < k - 1 then a ⟨m, h⟩ else 0 := fun a m => by
      rw [Polynomial.finset_sum_coeff]
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hm : m < k - 1
      · simp only [hm, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro j _ hne
          have : m ≠ (j : ℕ) := fun heq => hne (Fin.ext heq.symm)
          simp [this]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp only [hm, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : m ≠ (j : ℕ) := by omega
        simp [this]
    constructor
    · intro a b hab
      ext j
      have hc := congr_arg (fun P : Polynomial ℂ => P.coeff (j : ℕ)) hab
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, hcoeff_sum] at hc
      have hjk : (j : ℕ) ≠ k := by omega
      have hjk1 : (j : ℕ) ≠ k - 1 := by omega
      have hjlt : (j : ℕ) < k - 1 := j.isLt
      simp [hjk, hjk1, hjlt] at hc
      exact hc
    · intro a
      constructor
      · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, hcoeff_sum]
        have hk1 : k ≠ k - 1 := by omega
        have hklt : ¬ k < k - 1 := by omega
        simp [hk1, hklt]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, hcoeff_sum]
        have hk1 : k - 1 ≠ k := by omega
        have hklt : ¬ k - 1 < k - 1 := by omega
        simp [hk1, hklt]
  · -- (5) Riemann-Roch fiber dimension
    intro k g _ _; omega
