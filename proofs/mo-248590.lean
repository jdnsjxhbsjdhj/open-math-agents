import OMAStatements.S_mo_248590
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_248590

theorem mon2 {k : Type*} [CommRing k] (d : Fin 2 →₀ ℕ) (c : k) :
    monomial d c = C c * (X 0 ^ d 0 * X 1 ^ d 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]

theorem mon3 {k : Type*} [CommRing k] (d : Fin 3 →₀ ℕ) (c : k) :
    monomial d c = C c * (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three]

theorem sign_mon {k : Type*} [CommRing k] (d : Fin 2 →₀ ℕ) (c : k) :
    signInv k (monomial d c) = monomial d ((-1) ^ (d 0 + d 1) * c) := by
  rw [mon2, mon2]
  simp only [signInv, map_mul, map_pow, aeval_X, algHom_C, algebraMap_eq, map_neg, map_one]
  rw [neg_pow (X 0 : MvPolynomial (Fin 2) k), neg_pow (X 1 : MvPolynomial (Fin 2) k), pow_add]
  ring

theorem sign_coeff {k : Type*} [CommRing k] (p : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ) :
    coeff d (signInv k p) = (-1) ^ (d 0 + d 1) * coeff d p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [sign_mon, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

theorem inv_iff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (p : MvPolynomial (Fin 2) k) :
    signInv k p = p ↔ ∀ d ∈ p.support, Even (d 0 + d 1) := by
  constructor
  · intro h d hd
    by_contra ho
    rw [Nat.not_even_iff_odd] at ho
    have h1 := sign_coeff p d
    rw [h, ho.neg_one_pow] at h1
    have h3 : 2 * coeff d p = 0 := by linear_combination h1
    exact (mem_support_iff.mp hd) ((mul_eq_zero.mp h3).resolve_left h2)
  · intro h
    ext d
    rw [sign_coeff]
    by_cases hd : d ∈ p.support
    · rw [(h d hd).neg_one_pow, one_mul]
    · rw [notMem_support_iff.mp hd, mul_zero]

theorem range_eq {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (a1Map k).range = invSubalg k := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    change signInv k (a1Map k p) = a1Map k p
    have : (signInv k).comp (a1Map k) = a1Map k := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [signInv, a1Map]
    exact DFunLike.congr_fun this p
  · intro p hp
    have h := (inv_iff h2 p).mp hp
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun d hd => ?_
    have he := h d hd
    refine ⟨C (coeff d p) * (X 0 ^ (d 0 / 2) * X 1 ^ (d 0 % 2) * X 2 ^ (d 1 / 2)), ?_⟩
    change a1Map k _ = _
    rw [mon2]
    simp only [a1Map, map_mul, map_pow, aeval_X, algHom_C, algebraMap_eq]
    simp only [Matrix.cons_val]
    have e0 : d 0 = 2 * (d 0 / 2) + d 0 % 2 := by omega
    have e1 : d 1 = 2 * (d 1 / 2) + d 0 % 2 := by
      rw [Nat.even_iff] at he; omega
    conv_rhs => rw [e0, e1]
    ring

theorem ker_eq (k : Type*) [Field k] :
    RingHom.ker (a1Map k).toRingHom = Ideal.span {a1Poly k} := by
  apply le_antisymm
  · intro p hp
    let q := Ideal.Quotient.mkₐ k (Ideal.span {a1Poly k})
    let S : MvPolynomial (Fin 2) k →ₗ[k] (MvPolynomial (Fin 3) k ⧸ Ideal.span {a1Poly k}) :=
      (basisMonomials (Fin 2) k).constr k
        (fun d => q (X 0 ^ (d 0 / 2) * X 1 ^ (d 0 % 2) * X 2 ^ (d 1 / 2)))
    have hS : ∀ d : Fin 2 →₀ ℕ, S (monomial d 1) =
        q (X 0 ^ (d 0 / 2) * X 1 ^ (d 0 % 2) * X 2 ^ (d 1 / 2)) := by
      intro d
      have := (basisMonomials (Fin 2) k).constr_basis k
        (fun d => q (X 0 ^ (d 0 / 2) * X 1 ^ (d 0 % 2) * X 2 ^ (d 1 / 2))) d
      rwa [coe_basisMonomials] at this
    have hrel : q (X 0) * q (X 2) = q (X 1) ^ 2 := by
      rw [← map_mul, ← map_pow, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hcomp : S ∘ₗ (a1Map k).toLinearMap = q.toLinearMap := by
      apply (basisMonomials (Fin 3) k).ext
      intro d
      rw [coe_basisMonomials]
      change S (a1Map k (monomial d 1)) = q (monomial d 1)
      have h1 : a1Map k (monomial d 1) =
          monomial (Finsupp.equivFunOnFinite.symm ![2 * d 0 + d 1, d 1 + 2 * d 2]) 1 := by
        rw [mon3, mon2]
        simp only [a1Map, map_mul, map_pow, aeval_X, algHom_C, algebraMap_eq,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        simp only [Matrix.cons_val]
        ring
      rw [h1, hS, mon3]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val, map_mul, map_pow,
        map_one, one_mul]
      have a1 : (2 * d 0 + d 1) / 2 = d 0 + d 1 / 2 := by omega
      have a2 : (2 * d 0 + d 1) % 2 = d 1 % 2 := by omega
      have a3 : (d 1 + 2 * d 2) / 2 = d 2 + d 1 / 2 := by omega
      have a4 : q (X 1) ^ d 1 = (q (X 0) * q (X 2)) ^ (d 1 / 2) * q (X 1) ^ (d 1 % 2) := by
        rw [hrel, ← pow_mul, ← pow_add]
        congr 1
        omega
      rw [a1, a2, a3, a4]
      ring
    have h0 : a1Map k p = 0 := hp
    have h3 : S (a1Map k p) = q p := DFunLike.congr_fun hcomp p
    rw [h0, map_zero] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm
  · rw [Ideal.span_singleton_le_iff_mem]
    change a1Map k (a1Poly k) = 0
    simp [a1Map, a1Poly]
    ring

end OMA_Helpers

open MvPolynomial OMA.S_mo_248590 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_248590.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    apply MvPolynomial.algHom_ext
    intro i
    simp [signInv]
  · intro k _ h2
    refine ⟨inv_iff h2, range_eq h2, ker_eq k, ⟨?_⟩⟩
    exact (Ideal.quotientEquivAlgOfEq k (ker_eq k).symm).trans
      ((Ideal.quotientKerEquivRange (a1Map k)).trans (Subalgebra.equivOfEq _ _ (range_eq h2)))
  · intro k _
    refine ⟨by simp [a1Poly], fun i => ?_⟩
    fin_cases i <;> simp [a1Poly, pderiv_X]
