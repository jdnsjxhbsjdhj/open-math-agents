import OMAStatements.S_mo_219786
import Mathlib

open OMA.S_mo_219786 in
theorem OMA.solution : type_of% @OMA.S_mo_219786.main := by
  intro K _ q η τ N n k μ i p
  have hadd : ∀ a : K, ∀ m r : ℕ,
      qPoch a q (m + r) = qPoch a q m * qPoch (a * q ^ m) q r := by
    intro a m r
    unfold qPoch
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [pow_add]; ring
  refine ⟨hadd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h
    unfold jCoeff
    have h1 : ∀ j, qPoch (q * μ j / μ i) q (k + 1)
        = qPoch (q * μ j / μ i) q k * (1 - (μ j / μ i) * q ^ (k + 1)) := by
      intro j
      unfold qPoch
      rw [Finset.prod_range_succ]
      congr 1
      rw [pow_succ]; ring
    have h2 : ∏ j, qPoch (q * μ j / μ i) q (k + 1) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      unfold qPoch
      exact Finset.prod_ne_zero_iff.mpr fun r hr => h j r (Finset.mem_range.mp hr)
    have h3 : ∏ j, qPoch (q * μ j / μ i) q (k + 1)
        = (∏ j, qPoch (q * μ j / μ i) q k) * ∏ j, (1 - (μ j / μ i) * q ^ (k + 1)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => h1 j
    have h4 : qPoch (q * η * q ^ (n * k)) q n
        = ∏ r ∈ Finset.range n, (1 - η * q ^ (r + 1) * q ^ (n * k)) := by
      unfold qPoch
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [pow_succ]; ring
    rw [h3] at h2 ⊢
    have h5 := left_ne_zero_of_mul h2
    have h6 := right_ne_zero_of_mul h2
    rw [Nat.mul_succ, hadd, h4]
    generalize (∏ j, qPoch (q * μ j / μ i) q k) = A at *
    generalize (∏ j, (1 - (μ j / μ i) * q ^ (k + 1))) = B at *
    generalize (∏ r ∈ Finset.range n, (1 - η * q ^ (r + 1) * q ^ (n * k))) = C at *
    field_simp
  · intro x
    simp [qkRelPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  · simp [qkRelPoly, Polynomial.eval_prod, sub_eq_zero]
  · have h1 : (∏ j : Fin (N + 1), (Polynomial.X - Polynomial.C (μ j))).coeff (N + 1) = 1 := by
      have hm := Polynomial.monic_prod_X_sub_C μ Finset.univ
      have hd : (∏ j : Fin (N + 1), (Polynomial.X - Polynomial.C (μ j))).natDegree = N + 1 := by
        simp
      have := hm.coeff_natDegree
      rwa [hd] at this
    have h2 : ((Polynomial.X - Polynomial.C η) ^ (N + 1)).coeff (N + 1) = 1 := by
      have hm := (Polynomial.monic_X_sub_C η).pow (N + 1)
      have hd : ((Polynomial.X - Polynomial.C η) ^ (N + 1)).natDegree = N + 1 := by
        simp
      have := hm.coeff_natDegree
      rwa [hd] at this
    unfold qkRelPoly
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, h1, h2, mul_one]
  · intro a b
    constructor <;> ring
  · intro hμ
    have h := Lagrange.sum_basis (s := (Finset.univ : Finset (Fin (N + 1)))) (v := μ)
      hμ.injOn Finset.univ_nonempty
    have h' := congrArg (Polynomial.eval p) h
    rw [Polynomial.eval_finset_sum, Polynomial.eval_one] at h'
    rw [← h']
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold Lagrange.basis
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]
