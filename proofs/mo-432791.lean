import OMAStatements.S_mo_432791
import Mathlib

lemma oma_mo432791_iter {m} (c : Fin m → ℂ) (k) : (∀ z, (c * ·)^[k] z = z) ↔ ∀ i, c i ^ k = 1 := by
  rw [mul_left_iterate]
  exact ⟨fun h i => by simpa using congrFun (h 1) i, fun h z => by funext i; simp [h]⟩

open OMA.S_mo_432791 Complex Finset in
theorem OMA.solution : type_of% @OMA.S_mo_432791.main := by
  refine ⟨fun m P z h => ?_, ?_, fun m w d P hd h t z => ?_, fun m w d hd z => ?_,
    fun m a ha c z => ?_, fun m a k ha => ?_, (and_iff_left_of_imp fun hG m a hm ha => ?_).2 ?_⟩
  -- 1: the Milnor map has modulus one
  simp [milnorMap, h]
  -- 2: the flow preserves the sphere
  simp [monodromyFlow, norm_exp]
  -- 3: equivariance of P and of the Milnor map
  have hd : (d : ℂ) ≠ 0 := by norm_cast; omega
  refine (and_iff_left_of_imp fun e _ => ?_).2 ?_
  simp [milnorMap, e, norm_exp, mul_div_assoc]
  convert h (exp (2 * Real.pi * I * t / d)) z using 2
  funext i; simp only [monodromyFlow, ← exp_nat_mul]; ring_nf
  rw [← exp_nat_mul, mul_div_cancel₀ _ hd]
  -- 4: the time-one map has order dividing d
  have hd : (d : ℂ) ≠ 0 := by norm_cast; omega
  refine (oma_mo432791_iter _ d).2 (fun i => ?_) z
  rw [← exp_nat_mul, exp_eq_one_iff]
  use w i
  push_cast
  field
  -- 5: Brieskorn-Pham polynomials are weighted homogeneous
  simp [brieskornFun, mul_sum, mul_pow, ← pow_mul, Nat.div_mul_cancel (dvd_prod_of_mem a (mem_univ _))]
  -- 6: order of the Brieskorn monodromy
  exact (oma_mo432791_iter _ k).trans
    (forall_congr' fun i => (isPrimitiveRoot_exp _ (ne_of_gt (ha i))).pow_eq_one_iff_dvd k)
  -- 8: trace formula and vanishing Lefschetz number (uses 7 as hG)
  refine (and_iff_left_of_imp fun h => ?_).2 ?_
  rw [h, ← pow_add, Odd.neg_one_pow ⟨m - 1, by omega⟩]; simp
  rw [← Fin.prod_const, ← prod_congr rfl fun i _ => hG _ (ha i), Fintype.prod_sum]
  rfl
  -- 7: the nontrivial a-th roots of unity sum to -1
  rintro (_ | n) ha
  omega
  have h := (isPrimitiveRoot_exp _ (by omega)).geom_sum_eq_zero ha
  rw [sum_range_succ', ← Fin.sum_univ_eq_sum_range, pow_zero] at h
  rw [Nat.add_sub_cancel, ← eq_neg_of_add_eq_zero_left h]
  exact sum_congr rfl fun j _ => by rw [← exp_nat_mul]; ring_nf
