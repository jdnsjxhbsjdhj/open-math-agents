import OMAStatements.S_mo_347601

theorem OMA.solution : type_of% @OMA.S_mo_347601.main := by
  grind

namespace OMA.S_mo_347601.Inverse

open Polynomial
variable {n : ℕ} {a b : Fin n → ℝ} {x : ℝ}

private theorem cofactor_ne (hb : Function.Injective b) (i : Fin n) :
    (cofactor b i).eval (b i) ≠ 0 := by
  simp only [cofactor, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun he => (Finset.mem_erase.mp hj).1 (hb he).symm

theorem eval_node (a b : Fin n → ℝ) (x : ℝ) (i : Fin n) :
    (normalized a b x).eval (b i) = a i / (n*x) * (cofactor b i).eval (b i) := by
  have hp : (poles b).eval (b i) = 0 := by
    simp only [poles, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [normalized, eval_add, hp, zero_add, eval_finsetSum, Finset.sum_eq_single i]
  · rw [eval_mul, eval_C]
  · intro j _ hji
    rw [eval_mul, cofactor, eval_prod, Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp), mul_zero]
  · simp

/-- For distinct poles the inverse problem has a unique solution, and the
pointwise signs of the recovered values decide positive realizability. -/
theorem inverse_iff (hn : 0 < n) (hx : 0 < x) (hb : Function.Injective b)
    (F : ℝ[X]) (hm : F.Monic) (hd : F.natDegree = n) :
    normalized a b x = F ↔ a = recover F b x := by
  have hnx : (n : ℝ) * x ≠ 0 := by positivity
  constructor
  · rintro rfl
    funext i
    rw [recover, eval_node]
    have hi := cofactor_ne hb i
    field_simp
  · rintro rfl
    have hdeg : F.degree = (poles b).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd, poles, ← Lagrange.nodal_eq,
        Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]
    have hlt : (F - poles b).degree < (Finset.univ : Finset (Fin n)).card := by
      have h := degree_sub_lt_left hdeg hm.ne_zero
        (hm.trans (monic_prod_X_sub_C b Finset.univ).symm)
      rwa [hdeg, poles, ← Lagrange.nodal_eq, Lagrange.degree_nodal] at h
    rw [normalized, add_comm, ← eq_sub_iff_add_eq]
    conv_rhs => rw [Lagrange.eq_interpolate hb.injOn hlt, Lagrange.interpolate_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hp : (poles b).eval (b i) = 0 := Lagrange.eval_nodal_at_node hi
    rw [eval_sub, hp, sub_zero]
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib,
      ← map_prod, ← mul_assoc, ← map_mul]
    unfold recover cofactor
    rw [eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    congr 2
    rw [div_right_comm, mul_div_cancel_left₀ _ hnx, div_eq_mul_inv, Finset.prod_inv_distrib]

theorem positive_iff (hn : 0 < n) (hx : 0 < x) (hb : Function.Injective b)
    (F : ℝ[X]) (hm : F.Monic) (hd : F.natDegree = n) :
    (∃ a, (∀ i, 0 < a i) ∧ normalized a b x = F) ↔ ∀ i, 0 < recover F b x i := by
  simp_rw [inverse_iff hn hx hb F hm hd]
  simp

/-- Expand all summands, retaining the multiplicity factor n, even for repeated poles. -/
theorem normalization (hn : 0 < n) (hx : 0 < x) (a b : Fin n → ℝ) (t : ℝ) :
    original a b x t = (-1 : ℝ)^n * n * (normalized a b x).eval t := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hs0 : (n : ℝ) * (poles b).eval t = ∑ _i : Fin n, (poles b).eval t := by simp
  rw [normalized, eval_add, eval_finsetSum, mul_add, mul_assoc, hs0, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : (poles b).eval t = (t - b i) * (cofactor b i).eval t := by
    rw [poles, ← Finset.mul_prod_erase _ _ hi, eval_mul, eval_sub, eval_X, eval_C, cofactor]
  have hs : (∏ j ∈ Finset.univ.erase i, (b j - t)) =
      -((-1 : ℝ)^n) * (cofactor b i).eval t := by
    simp only [cofactor, eval_prod, eval_sub, eval_X, eval_C]
    simp_rw [show ∀ j, b j - t = -1 * (t - b j) by intro j; ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hi,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    nth_rw 2 [show n = n - 1 + 1 by omega]
    rw [pow_succ]
    ring
  rw [hs, hp, eval_mul, eval_C]
  field_simp
  ring

theorem root_iff (hn : 0 < n) (hx : 0 < x) (a b : Fin n → ℝ) (t : ℝ)
    (ht : ∀ i, t ≠ b i) :
    original a b x t = 0 ↔ ∑ i, a i / (b i - t) = n*x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hq : (poles b).eval t ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i _ => ht i)
  have h : (normalized a b x).eval t =
      (poles b).eval t * (1 - (∑ i, a i / (b i - t)) / (n*x)) := by
    rw [normalized, eval_add, eval_finsetSum, mul_sub, mul_one, Finset.sum_div, Finset.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : b i - t ≠ 0 := sub_ne_zero.mpr (ht i).symm
    rw [eval_mul, eval_C, poles, ← Finset.mul_prod_erase _ _ hi, eval_mul, eval_sub, eval_X,
      eval_C, cofactor]
    field_simp
    ring
  rw [normalization hn hx, h, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    eq_comm (a := (1 : ℝ)), div_eq_iff (mul_ne_zero hn' hx.ne'), one_mul]
  simp [hq, hn', pow_ne_zero n (show (-1 : ℝ) ≠ 0 by norm_num)]

end OMA.S_mo_347601.Inverse
