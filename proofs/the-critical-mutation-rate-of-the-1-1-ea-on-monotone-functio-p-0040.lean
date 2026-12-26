import OMAStatements.S_the_critical_mutation_rate_of_the_1_1_ea_on_monotone_functio_p_0040
import Mathlib

namespace OMA_Helpers

open OMA.S_the_critical_mutation_rate_of_the_1_1_ea_on_monotone_functio_p_0040

/-- No rate at most 2 is critical. -/
theorem no_root (d : ℝ) (hd : d ≤ 2) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    d * x - Real.exp (-(d * (1 - x))) - x / (1 - x) ≠ 0 := by
  intro he
  have h8 : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h : 3 - d * (1 - x) ≤ 8 * Real.exp (-(d * (1 - x))) := by
    have ha := Real.add_one_le_exp (2 + -(d * (1 - x)))
    rw [Real.exp_add] at ha
    nlinarith [mul_lt_mul_of_pos_right h8 (Real.exp_pos (-(d * (1 - x))))]
  have he' := (eq_div_iff (by linarith : 1 - x ≠ 0)).mp (sub_eq_zero.mp he)
  have he2 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 - x)
  have hd2 := mul_le_mul_of_nonneg_right hd (show 0 ≤ (1 - x) * (1 + 7 * x) from
    mul_nonneg (by linarith) (by linarith))
  nlinarith [sq_nonneg (x - 1/4), sq_nonneg x]

/-- The number of ones. -/
noncomputable def ones (x : Fin 2 → Bool) : ℝ := ∑ i, if x i = true then (1 : ℝ) else 0

theorem ones_mono : IsMonotone ones := by
  intro x y h hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  apply Finset.sum_lt_sum
  · intro j _
    have := h j
    cases hx : x j <;> cases hy : y j <;> simp_all
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    have := h i
    cases hx : x i <;> cases hy : y i <;> simp_all

theorem mut_nonneg (x y : Fin 2 → Bool) : 0 ≤ mutProb 1 x y :=
  Finset.prod_nonneg (fun i _ => by split_ifs <;> norm_num)

theorem inner_nonneg (x z : Fin 2 → Bool) : 0 ≤ ∑ y, mutProb 1 x y *
    (if ones x ≤ ones y then (if y = z then (1 : ℝ) else 0) else (if x = z then 1 else 0)) :=
  Finset.sum_nonneg (fun y _ => mul_nonneg (mut_nonneg x y) (by split_ifs <;> norm_num))

theorem law_nonneg (t : ℕ) (z : Fin 2 → Bool) : 0 ≤ law ones 1 t z := by
  induction t generalizing z with
  | zero => simp only [law]; positivity
  | succ t ih => exact Finset.sum_nonneg (fun x _ => mul_nonneg (ih x) (inner_nonneg x z))

theorem step (t : ℕ) (a b : Fin 2 → Bool) (hm : mutProb 1 a b = 1) (hf : ones a ≤ ones b) :
    law ones 1 t a ≤ law ones 1 (t + 1) b := by
  have h1 : (1 : ℝ) ≤ ∑ y, mutProb 1 a y *
      (if ones a ≤ ones y then (if y = b then (1 : ℝ) else 0) else (if a = b then 1 else 0)) := by
    refine le_trans ?_ (Finset.single_le_sum (fun y _ => mul_nonneg (mut_nonneg a y)
      (by split_ifs <;> norm_num)) (Finset.mem_univ b))
    simp [hm, hf]
  refine le_trans (le_mul_of_one_le_right (law_nonneg t a) h1) ?_
  exact Finset.single_le_sum (f := fun x => law ones 1 t x * ∑ y, mutProb 1 x y *
      (if ones x ≤ ones y then (if y = b then (1 : ℝ) else 0) else (if x = b then 1 else 0)))
    (fun x _ => mul_nonneg (law_nonneg t x) (inner_nonneg x b)) (Finset.mem_univ a)

theorem cycle (t : ℕ) : 1 / 4 ≤ law ones 1 t ![false, true] ∧
    1 / 4 ≤ law ones 1 t ![true, false] := by
  induction t with
  | zero => constructor <;> norm_num [law]
  | succ t ih =>
    exact ⟨ih.2.trans (step t _ _ (by simp [mutProb]) (by norm_num [ones, Fin.sum_univ_two, -Finset.sum_boole])),
      ih.1.trans (step t _ _ (by simp [mutProb]) (by norm_num [ones, Fin.sum_univ_two, -Finset.sum_boole]))⟩

theorem tail_ge (t : ℕ) : 1 / 4 ≤ tail ones 1 t := by
  refine (cycle t).1.trans (Finset.single_le_sum (f := fun z => law ones 1 t z)
    (fun z _ => law_nonneg t z) ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro h
  simpa using congrFun h 0

theorem time_top : expectedTime ones 1 = ⊤ := by
  apply top_unique
  calc
    (⊤ : ENNReal) = ∑' _ : ℕ, ENNReal.ofReal (1 / 4) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
    _ ≤ _ := ENNReal.tsum_le_tsum (fun t => ENNReal.ofReal_le_ofReal (tail_ge t))

end OMA_Helpers

/-- At `c = n = 2` the mutation probability is 1, and the EA alternates between 01 and 10. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_the_critical_mutation_rate_of_the_1_1_ea_on_monotone_functio_p_0040.main) := by
  intro h
  obtain ⟨P, hP⟩ := h 2 (by norm_num) (by
    rintro d ⟨_, hd⟩ ⟨x, ⟨hx, hx'⟩, he⟩
    exact OMA_Helpers.no_root d hd x hx hx' he)
  have ub := hP 2 OMA_Helpers.ones (by norm_num) OMA_Helpers.ones_mono
  rw [show (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, OMA_Helpers.time_top] at ub
  exact (ENNReal.natCast_lt_top _).not_ge ub
