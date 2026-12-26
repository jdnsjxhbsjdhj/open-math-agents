import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-503713.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction mo-503713.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @xmx-114514
-- H1 := ∀ (n : ℕ) (D : Polynomial ℤ), D.natDegree ≤ 2 * n →     D.comp (-1 - X) = -D →     ∀ (a : Fin n → ℤ), Function.Injective (fun i => a i * (a i + 1)) →       (∀ i : Fin n, D.eval (a i) = 0) →       D = 0

open Polynomial

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n D hdeg hsym a hinj ha
  rcases hdeg.eq_or_lt with heq | hlt
  · -- Reflection preserves the top coefficient in even degree.
    have hl := congrArg Polynomial.leadingCoeff hsym
    have hX : (-1 - X : ℤ[X]) = -(X + C 1) := by simp only [map_one]; ring
    rw [hX, leadingCoeff_comp (by rw [natDegree_neg, natDegree_X_add_C]; decide),
      leadingCoeff_neg, leadingCoeff_X_add_C,
      heq, pow_mul, neg_one_sq, one_pow, mul_one, leadingCoeff_neg] at hl
    exact leadingCoeff_eq_zero.mp (by omega)
  · -- The two roots over each quadratic value form a disjoint pair.
    let f : Fin n × Bool → ℤ := fun (i, b) => if b then a i else -1 - a i
    have hf (i : Fin n) (b : Bool) : f (i,b) * (f (i,b) + 1) = a i * (a i + 1) := by
      cases b <;> simp [f]
      ring
    have hi : Function.Injective f := by
      rintro ⟨i,b⟩ ⟨j,c⟩ h
      have hij : i = j := hinj ((hf i b).symm.trans (by rw [h, hf]))
      subst j
      cases b <;> cases c <;> simp [f] at h ⊢ <;> omega
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero D hi
    · rintro ⟨i, b⟩
      cases b
      · have h := congrArg (Polynomial.eval (a i)) hsym
        simpa [f, eval_comp, ha] using h
      · exact ha i
    · simpa [Fintype.card_prod, mul_comm] using hlt
