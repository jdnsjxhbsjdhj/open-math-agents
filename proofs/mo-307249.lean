import OMAStatements.S_mo_307249

open OMA.S_mo_307249 MvPolynomial

namespace OMA.P307249

theorem hz (j : Fin 2) (a : ℕ) : (pderiv j)^[a] (0 : MvPolynomial (Fin 2) ℂ) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply, map_zero, ih]

theorem hc (i j k : Fin 2) : pderiv k (pderiv j (X i : MvPolynomial (Fin 2) ℂ)) = 0 := by
  by_cases h : i = j
  · subst h
    rw [pderiv_X_self, pderiv_one]
  · rw [pderiv_X_of_ne h, map_zero]

theorem D2 (i : Fin 2) (a b : ℕ) (h : 2 ≤ a + b) :
    (pderiv 0)^[a] ((pderiv 1)^[b] (X i : MvPolynomial (Fin 2) ℂ)) = 0 := by
  rcases b with _ | _ | b
  · obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
    rw [Function.iterate_zero_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, hc, hz]
  · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    rw [Function.iterate_one, Function.iterate_succ_apply, hc, hz]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hc, hz, hz]

theorem sum_two {M : Type} [AddCommMonoid M] (T : ℕ → M) (N : ℕ) (hN : 2 ≤ N)
    (hT : ∀ n, 2 ≤ n → T n = 0) : ∑ n ∈ Finset.range N, T n = T 0 + T 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp [Finset.sum_range_succ]
  | succ N hN ih => rw [Finset.sum_range_succ, ih, hT N hN, add_zero]

theorem left (hbar : ℂ) (i : Fin 2) (f : MvPolynomial (Fin 2) ℂ) :
    moyal hbar (X i) f = X i * f + C (Complex.I * hbar / 2) *
      (pderiv 0 (X i) * pderiv 1 f - pderiv 1 (X i) * pderiv 0 f) := by
  unfold moyal
  rw [sum_two _ _ (by omega)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, Nat.choose_zero_right, Nat.choose_self,
      Nat.sub_zero, Nat.sub_self, Function.iterate_zero, Function.iterate_one, id_eq, mul_one, one_mul,
      map_one, map_neg]
    ring
  · intro n hn
    rw [Finset.sum_eq_zero, mul_zero]
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [D2 i (n - k) k (by omega), zero_mul, mul_zero]

theorem right (hbar : ℂ) (i : Fin 2) (f : MvPolynomial (Fin 2) ℂ) :
    moyal hbar f (X i) = X i * f + C (Complex.I * hbar / 2) *
      (pderiv 0 f * pderiv 1 (X i) - pderiv 1 f * pderiv 0 (X i)) := by
  unfold moyal
  rw [sum_two _ _ (by omega)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, Nat.choose_zero_right, Nat.choose_self,
      Nat.sub_zero, Nat.sub_self, Function.iterate_zero, Function.iterate_one, id_eq, mul_one, one_mul,
      map_one, map_neg]
    ring
  · intro n hn
    rw [Finset.sum_eq_zero, mul_zero]
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [D2 i k (n - k) (by omega), mul_zero, mul_zero]

end OMA.P307249

open OMA.P307249 in
theorem OMA.solution : type_of% @OMA.S_mo_307249.main := by
  intro hbar f
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have h10 : (0 : Fin 2) ≠ 1 := by decide
  have a1 := left hbar 0 f
  have a2 := left hbar 1 f
  have a3 := right hbar 0 f
  have a4 := right hbar 1 f
  simp only [pderiv_X_self, pderiv_X_of_ne h01, pderiv_X_of_ne h10] at a1 a2 a3 a4
  refine ⟨by rw [a1]; ring, by rw [a2]; ring, by rw [a3]; ring, by rw [a4]; ring, ?_⟩
  rw [left hbar 0 (X 1), left hbar 1 (X 0)]
  simp only [pderiv_X_self, pderiv_X_of_ne h01, pderiv_X_of_ne h10]
  have hC : (C (Complex.I * hbar) : MvPolynomial (Fin 2) ℂ) = C (Complex.I * hbar / 2) + C (Complex.I * hbar / 2) := by
    rw [← map_add, add_halves]
  rw [hC]
  ring
