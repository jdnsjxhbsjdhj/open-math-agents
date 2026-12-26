import OMAStatements.S_mo_402115

open OMA.S_mo_402115 Polynomial

namespace OMA.Proof_mo_402115

theorem res_monomial (j : ℕ) (a : ℤ → ℝ) : res (X ^ j) a = a (-(j : ℤ) - 1) := by
  unfold res
  rw [← monomial_one_right_eq_X_pow, Polynomial.sum_monomial_index]
  · ring
  · simp

theorem res_zero (a : ℤ → ℝ) : res 0 a = 0 := by
  unfold res
  simp

theorem res_range (p : ℝ[X]) (a : ℤ → ℝ) (N : ℕ) (hN : p.natDegree < N) :
    res p a = ∑ k ∈ Finset.range N, p.coeff k * a (-(k : ℤ) - 1) := by
  unfold res
  exact Polynomial.sum_over_range' p (fun k => by simp) N hN

theorem charR (n : ℕ) (hn : 1 ≤ n) (a b : ℤ → ℝ) :
    Rosenlicht n a b ↔
      (∀ k : ℤ, k < -(n : ℤ) → a k = 0 ∧ b k = 0) ∧
        ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ -1 → a k + b k = 0 := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_⟩
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -k - 1 := ⟨(-k - 1).toNat, by omega⟩
      have hjn : n ≤ j := by omega
      have hk' : k = -(j : ℤ) - 1 := by omega
      have mem1 : ((X ^ j : ℝ[X]), (0 : ℝ[X])) ∈ Cross n := by
        intro i hi
        simp only [coeff_X_pow, coeff_zero]
        rw [if_neg (by omega)]
      have mem2 : ((0 : ℝ[X]), (X ^ j : ℝ[X])) ∈ Cross n := by
        intro i hi
        simp only [coeff_X_pow, coeff_zero]
        rw [if_neg (by omega)]
      have e1 := h _ mem1
      have e2 := h _ mem2
      simp only [res_monomial, res_zero] at e1 e2
      rw [hk']
      constructor <;> linarith
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -k - 1 := ⟨(-k - 1).toNat, by omega⟩
      have hk' : k = -(j : ℤ) - 1 := by omega
      have mem : ((X ^ j : ℝ[X]), (X ^ j : ℝ[X])) ∈ Cross n := fun i _ => rfl
      have e := h _ mem
      simp only [res_monomial] at e
      rw [hk']
      exact e
  · rintro ⟨h1, h2⟩ ⟨p, q⟩ hpq
    set N := max p.natDegree q.natDegree + 1
    rw [res_range p a N (by omega), res_range q b N (by omega), ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < n
    · have e : p.coeff k = q.coeff k := hpq k hk
      rw [e, ← mul_add, h2 _ (by omega) (by omega), mul_zero]
    · obtain ⟨ha, hb⟩ := h1 (-(k : ℤ) - 1) (by omega)
      rw [ha, hb, mul_zero, mul_zero, add_zero]

end OMA.Proof_mo_402115

open OMA.Proof_mo_402115 in
theorem OMA.solution : type_of% @OMA.S_mo_402115.main := by
  intro n hn a b
  refine ⟨charR n hn a b, ?_⟩
  rw [LCIint]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨a (-1) + b (-1), ?_⟩
    rw [charR n hn]
    refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_⟩
    · have hne : k ≠ -1 := by omega
      simp only [Pi.sub_apply, Pi.single_apply, if_neg hne, sub_zero]
      exact h1 k hk
    · by_cases hk : k = -1
      · subst hk
        rw [Pi.sub_apply, Pi.single_eq_same]
        ring
      · simp only [Pi.sub_apply, Pi.single_apply, if_neg hk, sub_zero]
        exact h2 k hk1 (by omega)
  · rintro ⟨c, hc⟩
    rw [charR n hn] at hc
    obtain ⟨h1, h2⟩ := hc
    refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_⟩
    · have hne : k ≠ -1 := by omega
      have := h1 k hk
      simp only [Pi.sub_apply, Pi.single_apply, if_neg hne, sub_zero] at this
      exact this
    · have hne : k ≠ -1 := by omega
      have := h2 k hk1 (by omega)
      simp only [Pi.sub_apply, Pi.single_apply, if_neg hne, sub_zero] at this
      exact this
