import OMAStatements.S_mo_361680
import Mathlib

open OMA.S_mo_361680

theorem OMA.solution : type_of% @OMA.S_mo_361680.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) SL(n) oper graded piece degree sum = 0
    intro n hn
    refine ⟨?_, by ring, by ring⟩
    have hsum_nat : (∑ i ∈ Finset.Icc 1 n, i) = n * (n + 1) / 2 := by
      have h := Finset.sum_range_id (n + 1)
      have heq : Finset.Icc 1 n = (Finset.range (n + 1)).erase 0 := by
        ext k; simp [Finset.mem_Icc, Finset.mem_range]; omega
      have h0 := Finset.sum_erase_add (Finset.range (n + 1)) (fun i => i)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n))
      rw [add_zero, h] at h0
      rw [heq, h0, Nat.add_sub_cancel, Nat.mul_comm]
    have hsum_q : (∑ i ∈ Finset.Icc 1 n, (i : ℚ)) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
      have h2 : 2 * (∑ i ∈ Finset.Icc 1 n, i) = n * (n + 1) := by
        rw [hsum_nat]
        have hd : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
        obtain ⟨k, hk⟩ := hd
        rw [hk, Nat.mul_div_cancel_left _ two_pos]
      have hq : (2 : ℚ) * (∑ i ∈ Finset.Icc 1 n, (i : ℚ)) = (n : ℚ) * ((n : ℚ) + 1) := by
        have := congr_arg (Nat.cast (R := ℚ)) h2
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sum] using this
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show n + 1 - 1 = n by omega, nsmul_eq_mul, hsum_q]
    ring
  · -- (2) SL(2) companion matrix trace and action
    intro q
    refine ⟨?_, fun y y' => ?_⟩
    · simp [Matrix.trace, Matrix.diag, compMat2]
    · ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> simp [compMat2]
  · -- (3) Wronskian conservation for y'' + q y = 0
    intro q y1 y2 hdiff hode z
    have hzd : ∀ s : ℝ, deriv (fun t => y1 t * deriv y2 t - deriv y1 t * y2 t) s = 0 := fun s => by
      obtain ⟨h1, h2, h1', h2'⟩ := hdiff s
      obtain ⟨ho1, ho2⟩ := hode s
      have hd : HasDerivAt (fun t => y1 t * deriv y2 t - deriv y1 t * y2 t)
          ((deriv y1 s * deriv y2 s + y1 s * deriv (deriv y2) s) -
           (deriv (deriv y1) s * y2 s + deriv y1 s * deriv y2 s)) s :=
        (h1.hasDerivAt.mul h2'.hasDerivAt).fun_sub (h1'.hasDerivAt.mul h2.hasDerivAt)
      rw [hd.deriv]
      linear_combination y1 s * ho2 - y2 s * ho1
    have hdiffW : Differentiable ℝ (fun t => y1 t * deriv y2 t - deriv y1 t * y2 t) := fun s => by
      obtain ⟨h1, h2, h1', h2'⟩ := hdiff s
      exact (h1.mul h2').sub (h1'.mul h2)
    exact is_const_of_deriv_eq_zero hdiffW hzd z 0
  · -- (4) Trace of n-th order companion matrix = -a_{n-1}
    intro n a hn
    have htr : Matrix.trace (compMatN n a) = -a ⟨n - 1, by omega⟩ := by
      simp only [Matrix.trace, Matrix.diag, compMatN]
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · simp [show ¬(n - 1 + 1 < n) by omega]
      · intro i _ hne
        have hlt : i.val + 1 < n := by
          have : i.val ≠ n - 1 := fun h => hne (Fin.ext h)
          omega
        simp [hlt]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    exact ⟨htr, by rw [htr, neg_eq_zero]⟩
  · -- (5) Companion matrix action on jet vector
    intro n a v i
    rw [Matrix.mulVec, dotProduct]
    simp only [compMatN]
    by_cases hlt : i.val + 1 < n
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
      · simp
      · intro j _ hne
        have : j.val ≠ i.val + 1 := fun h => hne (Fin.ext h)
        simp [this]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, neg_mul, Finset.sum_neg_distrib]
