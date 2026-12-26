import OMAStatements.S_mo_455603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455603.main := by
  have hlog : ∀ n : ℕ, n ≠ 0 →
      Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    intro n hn
    have hprod : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p = (n : ℝ) := by
      have hnat : n.factorization.prod (fun p k ↦ p ^ k) = n :=
        Nat.factorization_prod_pow_eq_self hn
      have hnat' : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
        simpa [Finsupp.prod, Nat.support_factorization] using hnat
      exact_mod_cast hnat'
    rw [← hprod, Real.log_prod fun p hp ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    refine Finset.sum_congr rfl fun p _ ↦ Real.log_pow _ _
  intro a b ha hb
  have hdiv : Real.log ((a : ℝ) / (b : ℝ)) = Real.log (a : ℝ) - Real.log (b : ℝ) :=
    Real.log_div (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)
  rw [hdiv, hlog a ha, hlog b hb, Finset.sum_neg_distrib]
  ring
