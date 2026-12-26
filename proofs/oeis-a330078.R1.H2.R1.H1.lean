import OMAReductions.R_oeis_a330078_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a330078_R1_H2_R1.H1 := by
  intro n hn hp
  have hdiv : n.divisors = {1, n} := hp.divisors
  have hfilt : (({1, n} : Finset ℕ) ×ˢ ({1, n} : Finset ℕ)).filter (fun p => p.1 < p.2) = {(1, n)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  unfold OMA.S_oeis_a330078.H
  rw [hdiv, hfilt, Finset.sum_singleton, Finset.card_pair (by omega : 1 ≠ n)]
  have hn_rat : (20000 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hpos : (0 : ℚ) < (n : ℚ) - (1 : ℕ) := by norm_num; linarith
  rw [div_lt_iff₀ hpos]
  norm_num
  linarith
