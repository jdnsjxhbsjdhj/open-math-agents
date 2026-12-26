import OMAReductions.R_mo_243771_R1_H1_R1_H2_R1
import Mathlib

-- For all 13 remaining primes the direct factorial residue works with k ≤ 17.
theorem OMA.solution : OMA.R_mo_243771_R1_H1_R1_H2_R1.H1 := by
  intro p hmax hp h5 h4 hcomp
  have check : ∀ i : Fin 301, let p := i.val
      p.Prime → 5 < p → p % 4 = 1 →
      ¬ ((p % 3 = 2 ∧ ((p + 1) / 6).Prime) ∨ (p % 3 = 1 ∧ ((5 * p + 1) / 6).Prime)) →
      ∃ j : Fin 18, 2 < j.val ∧ j.val ≤ (p - 1) / 2 ∧ (j.val.factorial % p).Prime := by
    decide +kernel
  obtain ⟨j, hj, hbound, hprime⟩ := check ⟨p, by omega⟩ hp h5 h4 hcomp
  exact ⟨j.val.factorial % p, j.val, hprime, Nat.mod_lt _ hp.pos,
    hj.le, hbound, Or.inl ⟨hj, Nat.mod_mod _ _⟩⟩
