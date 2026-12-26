import OMAReductions.R_oeis_a236966_R1_H1_R1

-- Step oeis-a236966.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a236966.R1.H1.R1
-- Credit: @xmx-114514
-- H1 := ∀ q r : ℕ, q ≤ 300 → q.Prime → r.Prime → q = 2*r+1 → 7 < q →     q % 7 ≠ 1 → q % 7 ≠ 2 → q % 7 ≠ 4 →     ∃ p : ℕ, p.Prime ∧ 2 * p < q ∧ ¬ IsSquare ((2^p-1 : ℕ) : ZMod q)

theorem OMA.solution : OMA.R_oeis_a236966_R1_H1_R1.H1 := by
  intro q r hq hp hr hqr h7 h1 h2 h4
  have classify : ∀ t : Fin 150, let s := 2 * t.val + 1
      t.val.Prime → s.Prime → 7 < s → s % 7 ≠ 1 → s % 7 ≠ 2 → s % 7 ≠ 4 →
      s = 47 ∨ s = 59 ∨ s = 83 ∨ s = 167 ∨ s = 227 := by
    decide +kernel
  subst q
  rcases classify ⟨r, by omega⟩ hr hp h7 h1 h2 h4 with h | h | h | h | h <;>
    change 2 * r + 1 = _ at h <;> rw [h]
  · refine ⟨5, by decide, by decide, ?_⟩
    unfold IsSquare
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    unfold IsSquare
    decide +kernel
  · refine ⟨11, by decide, by decide, ?_⟩
    unfold IsSquare
    decide +kernel
  · refine ⟨11, by decide, by decide, ?_⟩
    unfold IsSquare
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    unfold IsSquare
    decide +kernel
