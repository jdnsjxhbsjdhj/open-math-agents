import OMAReductions.R_oeis_a237594_R2_H1_R1

-- Step oeis-a237594.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a237594.R2.H1.R1
-- Credit: @huurou
-- H1 := ∀ q r : ℕ, q ≤ 300 → q.Prime → r.Prime → q = 2*r+1 → 7 < q → q % 8 = 7 → (q % 5 = 1 ∨ q % 5 = 4) →     ∃ p : ℕ, p.Prime ∧ 2 * p < q ∧ ((Nat.bell p : ℕ) : ZMod q) ≠ -1 ∧       ¬ IsSquare ((Nat.bell p : ℕ) : ZMod q)

private lemma noCandidate : ∀ q : Fin 301,
    ¬ (7 < q.val ∧ q.val % 8 = 7 ∧ (q.val % 5 = 1 ∨ q.val % 5 = 4) ∧
      q.val.Prime ∧ (q.val / 2).Prime) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a237594_R2_H1_R1.H1 := by
  intro q r hBound hPrimeQ hPrimeR hShape hLarge hModEight hModFive
  have hHalf : q / 2 = r := by omega
  exact False.elim (noCandidate ⟨q, by omega⟩
    ⟨hLarge, hModEight, hModFive, hPrimeQ, hHalf.symm ▸ hPrimeR⟩)
