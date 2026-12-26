import OMAReductions.R_oeis_a268507_R2_H2_R1_H1_R1

-- The progression has just thirteen terms. Even candidates 46 through 52
-- suffice, and their chosen residuals have no prime factor 3 modulo 4.
private theorem witnesses :
    ∀ i : Fin 13, ∃ j : Fin 4,
      let n := 823 + 24 * i.val
      let c := 46 + 2 * j.val
      c ^ 2 ≤ 3 * n ∧ 12 * n ≤ 5 * c ^ 2 ∧
        ∀ q ∈ (3 * n - c ^ 2).primeFactors, q % 4 ≠ 3 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a268507_R2_H2_R1_H1_R1.H1 := by
  intro n hlo hhi _ hmod
  let i : Fin 13 := ⟨(n - 823) / 24, by omega⟩
  have hn : n = 823 + 24 * i.val := by dsimp [i]; omega
  rw [hn]
  obtain ⟨j, hle, hcap, hq⟩ := witnesses i
  exact ⟨46 + 2 * j.val, hle, hcap, fun q hq' h => (hq q hq' h).elim⟩
