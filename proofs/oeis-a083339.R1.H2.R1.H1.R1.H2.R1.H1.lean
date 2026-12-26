import OMAReductions.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Write k = 159 + 6i. Only six choices for the first prime are needed.
private theorem pairs : ∀ i : Fin 50,
    ∃ q ∈ ([7, 13, 19, 31, 37, 43] : List ℕ),
      q.Prime ∧ (318 + 12 * i.val - q).Prime ∧ q % 6 = 1 ∧ q ≤ 318 + 12 * i.val := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hlo hhi hmod
  let i : Fin 50 := ⟨(k - 159) / 6, by omega⟩
  have heq : 318 + 12 * i.val = 2 * k := by
    change 318 + 12 * ((k - 159) / 6) = 2 * k
    omega
  obtain ⟨q, _, hq, hr, hres, hle⟩ := pairs i
  rw [heq] at hr hle
  exact ⟨q, 2 * k - q, hq, hr, hres, by omega, by omega⟩
