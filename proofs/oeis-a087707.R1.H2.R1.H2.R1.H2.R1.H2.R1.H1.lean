import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Egor-971
/-!
We do not need any of the residue or stopping-time filters. Every start in
[1, 301] reaches a larger integer within 17 applications of f. We check only
natural numbers, then transfer the result to the original rational dynamics
using the iteration identity and lower bound proved in the first reduction.
-/

open OMA.S_oeis_a087707
open OMA.R_oeis_a087707_R1

private theorem finite_hits :
    ∀ n < 302, ∃ j < 17, (fun k : ℕ => (5 * k + 2) / 3)^[j] n % 3 = 0 := by
  decide +kernel

private theorem bounded_hit (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 301) :
    ∃ m ≤ 17, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ) := by
  obtain ⟨j, hj, hj0⟩ := finite_hits n (by omega)
  obtain ⟨u, hu3⟩ := Nat.dvd_of_mod_eq_zero hj0
  have hge := iter_ge n j
  rw [hu3] at hge
  have heq : f^[j + 1] (n : ℚ) = ((5 * u : ℕ) : ℚ) := by
    rw [iter_f, hu3]
    push_cast
    ring
  refine ⟨j + 1, by omega, ?_⟩
  rw [heq, Rat.den_natCast]
  have hlt : n < 5 * u := by omega
  exact ⟨rfl, by exact_mod_cast hlt⟩

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu _ _ _ _
  obtain ⟨m, _, hm⟩ := bounded_hit n hn hu
  exact ⟨m, hm⟩
