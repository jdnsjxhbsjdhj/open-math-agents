import OMAReductions.R_oeis_a091508_R1_H2_R1_H2_R1_H2_R1

-- Adapted from @MMace31's orbit checker in proofs/oeis-a091508.R1.H1.lean.
open OMA.S_oeis_a091508

private def reach (x i : ℕ) : ℕ → Bool
  | 0 => x == 1
  | t + 1 =>
    let g := Nat.gcd (i + 2) x
    x == 1 || reach (if g = 1 then x + (i + 2) else x / g) (i + 1) t

private theorem reach_spec (n : ℕ) : ∀ t i, reach (b n i) i t = true → ∃ j, b n j = 1 := by
  intro t
  induction t with
  | zero =>
    intro i h
    exact ⟨i, by simpa [reach] using h⟩
  | succ t ih =>
    intro i h
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    exact h.elim (fun hi => ⟨i, hi⟩) (ih (i + 1))

private theorem checked : ∀ k : ℕ, k < 75 → reach (304 + 4*k) 0 135 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hfour _
  apply reach_spec n 135 0
  change reach n 0 135 = true
  have h := checked (n / 4 - 76) (by omega)
  rwa [show 304 + 4 * (n / 4 - 76) = n by omega] at h
