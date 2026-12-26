import OMAReductions.R_oeis_a137998_R1_H2_R1_H1_R1

/-!
Proof of `oeis-a137998.R1.H2.R1.H1.R1.H1`.

For `2 ≤ n ≤ 302`, `n % 625 = n` and `n / 625 = 0`. Checking the 27 allowed residues
modulo `625` against the bitmask leaves only `n = 72` (witness `k = 12`, digit `2`)
and `n = 115` (witness `k = 8`, digit `8`).
-/

theorem OMA.solution : OMA.R_oeis_a137998_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hle hmem hbit
  have hmod : n % 625 = n := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hmem
  have hcases : n = 72 ∨ n = 115 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (left; rfl)
      | (right; rfl)
      | omega
      | (exfalso; revert hbit; decide +kernel)
  rcases hcases with rfl | rfl
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
