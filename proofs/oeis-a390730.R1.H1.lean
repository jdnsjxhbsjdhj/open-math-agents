import OMAReductions.R_oeis_a390730_R1

-- uses note #956334
-- Finite certificate by @qihongl.

open Finset OMA.S_oeis_a390730

private def roots : Finset ℕ := {0, 1, 2, 3, 4, 6, 8, 9, 10}

-- Direct root check adapted from @faddat's original proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/213599
private theorem roots_mem {r : ℕ} (hr : r ∈ roots) : r ∈ S := by
  simp [roots] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  all_goals exact Or.inr (by unfold IsPractical; decide +kernel)

private def pairs : Finset ℕ :=
  roots.biUnion fun x => roots.image fun y => x ^ 2 + y ^ 2

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a390730_R1.H1 := by
  have covers : ∀ j : Fin 201,
      (j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 6 = 2 ∨ j.val % 6 = 4) →
      ∃ a ∈ pairs, ∃ b ∈ pairs, j.val = a + b := by decide
  intro n hn residue
  obtain ⟨a, ha, b, hb, eq⟩ := covers ⟨n, by omega⟩ residue
  simp only [pairs, mem_biUnion, mem_image] at ha hb
  obtain ⟨w, hw, x, hx, rfl⟩ := ha
  obtain ⟨y, hy, z, hz, rfl⟩ := hb
  exact ⟨w, roots_mem hw, x, roots_mem hx, y, roots_mem hy, z, roots_mem hz,
    eq.trans (Nat.add_assoc _ _ _).symm⟩
