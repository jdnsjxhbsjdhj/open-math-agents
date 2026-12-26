import OMAReductions.R_oeis_a240775_R1_H3_R1

/-!
Prove `OMA.R_oeis_a240775_R1_H3_R1.H1` vacuously:
for `p ≤ 300`, `p % 840 ∈ {1, 121, 169, 289, 361, 529}` forces `p ∈ {1, 121, 169, 289}`,
none of which is prime.
-/

theorem OMA.solution : OMA.R_oeis_a240775_R1_H3_R1.H1 := by
  intro p hle hp hmod
  exfalso
  have : p = 1 ∨ p = 121 ∨ p = 169 ∨ p = 289 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp
