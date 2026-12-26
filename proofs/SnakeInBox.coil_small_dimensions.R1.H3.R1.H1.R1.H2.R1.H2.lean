import OMAReductions.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro n hn _ p _ unique _ _ _ _ _ _ _
  -- The 65 even positions from 0 to 128 must have distinct six-bit labels.
  let f : Fin 65 → Fin 64 := fun i => (p (2 * i.val)).toFin
  have ordered (i j : Fin 65) (h : i.val ≤ j.val) (he : f i = f j) : i = j := by
    have hz := unique (2 * i.val) (2 * j.val - 2 * i.val) (by omega) (by omega)
      (by rw [Nat.add_sub_of_le (by omega : 2 * i.val ≤ 2 * j.val)]; exact BitVec.toFin_inj.mp he)
    exact Fin.ext (by omega)
  have hf : Function.Injective f := by
    intro i j he
    rcases le_total i.val j.val with h | h
    · exact ordered i j h he
    · exact (ordered j i h he.symm).symm
  have bound := Fintype.card_le_of_injective f hf
  simp at bound
