import OMAReductions.R_Erdos642_erdos_642_R2_H2_R1_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos642_erdos_642_R2_H2_R1_H2_R1.H2 := by
  intro n G a b hab
  have ab (i j : Fin 4) : a i ≠ b j := (hab i j).ne
  have ba (i j : Fin 4) : b i ≠ a j := (hab j i).symm.ne
  let p : G.Walk (b 0) (a 0) :=
    .cons (hab 1 0).symm (.cons (hab 1 1)
      (.cons (hab 2 1).symm (.cons (hab 2 2)
        (.cons (hab 3 2).symm (.cons (hab 3 3)
          (.cons (hab 0 3).symm .nil))))))
  refine ⟨a 0, .cons (hab 0 0) p, ?_, rfl, ?_, ?_⟩
  · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by change 3 ≤ 8; decide⟩
    change p.IsPath
    simp [Walk.isPath_def, p, ab, ba]
  · intro i
    fin_cases i <;> simp [p]
  · intro j
    fin_cases j <;> simp [p]
