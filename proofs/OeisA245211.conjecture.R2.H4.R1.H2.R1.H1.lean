import OMAReductions.R_OeisA245211_conjecture_R2_H4_R1_H2_R1

-- Credit: @wholien
set_option maxRecDepth 4000 in
private theorem fixedPoint : ∀ n ≤ 300, 0 < n → OeisA245211.a n = n → n = 21 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H4_R1_H2_R1.H1 := by
  intro n lo hi hsq _ h
  apply hsq
  rw [fixedPoint n hi lo h]
  exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 3 7)).mpr
    ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩
