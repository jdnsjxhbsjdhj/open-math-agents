import OMAStatements.S_mo_137201

-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

open OMA.S_mo_137201
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_137201.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ X Y f g hf hg
    refine ⟨?_, ?_, ?_, hf, ?_, hg⟩
    · simp only [Category.assoc, hg]
    · simp only [Category.assoc, hf]
    · simpa only [Category.assoc] using hf
    · simpa only [Category.assoc] using hg
  · exact ⟨Limits.IsInitial.ofUniqueHom
      (fun i => homOfLE (Fin.zero_le i)) (fun _ _ => Subsingleton.elim _ _)⟩
  · refine ⟨Limits.IsTerminal.ofUniqueHom (fun i => homOfLE ?_)
      (fun _ _ => Subsingleton.elim _ _)⟩
    change i.val ≤ 1
    exact Nat.le_of_lt_succ i.isLt
