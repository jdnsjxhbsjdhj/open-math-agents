import OMAStatements.S_mo_308344

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308344.main) := fun h =>
  let ⟨_, t, _⟩ := (h (⊥ : SimpleGraph PUnit) ⟨fun u v => Subsingleton.elim u v ▸ .refl u⟩ 1 (fun d => False.elim d.adj) 1 one_pos fun _ => 0).mp fun s _ _ => False.elim (s 0).choose.adj
  (t 0).adj
