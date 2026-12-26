import OMAStatements.S_mo_294217

theorem OMA.solution : type_of% @OMA.S_mo_294217.main :=
  fun f ρ h => ⟨⟨⟨fun x => ⟨fun n => ⟨x.1.1 n, fun g => congrFun (x.2 g) n⟩,
      fun n => Subtype.ext (x.1.2 n)⟩,
    fun y => ⟨⟨fun n => (y.1 n).1, fun n => congr($(y.2 n).1)⟩,
      fun g => funext fun n => (y.1 n).2 g⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩
