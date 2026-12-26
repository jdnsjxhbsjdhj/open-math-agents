import OMAStatements.S_mo_496029

theorem OMA.solution : type_of% @OMA.S_mo_496029.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ X t
    rfl
  · intro G _ X t
    rfl
  · intro G _ X t
    exact X.mul_smul t.1 t.2.1 t.2.2
  · intro G _ X E F K
    refine ⟨{
      toFun := fun φ =>
        { app := fun x a b => φ.app x (a, b)
          comm := fun g x a => by
            funext b
            have hc := φ.comm g x (a, (F.phi g x).symm b)
            change φ.app (X.smul g x) (E.phi g x a, F.phi g x ((F.phi g x).symm b)) =
                   K.phi g x (φ.app x (a, (F.phi g x).symm b)) at hc
            rw [Equiv.apply_symm_apply] at hc
            exact hc }
      invFun := fun ψ =>
        { app := fun x p => ψ.app x p.1 p.2
          comm := fun g x p => by
            rcases p with ⟨a, b⟩
            have hc := congr_fun (ψ.comm g x a) (F.phi g x b)
            change ψ.app (X.smul g x) (E.phi g x a) (F.phi g x b) =
                   K.phi g x (ψ.app x a ((F.phi g x).symm (F.phi g x b))) at hc
            rw [Equiv.symm_apply_apply] at hc
            exact hc }
      left_inv := fun φ => by
        cases φ
        rfl
      right_inv := fun ψ => by
        cases ψ
        rfl }⟩
  · intro G _ X Y f A
    rfl
