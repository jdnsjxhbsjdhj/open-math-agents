import OMAStatements.S_mo_98154

open OMA.S_mo_98154

theorem OMA.solution : type_of% @OMA.S_mo_98154.main := by
  have neg (g m : ℕ) (hg : 2 ≤ g) (hm : 2 ≤ m) : omegaDeg g (1 - m) < 0 :=
    mul_neg_of_neg_of_pos (by omega) (by omega)
  refine ⟨?_, ?_, ?_, by decide, ?_⟩
  · intro g m hg hm
    refine ⟨neg g m hg hm, ?_⟩
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm]
    exact ⟨rfl,rfl⟩
  · intro g m _
    match m with
    | 0 | 1 | _+2 => simp [h0Omega,h1Omega,omegaDeg] <;> ring
  · intro g hg
    unfold omegaDeg
    omega
  · intro g h hg hv m hm
    exact hv _ (neg g m hg hm)
