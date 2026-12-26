import OMAStatements.S_tcs500_6449_quantum_versus_classical_nonuniform_advi

-- @kent234535's partial statement. We transport the supplied verifier,
-- retaining its individual advice bounds at each input length.
open OMA.S_tcs500_6449_quantum_versus_classical_nonuniform_advi

theorem OMA.solution : type_of% @OMA.S_tcs500_6449_quantum_versus_classical_nonuniform_advi.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro Q size encode decode recover fits L bound ⟨V, a, len, h⟩
    refine ⟨fun x q => V x (decode q), fun n => encode (a n),
      fun n => Nat.le_trans (fits _) (len n), ?_⟩
    intro x
    simpa only [recover] using h x
  · rintro L bound ⟨V, a, len, h⟩
    refine ⟨fun x s => !(V x s), a, len, ?_⟩
    intro x
    simp only [h x]
    cases V x (a x.length) <;> simp
  · intro V
    exact ⟨fun x _ => V x, fun _ => [], fun _ => Nat.le_refl 0, fun _ => Iff.rfl⟩
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [adviceCount, Nat.pow_succ 2 (n + 1)]
      omega
