import OMAStatements.S_mo_404347

-- For surjective maps t i : K (i+1) -> K i, any u in K n extends to a compatible sequence:
-- choose preimages upwards when n = 0, and otherwise shift the tower by one step.
theorem L : ∀ n (K : ℕ → Type) (t : ∀ i, K (i+1) → K i) (_ : ∀ i, (t i).Surjective) (u : K n),
    ∃ a : ∀ i, K i, (∀ i, t i (a (i+1)) = a i) ∧ a n = u
  | 0, _, _, h, u => ⟨Nat.rec u fun i x => (h i x).choose, fun i => (h i _).choose_spec, rfl⟩
  | n+1, _, t, h, u =>
    have ⟨b, c, d⟩ := L n _ _ (h <| · + 1) u
    ⟨Nat.rec (t 0 (b 0)) fun i _ => b i, Nat.rec rfl fun i _ => c i, d⟩

theorem OMA.solution : type_of% @OMA.S_mo_404347.main :=
  fun _ _ _ _ _ n _ _ =>
    have h := L n _ _ fun _ => Algebra.trace_surjective _ _
    ⟨h _, fun _ => h _⟩
