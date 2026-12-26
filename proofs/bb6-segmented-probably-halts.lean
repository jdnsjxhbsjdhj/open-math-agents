import OMAStatements.S_bb6_segmented_probably_halts

open OMA.S_bb6_segmented_probably_halts

private theorem halt_iff (s : State) (t : Tape) :
    (step ⟨some s, t⟩).state = none ↔ s = .F ∧ t.head = true := by
  cases s <;> cases h : t.head <;> simp [step, delta, h]

private theorem replicate_append_cons : ∀ (m : Nat) (a : Bool) (l : List Bool),
    List.replicate m a ++ a :: l = List.replicate (m + 1) a ++ l
  | 0, _, _ => rfl
  | m + 1, a, l => by
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (a :: ·) (replicate_append_cons m a l)

private theorem b_scan_macro :
    ∀ (k : Nat) (l r : List Bool),
      run (k + 2) ⟨some .B, ⟨l, true, List.replicate k true ++ false :: r⟩⟩ =
        ⟨some .C, ⟨List.replicate (k + 2) false ++ l,
          match r with | [] => false | x :: _ => x,
          match r with | [] => [] | _ :: xs => xs⟩⟩
  | 0, l, r => by
    cases r with
    | nil => rfl
    | cons x xs => rfl
  | k + 1, l, r => by
    change run (k + 2) (step ⟨some .B, ⟨l, true, true :: (List.replicate k true ++ false :: r)⟩⟩) = _
    have hstep :
        step ⟨some .B, ⟨l, true, true :: (List.replicate k true ++ false :: r)⟩⟩ =
          ⟨some .B, ⟨false :: l, true, List.replicate k true ++ false :: r⟩⟩ := rfl
    rw [hstep, b_scan_macro k (false :: l) r, replicate_append_cons (k + 2) false l]

private theorem e_on_one (l r : List Bool) :
    step ⟨some .E, ⟨l, true, r⟩⟩ = ⟨some .D, moveTape ⟨l, true, r⟩ false .R⟩ := rfl

private theorem nonhalt_le_30 :
    ∀ t : Nat, t ≤ 30 → (run t initConfig).state ≠ none := by
  have h31 : ∀ i : Fin 31, (run i.1 initConfig).state ≠ none := by decide
  intro t ht
  exact h31 ⟨t, by omega⟩

theorem OMA.solution : type_of% @OMA.S_bb6_segmented_probably_halts.main :=
  ⟨halt_iff, b_scan_macro, e_on_one, nonhalt_le_30⟩

