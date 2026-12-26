import OMAStatements.S_g_owf_from_learning_hardness

open OMA.S_g_owf_from_learning_hardness

private theorem numSamples_eq : ∀ m : Nat, numSamples m = 2 ^ m
  | 0 => rfl
  | m + 1 => by
    have ih := numSamples_eq m
    simp only [numSamples, allBits, List.length_append, List.length_map] at ih ⊢
    rw [Nat.pow_succ]
    omega

private theorem sum_one_eq_len (P : List Bool → Bool) :
    ∀ L : List (List Bool),
      (L.map (fun s =>
        (if P s == false then 1 else 0) + (if P s == true then 1 else 0))).sum = L.length
  | [] => rfl
  | s :: ss => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_one_eq_len P ss]
    cases P s <;> simp <;> omega

private theorem two_mul_totalCorrect (P : List Bool → Bool) (m : Nat) :
    2 * totalCorrect P m = 2 ^ (m + 1) := by
  have h1 : totalCorrect P m = numSamples m := sum_one_eq_len P (allBits m)
  rw [h1, numSamples_eq m, Nat.pow_succ]
  omega

theorem OMA.solution : type_of% @OMA.S_g_owf_from_learning_hardness.main := by
  refine ⟨numSamples_eq, two_mul_totalCorrect, ?_⟩
  intro P m F gap hgap
  change 2 * familyCorrect P F * 2 ^ (m + 1) ≥
    2 * F.length * totalCorrect P m + gap * 2 ^ (m + 1)
  have htc : 2 * F.length * totalCorrect P m = F.length * 2 ^ (m + 1) := by
    rw [Nat.mul_comm 2 F.length, Nat.mul_assoc, two_mul_totalCorrect P m]
  rw [htc, ← Nat.add_mul]
  exact Nat.mul_le_mul_right (2 ^ (m + 1)) hgap

