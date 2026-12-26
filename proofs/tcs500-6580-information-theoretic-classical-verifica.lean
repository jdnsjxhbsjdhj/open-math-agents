import OMAStatements.S_tcs500_6580_information_theoretic_classical_verifica

-- @kent234535's Boolean counting model and elementary repetition bounds.
open OMA.S_tcs500_6580_information_theoretic_classical_verifica

namespace BlindCounts

theorem split (bit : Bool) (xs : List Bool) (cs : List (List Bool)) :
    trapPassCount (bit :: xs) (cs.map (false :: ·) ++ cs.map (true :: ·)) =
      trapPassCount xs cs := by
  induction cs with
  | nil => rfl
  | cons y cs ih =>
    unfold trapPassCount at *
    simp only [List.map_cons, List.map_append, List.sum_append, List.sum_cons] at *
    have h :
        (if (false :: y) == (bit :: xs) then 1 else 0) +
          (if (true :: y) == (bit :: xs) then 1 else 0) = (if y == xs then 1 else 0) := by
      cases bit <;> simp
    omega

theorem count (xs : List Bool) : trapPassCount xs (challenges xs.length) = 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons, challenges, split]
    exact ih

end BlindCounts

theorem OMA.solution : type_of% @OMA.S_tcs500_6580_information_theoretic_classical_verifica.main := by
  refine ⟨?_, fun a => BlindCounts.count [a], ?_, ?_⟩
  · intro k
    unfold numChallenges
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [challenges, List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
      omega
  · intro k xs h
    subst k
    exact BlindCounts.count xs
  · intro s c D k hD hc hk
    refine ⟨Nat.pow_lt_pow_left hD (by omega), Nat.pow_lt_pow_left hc (by omega), ?_⟩
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt hD)
