import OMAStatements.S_e_mwt_ptas

open OMA.S_e_mwt_ptas

private theorem numTriangles_eq : ∀ {i j : Nat} (T : Triang i j), numTriangles T + 1 = j - i
  | _, _, .base i => by simp [numTriangles]
  | _, _, .split k hik hkj tL tR => by
    have ihL := numTriangles_eq tL
    have ihR := numTriangles_eq tR
    simp only [numTriangles]
    omega

private theorem numChords_edge : ∀ {i j : Nat} (T : Triang i j), j = i + 1 → numChords T = 0
  | _, _, .base _, _ => rfl
  | _, _, .split _ hik hkj _ _, h => by omega

private theorem numChords_eq : ∀ {i j : Nat} (T : Triang i j), i + 2 ≤ j → numChords T + 2 = j - i
  | _, _, .base i, h => by omega
  | i, j, .split k hik hkj tL tR, h => by
    simp only [numChords]
    by_cases hL : i + 1 < k <;> by_cases hR : k + 1 < j
    · rw [if_pos hL, if_pos hR]
      have ihL := numChords_eq tL (by omega)
      have ihR := numChords_eq tR (by omega)
      omega
    · rw [if_pos hL, if_neg hR]
      have ihL := numChords_eq tL (by omega)
      have h0R := numChords_edge tR (by omega)
      omega
    · rw [if_neg hL, if_pos hR]
      have h0L := numChords_edge tL (by omega)
      have ihR := numChords_eq tR (by omega)
      omega
    · rw [if_neg hL, if_neg hR]
      have h0L := numChords_edge tL (by omega)
      have h0R := numChords_edge tR (by omega)
      omega

theorem OMA.solution : type_of% @OMA.S_e_mwt_ptas.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j T
    exact numTriangles_eq T
  · intro i j T h
    exact numChords_eq T h
  · intro w i j k hik hkj tL tR num den optL optR hdn hL hR
    dsimp only
    simp only [triWeight]
    generalize (if i + 1 < k then w i k else 0) = a
    generalize (if k + 1 < j then w k j else 0) = b
    have h1 : den * (triWeight w tL + triWeight w tR + a + b) =
        den * triWeight w tL + den * triWeight w tR + den * (a + b) := by
      rw [Nat.add_assoc (triWeight w tL + triWeight w tR) a b]
      rw [Nat.mul_add, Nat.mul_add]
    have h2 : num * (optL + optR + (a + b)) =
        num * optL + num * optR + num * (a + b) := by
      rw [Nat.mul_add, Nat.mul_add]
    have hd : den * (a + b) ≤ num * (a + b) := Nat.mul_le_mul_right (a + b) hdn
    rw [h1, h2]
    omega
  · intro w i
    rfl

