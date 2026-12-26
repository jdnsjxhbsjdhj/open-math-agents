import OMAReductions.R_OeisA231201_conjecture_R1_H2_R2_H2_R1

-- Credit: @Aeronix-Liu
-- Among the first q²+1 positive indices two (index, power of two) pairs
-- have the same residues. Shift both indices equally to end at x.

theorem OMA.solution : OMA.R_OeisA231201_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro q x hq hx
  let state (i : Fin (q * q + 1)) : Fin q × Fin q :=
    (⟨(i.val + 1) % q, Nat.mod_lt _ hq⟩, ⟨2 ^ (i.val + 1) % q, Nat.mod_lt _ hq⟩)
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt state (by simp)
  have ordered (i j : Fin (q * q + 1)) (hij : i < j) (hs : state i = state j) :
      ∃ u : ℕ, 0 < u ∧ u < x ∧ u ≡ x [MOD q] ∧ 2 ^ u ≡ 2 ^ x [MOD q] := by
    have h₁ : i.val + 1 ≡ j.val + 1 [MOD q] :=
      congrArg (fun s : Fin q × Fin q => s.1.val) hs
    have h₂ : 2 ^ (i.val + 1) ≡ 2 ^ (j.val + 1) [MOD q] :=
      congrArg (fun s : Fin q × Fin q => s.2.val) hs
    let k := x - (j.val + 1)
    have hj : j.val + 1 + k = x := by dsimp [k]; have := j.isLt; omega
    have hlt : i.val < j.val := hij
    refine ⟨i.val + 1 + k, by omega, by omega, ?_, ?_⟩
    · simpa only [hj] using h₁.add_right k
    · rw [← hj]; simpa only [pow_add] using h₂.mul_right (2 ^ k)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ordered a b h he
  · exact ordered b a h he.symm
