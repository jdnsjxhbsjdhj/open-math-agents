import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1.H2 := by
  intro E _ R
  let e : {c : E → Bool // ∀ x y : E, R x y → c x = c y} ≃ (Quot R → Bool) :=
    { toFun := fun c => Quot.lift c.val (fun x y h => c.property x y h)
      invFun := fun f => ⟨fun x => f (Quot.mk R x), fun _ _ h => congrArg f (Quot.sound h)⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro f
        funext q
        exact Quot.inductionOn q (fun _ => rfl) }
  rw [Nat.card_congr e, Nat.card_fun]
  simp
