import OMAStatements.S_mo_439336

-- Injective composition for the first part, positivity of the count for the second, a decidable count on Fin 2 for the third.
theorem OMA.solution : type_of% @OMA.S_mo_439336.main := fun _ _ _ _ _ _ =>
  ⟨fun ⟨f, i⟩ _ _ _ => Nat.card_le_card_of_injective f.comp fun _ _ h => by ext; exact i congr($h _),
    fun h => Finite.card_pos_iff.1 (Nat.card_pos.trans_le (h _ _)), ⊥, ⊥, ⟨0, nofun⟩,
    fun h => absurd (h (Fin 2) ⊥) (by simp; decide)⟩
