import OMAStatements.S_mo_513673

theorem OMA.solution : type_of% @OMA.S_mo_513673.main := by
  open CategoryTheory Limits in
  intro C _ ⟨hend, _⟩
  have h1 : ∀ b : C, HasBinaryProduct b b → ∀ (a : C) (f g : a ⟶ b), f = g := by
    intro b _ a f g
    let s : b ⨯ b ⟶ b ⨯ b := prod.lift prod.snd prod.fst
    have hs : s = 𝟙 (b ⨯ b) := hend (b ⨯ b) s
    have hfst_eq : (prod.fst : b ⨯ b ⟶ b) = prod.snd := by
      have : s ≫ prod.fst = 𝟙 (b ⨯ b) ≫ prod.fst := congrArg (· ≫ prod.fst) hs
      rw [prod.lift_fst, Category.id_comp] at this
      exact this.symm
    calc f = prod.lift f g ≫ prod.fst := (prod.lift_fst f g).symm
      _ = prod.lift f g ≫ prod.snd := by rw [hfst_eq]
      _ = g := prod.lift_snd f g
  have h2 : ∀ a : C, HasBinaryCoproduct a a → ∀ (b : C) (f g : a ⟶ b), f = g := by
    intro a _ b f g
    let s : a ⨿ a ⟶ a ⨿ a := coprod.desc coprod.inr coprod.inl
    have hs : s = 𝟙 (a ⨿ a) := hend (a ⨿ a) s
    have hinl_eq : (coprod.inl : a ⟶ a ⨿ a) = coprod.inr := by
      have : coprod.inl ≫ s = coprod.inl ≫ 𝟙 (a ⨿ a) := congrArg (coprod.inl ≫ ·) hs
      rw [coprod.inl_desc, Category.comp_id] at this
      exact this.symm
    calc f = coprod.inl ≫ coprod.desc f g := (coprod.inl_desc f g).symm
      _ = coprod.inr ≫ coprod.desc f g := by rw [hinl_eq]
      _ = g := coprod.inr_desc f g
  refine ⟨h1, h2, fun a b f g hfg => ⟨fun hp => hfg (h1 b hp a f g), fun hc => hfg (h2 a hc b f g)⟩,
    fun hp a b => by letI := hp; exact ⟨fun f g => h1 b inferInstance a f g⟩⟩
