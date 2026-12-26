import OMAStatements.S_mo_277644

open OMA.S_mo_277644

theorem OMA.solution : type_of% @OMA.S_mo_277644.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C _ _ _ l q δ hq hδ
    have h₁ : δ.range = (nsmulAddMonoidHom l : C →+ C).ker := by
      ext c
      exact (hδ c).symm
    have h₂ : δ.ker = q.range := by
      ext b
      exact hq b
    refine ⟨h₁, h₂, ?_⟩
    rw [← h₁, ← h₂]
    exact ⟨QuotientAddGroup.quotientKerEquivRange δ⟩
  · intro g l hl
    letI : NeZero l := ⟨Nat.ne_of_gt hl⟩
    let f : (Fin (2 * g) → ℤ) →+ (Fin (2 * g) → ZMod l) :=
      { toFun := fun v i => (v i : ZMod l)
        map_zero' := by ext i; simp
        map_add' := by intro a b; ext i; simp }
    have hf : Function.Surjective f := by
      intro v
      refine ⟨fun i => (v i).val, ?_⟩
      ext i
      change ((↑((v i).val) : ℤ) : ZMod l) = v i
      simp
    have hk : f.ker = (nsmulAddMonoidHom l : (Fin (2 * g) → ℤ) →+ _).range := by
      ext v
      change f v = 0 ↔ ∃ w : Fin (2 * g) → ℤ, l • w = v
      constructor
      · intro hv
        have hd : ∀ i, (l : ℤ) ∣ v i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) l).mp (congrFun hv i)
        choose w hw using hd
        refine ⟨w, ?_⟩
        funext i
        change l • w i = v i
        rw [nsmul_eq_mul, hw]
      · rintro ⟨w, rfl⟩
        funext i
        change ((↑(l • w i) : ZMod l)) = 0
        simp [nsmul_eq_mul]
    refine ⟨?_, ?_⟩
    · rw [← hk]
      exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hf⟩
    · rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  · intro C _ l hl c hc hn
    have hd := addOrderOf_dvd_of_nsmul_eq_zero hc
    rcases (Nat.dvd_prime hl).mp hd with h | h
    · exact (hn (AddMonoid.addOrderOf_eq_one_iff.mp h)).elim
    · exact h
