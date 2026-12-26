import OMAStatements.S_mo_33650

open OMA.S_mo_33650

theorem OMA.solution : type_of% @OMA.S_mo_33650.main := by
  intro G X _ _ _
  let K := ineffKernel G X
  have triv (g : G) (hg : g ∈ K) (x : X) : g • x = x := by
    have hh : MulAction.toPermHom G X g = 1 := hg
    exact congrArg (fun p : Equiv.Perm X => p x) hh
  have mem (g : G) (hg : ∀ x : X, g • x = x) : g ∈ K := by
    change MulAction.toPermHom G X g = 1
    ext x
    exact hg x
  have base (g : G) (x : X) : (QuotientGroup.mk g : G ⧸ K) • x = g • x := rfl
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro q
    refine Quotient.inductionOn' q ?_
    intro g hg
    exact (QuotientGroup.eq_one_iff g).mpr (mem g hg)
  · refine ⟨Quotient.congr (Equiv.refl X) ?_⟩
    intro x y
    change (∃ g : G, g • y = x) ↔ (∃ q : G ⧸ K, q • y = x)
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨QuotientGroup.mk g, hg⟩
    · rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, hq⟩
  · intro H free
    have disj : H ⊓ K = ⊥ := by
      apply le_antisymm _ bot_le
      intro g hg
      obtain ⟨x⟩ := ‹Nonempty X›
      exact Subgroup.mem_bot.mpr (free g hg.1 x (triv g hg.2 x))
    refine ⟨disj, ?_, ?_⟩
    · intro hk ht
      apply hk
      simpa [ht] using disj
    · intro hi
      haveI : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hi
      apply Nat.card_le_card_of_injective (fun k : K => (QuotientGroup.mk k.val : G ⧸ H))
      intro a b hab
      have hH : a.val⁻¹ * b.val ∈ H := QuotientGroup.leftRel_apply.mp (Quotient.exact' hab)
      have hK : a.val⁻¹ * b.val ∈ K := K.mul_mem (K.inv_mem a.property) b.property
      have hz : a.val⁻¹ * b.val = 1 :=
        Subgroup.mem_bot.mp (disj ▸ (show a.val⁻¹ * b.val ∈ H ⊓ K from ⟨hH, hK⟩))
      exact Subtype.ext (inv_mul_eq_one.mp hz)
  · intro E _ pi equivariant
    constructor
    · intro hfix
      let sm : (G ⧸ K) → E → E := fun q e =>
        Quotient.liftOn' q (fun g => g • e) fun a b hab => by
          have he := hfix (a⁻¹ * b) (QuotientGroup.leftRel_apply.mp hab) e
          simpa [mul_smul] using (congrArg (a • ·) he).symm
      let act : MulAction (G ⧸ K) E :=
        { smul := sm
          one_smul := fun e => one_smul G e
          mul_smul := fun q r e =>
            Quotient.inductionOn₂' q r fun a b => mul_smul a b e }
      refine ⟨act, fun _ _ => rfl, ?_⟩
      intro q e
      refine Quotient.inductionOn' q ?_
      intro g
      exact equivariant g e
    · rintro ⟨act, agrees, _⟩ g hg e
      have hq : (QuotientGroup.mk g : G ⧸ K) = 1 := (QuotientGroup.eq_one_iff g).mpr hg
      have he := agrees g e
      rw [hq] at he
      exact he.symm.trans (@one_smul _ _ _ act e)
