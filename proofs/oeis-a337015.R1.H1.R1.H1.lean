import OMAReductions.R_oeis_a337015_R1_H1_R1

-- Step oeis-a337015.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a337015.R1.H1.R1
-- Credit: @derek1403
-- S_2 has prime order 2, so its subgroups are exactly bot and top, and only top acts
-- transitively on two points. The ratio is 2 / 1 and log 2 > 1/2.

theorem OMA.solution : OMA.R_oeis_a337015_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a337015_R1_H1_R1.H1
  intro n _ hn
  subst hn
  have hcard : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  haveI : Fact (Nat.card (Equiv.Perm (Fin 2))).Prime := ⟨by rw [hcard]; exact Nat.prime_two⟩
  have hbt : (⊥ : Subgroup (Equiv.Perm (Fin 2))) ≠ ⊤ := by
    intro h
    have := congrArg (fun H : Subgroup (Equiv.Perm (Fin 2)) => Nat.card H) h
    simp only [Subgroup.card_bot, Subgroup.card_top, hcard] at this
    omega
  have hall : ∀ H : Subgroup (Equiv.Perm (Fin 2)), H = ⊥ ∨ H = ⊤ :=
    fun H => Subgroup.eq_bot_or_eq_top_of_prime_card H
  have hA : OMA.S_oeis_a337015.A005432 2 = 2 := by
    unfold OMA.S_oeis_a337015.A005432
    rw [Nat.card_eq_two_iff]
    refine ⟨⊥, ⊤, hbt, ?_⟩
    ext H
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact hall H
  have htop : MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2) := by
    constructor
    intro x y
    exact ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, by
      rw [Subgroup.smul_def, Equiv.Perm.smul_def]; exact Equiv.swap_apply_left x y⟩
  have hbot : ¬ MulAction.IsPretransitive (⊥ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2) := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_smul_eq (0 : Fin 2) 1
    have h1 : (g : Equiv.Perm (Fin 2)) = 1 := Subgroup.mem_bot.mp g.2
    rw [Subgroup.smul_def, Equiv.Perm.smul_def, h1] at hg
    exact absurd hg (by decide)
  have ha : OMA.S_oeis_a337015.a 2 = 1 := by
    unfold OMA.S_oeis_a337015.a
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⊤, htop⟩, ?_⟩
    rintro ⟨H, hH⟩
    rcases hall H with rfl | rfl
    · exact absurd hH hbot
    · rfl
  rw [hA, ha]
  have := Real.log_two_gt_d9
  norm_num
  linarith
