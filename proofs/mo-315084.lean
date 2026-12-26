import OMAStatements.S_mo_315084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315084.main := by
  constructor
  · intro F _ _
    classical
    set q := Fintype.card F
    let nz := {v : F × F // v ≠ (0, 0)}
    let f : Matrix.SpecialLinearGroup (Fin 2) F → nz × F := fun g ↦
      (⟨(g.1 0 0, g.1 1 0), by
        intro h0
        simp only [Prod.mk.injEq] at h0
        have hd := g.2
        rw [Matrix.det_fin_two, h0.1, h0.2] at hd
        norm_num at hd⟩,
       if g.1 0 0 ≠ 0 then g.1 0 1 else g.1 1 1)
    have hbij : Function.Bijective f := by
      constructor
      · intro g₁ g₂ heq
        have hcol := congrArg (fun p : nz × F ↦ p.1.1) heq
        have ht := congrArg Prod.snd heq
        simp only [f, Prod.mk.injEq] at hcol ht
        have ha_eq : g₁.1 0 0 = g₂.1 0 0 := hcol.1
        have hb_eq : g₁.1 1 0 = g₂.1 1 0 := hcol.2
        have hd1 : g₁.1 0 0 * g₁.1 1 1 - g₁.1 0 1 * g₁.1 1 0 = 1 := by
          have := g₁.2; rwa [Matrix.det_fin_two] at this
        have hd2 : g₂.1 0 0 * g₂.1 1 1 - g₂.1 0 1 * g₂.1 1 0 = 1 := by
          have := g₂.2; rwa [Matrix.det_fin_two] at this
        rw [← ha_eq] at ht
        have h01 : g₁.1 0 1 = g₂.1 0 1 := by
          by_cases ha : g₁.1 0 0 ≠ 0
          · rwa [if_pos ha, if_pos ha] at ht
          · have ha0 : g₁.1 0 0 = 0 := not_not.mp ha
            have hb : g₁.1 1 0 ≠ 0 := fun hb0 ↦ by rw [ha0, hb0] at hd1; norm_num at hd1
            rw [ha0] at hd1; rw [← ha_eq, ha0, ← hb_eq] at hd2
            exact mul_right_cancel₀ hb (by linear_combination hd2 - hd1)
        have h11 : g₁.1 1 1 = g₂.1 1 1 := by
          by_cases ha : g₁.1 0 0 ≠ 0
          · rw [if_pos ha, if_pos ha] at ht
            rw [← ha_eq, ← hb_eq, ← ht] at hd2
            exact mul_left_cancel₀ ha (by linear_combination hd1 - hd2)
          · rwa [if_neg ha, if_neg ha] at ht
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
        · exact ha_eq
        · exact h01
        · exact hb_eq
        · exact h11
      · rintro ⟨⟨⟨a, b⟩, hv⟩, t⟩
        by_cases ha : a ≠ 0
        · refine ⟨⟨!![a, t; b, (1 + b * t) / a], by
            rw [Matrix.det_fin_two]; change a * ((1 + b * t) / a) - t * b = 1; field_simp [ha]; ring⟩, ?_⟩
          apply Prod.ext
          · apply Subtype.ext; rfl
          · simp [f, ha]
        · have ha0 : a = 0 := not_not.mp ha
          have hb : b ≠ 0 := fun hb0 ↦ hv (Prod.ext ha0 hb0)
          refine ⟨⟨!![a, -b⁻¹; b, t], by
            rw [Matrix.det_fin_two]; change a * t - (-b⁻¹) * b = 1; rw [ha0]; field_simp [hb]; ring⟩, ?_⟩
          apply Prod.ext
          · apply Subtype.ext; rfl
          · simp [f, ha0]
    have hnz : Fintype.card nz = q ^ 2 - 1 := by
      have hc : Fintype.card nz = Fintype.card (F × F) - 1 := by
        simpa [nz] using Fintype.card_subtype_compl (fun v : F × F ↦ v = (0, 0))
      rw [hc, Fintype.card_prod, sq]
    rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
      Fintype.card_prod, hnz, mul_comm]
  · intro p _ n
    dsimp only
    refine ⟨MonoidHom.normal_ker _, fun g hg ↦ ?_⟩
    have hcomp : (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)) =
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).comp
          (PadicInt.toZModPow (n + 1)) :=
      (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n)).symm
    change Matrix.SpecialLinearGroup.map (PadicInt.toZModPow n) g = 1
    apply Subtype.ext; ext i j
    have hij := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ (n + 1))) ↦
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) (M.1 i j)) hg
    have hval := RingHom.congr_fun hcomp (g.1 i j)
    simp only [RingHom.comp_apply] at hval
    change PadicInt.toZModPow n (g.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) i j
    rw [hval]
    by_cases h : i = j
    · subst h; simpa [Matrix.one_apply, ZMod.cast_one (pow_dvd_pow p (Nat.le_succ n))] using hij
    · simpa [Matrix.one_apply, h] using hij
