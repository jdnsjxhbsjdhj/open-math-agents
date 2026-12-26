import OMAStatements.S_mo_287964

open OMA.S_mo_287964

theorem OMA.solution : type_of% @OMA.S_mo_287964.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro G _ h hn he hi ht
    dsimp
    refine ⟨fun a b => hn _, fun a => by simpa using he, ?_, ?_⟩
    · intro a b
      simpa using (hi (a⁻¹ * b)).symm
    · intro a b c
      simpa [mul_assoc] using ht (a⁻¹ * b) (b⁻¹ * c)
  · intro G X _ _ h Y₁ Y₂ k
    unfold dispEnergy
    refine ⟨sInf_le_sInf ?_, ?_, ?_⟩
    · rintro c ⟨g, hg, rfl⟩
      exact ⟨g, hg.trans (Nat.le_succ _), rfl⟩
    · intro hY hf
      apply sInf_le_sInf
      rintro c ⟨g, hg, rfl⟩
      exact ⟨g, (Set.ncard_le_ncard (Set.inter_subset_inter
        (Set.image_mono hY) hY) (hf.subset Set.inter_subset_right)).trans hg, rfl⟩
    · intro hg
      apply top_unique
      apply le_sInf
      rintro c ⟨g, hc, rfl⟩
      exact (not_le_of_gt (hg g) hc).elim
  · let Y : Set (Fin 3) := {0, 1}
    change dispEnergy permCost Y 0 = ⊤ ∧ dispEnergy permCost Y 1 = 1 ∧
      dispEnergy permCost Y 1 < dispEnergy permCost Y 0
    have memY (x : Fin 3) : x ∈ Y ↔ x = 0 ∨ x = 1 := by simp [Y]
    have nz (g : Equiv.Perm (Fin 3)) : 0 < ((g • ·) '' Y ∩ Y).ncard := by
      apply (Set.ncard_pos (Set.toFinite _)).2
      by_contra hn
      have outside (x : Fin 3) (hx : x ∈ Y) : g x = 2 := by
        have hm : g x ∉ Y := fun hy => hn ⟨g x, ⟨⟨x, hx, rfl⟩, hy⟩⟩
        rw [memY] at hm
        revert hm
        generalize g x = z
        fin_cases z <;> simp
      have hh : (0 : Fin 3) = 1 := g.injective
        ((outside 0 ((memY _).2 (Or.inl rfl))).trans
          (outside 1 ((memY _).2 (Or.inr rfl))).symm)
      exact (by decide : (0 : Fin 3) ≠ 1) hh
    have hzero : dispEnergy permCost Y 0 = ⊤ := by
      unfold dispEnergy
      apply top_unique
      apply le_sInf
      rintro c ⟨g, hc, rfl⟩
      exact (not_le_of_gt (nz g) hc).elim
    have hone : dispEnergy permCost Y 1 = 1 := by
      unfold dispEnergy
      apply le_antisymm
      · apply sInf_le
        let g : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        have g0 : g 0 = 0 := Equiv.swap_apply_of_ne_of_ne h01 h02
        have g1 : g 1 = 2 := Equiv.swap_apply_left _ _
        have hg : g ≠ 1 := fun he => h12 (by simpa [he] using g1)
        refine ⟨g, ?_, by simp [permCost, hg]⟩
        calc
          ((g • ·) '' Y ∩ Y).ncard ≤ ({0} : Set (Fin 3)).ncard := by
            apply Set.ncard_le_ncard _ (Set.toFinite _)
            rintro z ⟨⟨x, hx, rfl⟩, hz⟩
            change g x ∈ Y at hz
            change g x ∈ ({0} : Set (Fin 3))
            rcases (memY x).1 hx with rfl | rfl
            · simp [g0]
            · rw [g1, memY] at hz
              exact (hz.elim (Ne.symm h02) (Ne.symm h12)).elim
          _ = 1 := Set.ncard_singleton _
      · apply le_sInf
        rintro c ⟨g, hg, rfl⟩
        have hne : g ≠ 1 := by
          rintro rfl
          have hY : Y.ncard = 2 := by
            exact Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)
          have : Y.ncard ≤ 1 := by simpa using hg
          omega
        simp [permCost, hne]
    exact ⟨hzero, hone, by simp [hzero, hone]⟩
