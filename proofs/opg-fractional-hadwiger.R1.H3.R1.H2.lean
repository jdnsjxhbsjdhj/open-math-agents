import OMAReductions.R_opg_fractional_hadwiger_R1_H3_R1

-- Step opg-fractional-hadwiger.R1.H3.R1.H2: hypothesis H2 of reduction opg-fractional-hadwiger.R1.H3.R1
-- Credit: @wholien
-- Unit weighting of branch sets, as in Harvey–Wood, Parameters tied to treewidth.

open OMA.S_opg_fractional_hadwiger Finset

theorem OMA.solution : OMA.R_opg_fractional_hadwiger_R1_H3_R1.H2 := by
  intro V _ _ G
  classical
  have nonempty {X : Finset V} (h : IsConn G X) : X.Nonempty := by
    obtain ⟨x⟩ := h.nonempty
    exact ⟨x.val, x.property⟩
  let M := {t : ℕ | ∃ f : Fin t → Finset V, (∀ i, IsConn G (f i)) ∧
    ∀ i j, i ≠ j → Disjoint (f i) (f j) ∧ ∃ x ∈ f i, ∃ y ∈ f j, G.Adj x y}
  have inj {t : ℕ} {f : Fin t → Finset V} (hc : ∀ i, IsConn G (f i))
      (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j)) : Function.Injective f := by
    intro i j he
    obtain ⟨v, hv⟩ := nonempty (hc i)
    exact by_contra fun h => disjoint_left.mp (hd i j h) hv (he ▸ hv)
  have hm : M.Nonempty := ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hb : BddAbove M := by
    refine ⟨Fintype.card (Finset V), ?_⟩
    rintro t ⟨f, hc, hd⟩
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective f (inj hc fun i j h => (hd i j h).1)
  obtain ⟨f, hc, hd⟩ := Nat.sSup_mem hm hb
  unfold hadf
  apply le_csSup
  · -- Every member contains a vertex, so its weight is at most one.
    refine ⟨(Fintype.card (Finset V) : ℝ), ?_⟩
    rintro _ ⟨B, w, hB, hw, cap, rfl⟩
    calc
      _ ≤ ∑ _X ∈ B, (1 : ℝ) := by
        apply sum_le_sum
        intro X hX
        obtain ⟨v, hv⟩ := nonempty (hB.1 X hX)
        exact (single_le_sum (f := w) (fun Y _ => hw Y) (mem_filter.mpr ⟨hX, hv⟩)).trans (cap v)
      _ ≤ _ := by simpa using (show (B.card : ℝ) ≤ Fintype.card (Finset V) by exact_mod_cast card_le_univ B)
  · refine ⟨univ.image f, fun _ => 1, ⟨?_, ?_⟩, fun _ => zero_le_one, ?_, ?_⟩
    · intro X hX
      obtain ⟨i, _, rfl⟩ := mem_image.mp hX
      exact hc i
    · intro X hX Y hY
      obtain ⟨i, _, rfl⟩ := mem_image.mp hX
      obtain ⟨j, _, rfl⟩ := mem_image.mp hY
      by_cases h : i = j
      · subst j
        exact Or.inl (by simpa using nonempty (hc i))
      · exact Or.inr (hd i j h).2
    · intro v
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one]
      apply card_le_one.mpr
      intro X hX Y hY
      obtain ⟨hx, hv⟩ := mem_filter.mp hX
      obtain ⟨hy, hw⟩ := mem_filter.mp hY
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      exact congrArg f (by_contra fun h => disjoint_left.mp (hd i j h).1 hv hw)
    · simp [card_image_of_injective _ (inj hc fun i j h => (hd i j h).1), had, M]
