import OMAReductions.R_Erdos644_erdos_644_parts_ii_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R2_H2_R1.H1 := by
  classical
  intro q hq k
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero]
    positivity
  let d := k / q
  let V := Fin (k + d)
  let F : Set (Finset V) := {e | e.card = k}
  have hv : Fintype.card V = k + d := Fintype.card_fin _
  have lower : ((d + 1 : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound k q 2 := by
    unfold Hypergraph.subfamilyTransversalBound
    refine le_iInf fun b ↦ le_iInf fun hb ↦ ?_
    have hit : F.HasFiniteTransversal b := by
      apply hb V F (fun _ he ↦ he)
      intro E hE hqE
      -- The union of at most q complements covers at most q*d vertices.
      let U := E.biUnion fun e ↦ eᶜ
      have hu : U.card ≤ q * d := by
        refine (Finset.card_biUnion_le_card_mul E (fun e ↦ eᶜ) d ?_).trans
          (Nat.mul_le_mul_right d hqE)
        intro e he
        have he' : e.card = k := hE he
        rw [Finset.card_compl, hv, he']
        simp
      have hpos : 0 < Uᶜ.card := by
        rw [Finset.card_compl, hv]
        apply Nat.sub_pos_of_lt
        refine hu.trans_lt ?_
        rcases Nat.eq_zero_or_pos d with hd | hd
        · rw [hd, mul_zero, add_zero]
          exact Nat.pos_of_ne_zero hk
        exact (Nat.mul_div_le k q).trans_lt (Nat.lt_add_of_pos_right hd)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      refine ⟨{x}, by simp, fun e he ↦ ⟨x, by simp, ?_⟩⟩
      by_contra h
      exact Finset.mem_compl.mp hx (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_compl.mpr h⟩)
    obtain ⟨S, hs, hhit⟩ := hit
    suffices d + 1 ≤ b by exact_mod_cast this
    by_contra! h
    have hc : k ≤ Sᶜ.card := by rw [Finset.card_compl, hv]; omega
    obtain ⟨e, he, heq⟩ := Finset.exists_subset_card_eq hc
    obtain ⟨x, hx, hxe⟩ := hhit e heq
    exact Finset.mem_compl.mp (he hxe) hx
  have hl := ENat.toNat_le_toNat lower (Erdos644.transversalBound_lt_top k q (by omega)).ne
  rw [ENat.toNat_coe] at hl
  have hlt : k < q * (d + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mp (Nat.lt_succ_self d)
  exact_mod_cast hlt.le.trans (Nat.mul_le_mul_left q hl)
