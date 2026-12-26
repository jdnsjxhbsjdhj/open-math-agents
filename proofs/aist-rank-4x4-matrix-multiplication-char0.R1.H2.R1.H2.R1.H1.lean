import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1
-- Credit: @nobody519

open Module Submodule

private theorem selectLifts {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (W : Submodule ℚ V) (S : Set V) (n : ℕ)
    (bound : finrank ℚ ((span ℚ S).map W.mkQ) ≤ n) :
    ∃ r, r ≤ n ∧ ∃ z : Fin r → V, (∀ i, z i ∈ S) ∧
      ∀ N : Submodule ℚ V, W ≤ N → (∀ i, z i ∈ N) → span ℚ S ≤ N := by
  classical
  obtain ⟨B, sub, spans, ind⟩ := exists_linearIndependent ℚ (W.mkQ '' S)
  let := ind.finite
  let := Fintype.ofFinite B
  have card := finrank_span_eq_card ind
  rw [Subtype.range_coe, spans, ← map_span] at card
  let e := (Fintype.equivFin B).symm
  choose z hz he using fun i => sub (e i).property
  refine ⟨_, card.symm.le.trans bound, z, hz, ?_⟩
  intro N hW hN
  have h : (span ℚ S).map W.mkQ ≤ N.map W.mkQ := by
    rw [map_span, ← spans]
    apply span_le.mpr
    intro b hb
    obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
    exact ⟨z i, hN i, (he i).trans (congrArg Subtype.val hi)⟩
  rw [map_le_iff_le_comap, comap_map_eq, ker_mkQ, sup_eq_left.mpr hW] at h
  exact h

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V X Y _ _ _ P T dim
  constructor
  · rintro ⟨u, v, hT⟩
    let x := fun i => P (u i) (v i)
    let L := span ℚ (Set.range x)
    change T ≤ L at hT
    have rn := (T.mkQ.comp L.subtype).finrank_range_add_finrank_ker
    rw [← finrank_map_subtype_eq L, LinearMap.ker_comp, map_comap_eq,
      range_subtype, ker_mkQ, LinearMap.range_comp, range_subtype,
      inf_eq_right.mpr hT, dim] at rn
    have size : finrank ℚ L ≤ 47 := by
      exact (finrank_range_le_card (R := ℚ) x).trans (by simp)
    have bound : finrank ℚ (L.map T.mkQ) ≤ 31 := by omega
    obtain ⟨r, hr, z, hz, cover⟩ := selectLifts T (Set.range x) 31 bound
    choose k hk using hz
    have small : (Finset.univ.image k).card ≤ 31 :=
      Finset.card_image_le.trans (by simpa using hr)
    obtain ⟨J, incl, _, count⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ _) small (by simp)
    have rest : Jᶜ.card = 16 := by rw [Finset.card_compl, count, Fintype.card_fin]
    let e := (Finset.equivFinOfCardEq count).symm
    let d := (Finset.equivFinOfCardEq rest).symm
    refine ⟨fun i => u (e i), fun i => v (e i), fun j => u (d j), ?_⟩
    let G := Set.range fun i => x (e i)
    let M := span ℚ G ⊔ T
    have kept (i : Fin 47) (hi : i ∈ J) : x i ∈ G := by
      obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
      exact ⟨j, congrArg x (congrArg Subtype.val hj)⟩
    have hLM : L ≤ M := by
      apply cover M le_sup_right
      intro i
      rw [← hk i]
      exact (show span ℚ G ≤ M from le_sup_left)
        (subset_span (kept _ (incl (Finset.mem_image_of_mem k (Finset.mem_univ i)))))
    have hML : M ≤ L := by
      refine sup_le (span_mono ?_) hT
      rintro _ ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    apply hML.trans
    apply span_mono
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ J
    · exact Or.inl (kept i hi)
    · obtain ⟨j, hj⟩ := d.surjective ⟨i, Finset.mem_compl.mpr hi⟩
      refine Or.inr ⟨hLM (subset_span (Set.mem_range_self i)), j, v i, ?_⟩
      have eq : (d j).val = i := congrArg Subtype.val hj
      change x i = P (u (d j).val) (v i)
      rw [eq]
  · rintro ⟨a, b, l, test⟩
    let G := Set.range fun i => P (a i) (b i)
    let W := span ℚ G
    let M := W ⊔ T
    let S := {m | m ∈ M ∧ ∃ j y, m = P (l j) y}
    change M ≤ span ℚ (G ∪ S) at test
    have sub : span ℚ S ≤ M := span_le.mpr fun _ hm => hm.1
    have project : M ≤ comap W.mkQ (T.map W.mkQ) := by
      rw [comap_map_eq, ker_mkQ, sup_comm]
    have bound : finrank ℚ ((span ℚ S).map W.mkQ) ≤ 16 :=
      (Submodule.finrank_mono (map_le_iff_le_comap.mpr (sub.trans project))).trans
        ((finrank_map_le W.mkQ T).trans dim.le)
    obtain ⟨r, hr, z, hz, cover⟩ := selectLifts W S 16 bound
    choose j y he using fun i => (hz i).2
    let c : Fin 16 → X := fun i => if h : i.val < r then l (j ⟨i.val, h⟩) else a 0
    let d : Fin 16 → Y := fun i => if h : i.val < r then y ⟨i.val, h⟩ else b 0
    refine ⟨Fin.append a c, Fin.append b d, ?_⟩
    let N := span ℚ (Set.range fun i => P (Fin.append a c i) (Fin.append b d i))
    have hW : W ≤ N := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact subset_span ⟨Fin.castAdd 16 i, by simp only [Fin.append_left]⟩
    apply (show T ≤ M from le_sup_right).trans
    apply test.trans
    rw [span_union]
    refine sup_le hW (cover N hW ?_)
    intro i
    apply subset_span
    refine ⟨Fin.natAdd 31 (Fin.castLE hr i), ?_⟩
    simp only [Fin.append_right, he i, c, d, Fin.val_castLE, dif_pos i.isLt]
