import OMAStatements.S_mo_317707

open OMA.S_mo_317707 Finset

private def cone (v : Fin 5) (L : Finset Face) : Set Face :=
  {b | b = {v} ∨ b.erase v ∈ L}

private theorem collapse (v : Fin 5) (L : Finset Face)
    (h : ∀ a ∈ L, a.Nonempty ∧ v ∉ a) : Collapses (cone v L) {{v}} := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases ht : L.Nonempty
    · obtain ⟨a, ha, hm⟩ := L.exists_max_image Finset.card ht
      obtain ⟨hne,hv⟩ := h a ha
      have he : a.erase v = a := erase_eq_of_notMem hv
      have hi : (insert v a : Face).erase v = a := erase_insert hv
      have split (b : Face) (hb : b.erase v = a) : b = a ∨ b = insert v a := by
        rw [← hb]
        by_cases hx : v ∈ b
        · exact Or.inr (insert_erase hx).symm
        · exact Or.inl (erase_eq_of_notMem hx).symm
      refine Collapses.step _ _ a v (Or.inr (he.symm ▸ ha : a.erase v ∈ L)) hv
        (Or.inr (by rw [hi]; exact ha)) ?_ ?_
      · intro b hb hab
        have hs : a ⊆ b.erase v := by
          intro i hx
          exact mem_erase.mpr ⟨fun e => hv (e ▸ hx), hab hx⟩
        rcases hb with rfl | hb
        · obtain ⟨i, hx⟩ := hne
          simpa using hs hx
        · exact split b (eq_of_subset_of_card_le hs (hm _ hb)).symm
      · have eq : {b ∈ cone v L | b ≠ a ∧ b ≠ insert v a} = cone v (L.erase a) := by
          ext b
          change (b = {v} ∨ b.erase v ∈ L) ∧ _ ↔ b = {v} ∨ b.erase v ∈ L.erase a
          rw [mem_erase]
          constructor
          · rintro ⟨hb, h1, h2⟩
            exact hb.imp_right fun hh => ⟨fun heq => (split b heq).elim h1 h2, hh⟩
          · rintro (hb | ⟨h1,h2⟩)
            · subst b
              have hn : ({v} : Face).erase v ≠ a := by simp [hne.ne_empty.symm]
              exact ⟨Or.inl rfl, fun e => hn (e ▸ he), fun e => hn (e ▸ hi)⟩
            · exact ⟨Or.inr h2, fun e => h1 (e ▸ he), fun e => h1 (e ▸ hi)⟩
        rw [eq]
        exact ih (L.erase a) (erase_ssubset ha) (fun b hb => h b (mem_of_mem_erase hb))
    · have eq : cone v L = {{v}} := by
        ext b
        simp [cone, not_nonempty_iff_eq_empty.mp ht]
      rw [eq]
      exact .refl _
    
private theorem positive {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (h : (∑ i, x i) = 1) : 0 < peak x := by
  by_contra! hn
  have hle : ∑ i, x i ≤ 0 :=
    sum_nonpos fun i hi => (le_sup' x hi).trans hn
  linarith

private theorem cont {n : ℕ} [NeZero n] : Continuous (peak (n := n)) := by
  exact Continuous.finset_sup'_apply univ_nonempty (fun i _ => continuous_apply i)

theorem OMA.solution : type_of% @OMA.S_mo_317707.main := by
  constructor
  · intro v
    let L : Finset Face := univ.filter fun a => a.Nonempty ∧ v ∉ a
    have eq : {a : Face | a.Nonempty} = cone v L := by
      ext a
      change a.Nonempty ↔ a = {v} ∨ a.erase v ∈ L
      simp only [L, mem_filter, mem_univ, true_and, notMem_erase, not_false_eq_true,
        and_true, nonempty_iff_ne_empty, Ne, erase_eq_empty_iff]
      have h : ({v} : Face) ≠ ∅ := by simp
      grind
    rw [eq]
    exact collapse v L (fun a ha => (mem_filter.mp ha).2)
  · intro K t _ _
    let x : Directions K → ℝ := fun p => peak p.val.1
    let y : Directions K → ℝ := fun p => peak p.val.2
    have hx (p) : 0 < x p := positive _ p.property.2.2.1
    have hy (p) : 0 < y p := positive _ p.property.2.2.2.1
    have hd (p) := add_pos (hx p) (hy p)
    let r (p) := y p / (x p + y p)
    have hr (p) : r p * x p = (1 - r p) * y p := by
      unfold r
      have hn := (hd p).ne'
      field_simp
      ring
    let f : Level K t → Frontier K := fun q =>
      ⟨(q.val.1, r q.val.1), div_pos (hy _) (hd _),
        (div_lt_one (hd _)).mpr (lt_add_of_pos_left _ (hx _)), hr _⟩
    let g : Frontier K → Level K t := fun q => ⟨(q.val.1, t), rfl⟩
    have hcx : Continuous x := cont.comp (continuous_fst.comp continuous_subtype_val)
    have hcy : Continuous y := cont.comp (continuous_snd.comp continuous_subtype_val)
    have hcr : Continuous r := hcy.div (hcx.add hcy) (fun p => (hd p).ne')
    refine ⟨⟨⟨f,g,?_,?_⟩,?_,?_⟩,fun _ => rfl⟩
    · intro q
      exact Subtype.ext (Prod.ext rfl q.property.symm)
    · intro q
      refine Subtype.ext (Prod.ext rfl ?_)
      change r q.val.1 = q.val.2
      apply (div_eq_iff (hd _).ne').mpr
      have he : q.val.2 * x q.val.1 = (1 - q.val.2) * y q.val.1 := q.property.2.2
      linarith
    · change Continuous f
      unfold f
      fun_prop
    · change Continuous g
      unfold g
      fun_prop
