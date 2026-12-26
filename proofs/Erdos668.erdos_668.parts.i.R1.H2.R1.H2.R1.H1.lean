import OMAReductions.R_Erdos668_erdos_668_parts_i_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n hn x hx best
  let d (u v : ℝ × ℝ) := (u.1 - v.1)^2 + (u.2 - v.2)^2
  have count (B : Finset (ℝ × ℝ)) (e : Fin n ≃ ↥B) :
      ((B ×ˢ B).filter (fun p => d p.1 p.2 = 1)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        d (e p.1).val (e p.2).val = 1)).card := by
    symm
    apply Finset.card_bij (fun p _ => ((e p.1).val, (e p.2).val))
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(e p.1).property, (e p.2).property⟩, (Finset.mem_filter.mp hp).2⟩
    · intro p _ q _ h
      exact Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst h)))
        (e.injective (Subtype.ext (congrArg Prod.snd h)))
    · rintro ⟨u, v⟩ h
      obtain ⟨huv, hd⟩ := Finset.mem_filter.mp h
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      refine ⟨(e.symm ⟨u, hu⟩, e.symm ⟨v, hv⟩), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hd⟩
      · simp
  let i : Fin n := ⟨0, hn⟩
  let t (a : Fin n) := x a - x i
  let A := Finset.univ.image t
  have ht : Function.Injective t := fun _ _ h => hx (sub_left_inj.mp h)
  let f (a : Fin n) : ↥A := ⟨t a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  let e := Equiv.ofBijective f (by
    constructor
    · exact fun _ _ h => ht (congrArg Subtype.val h)
    · intro b
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp b.property
      exact ⟨a, Subtype.ext ha⟩)
  have dist (a b : Fin n) : d (e a).val (e b).val = d (x a) (x b) := by
    change d (t a) (t b) = _
    simp [t, d]
  refine ⟨A, by simp [A, Finset.card_image_of_injective _ ht],
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, sub_self (x i)⟩, ?_, e, dist⟩
  intro B hB
  let g : Fin n ≃ ↥B := (Fintype.equivFinOfCardEq (by simpa using hB :
    Fintype.card ↥B = n)).symm
  change ((B ×ˢ B).filter (fun p => d p.1 p.2 = 1)).card ≤
    ((A ×ˢ A).filter (fun p => d p.1 p.2 = 1)).card
  rw [count B g, count A e]
  simp only [dist]
  exact best (fun a => (g a).val) (Subtype.val_injective.comp g.injective)
