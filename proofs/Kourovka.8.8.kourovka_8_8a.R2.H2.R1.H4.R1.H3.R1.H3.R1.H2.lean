import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H3_R1

-- Step Kourovka.8.8.kourovka_8_8a.R2.H2.R1.H4.R1.H3.R1.H3.R1.H2
-- Credit: @qwe75983

/-! The sign fixes the orientation, then the starting letter fixes the rotation. -/

private theorem same_tail {α : Type} {r x y : List α} {e : α}
    (hn : r.Nodup) (hx : r.IsRotated (e :: x)) (hy : r.IsRotated (e :: y)) :
    x = y := by
  have hr : r ≠ [] := by
    intro h
    rw [h] at hx
    simp at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have he : (r.rotate i).head? = (r.rotate j).head? := by
    rw [hi, hj]
    rfl
  rw [← List.rotate_mod r i, ← List.rotate_mod r j] at he
  have hij : i % r.length = j % r.length := by
    simpa only [List.head?_rotate, Nat.mod_lt, List.length_pos_of_ne_nil hr,
      List.getElem?_eq_getElem, Option.some_inj, hn.getElem_inj_iff] using he
  have h := hn.rotate_congr_iff.mpr (Or.inl hij)
  rw [hi, hj] at h
  exact (List.cons.inj h).2

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro A r s s' p p' q q' e hn hp hs hs' h h'
  let flipSign : A × Bool → A × Bool := fun a => (a.1, !a.2)
  let inv := r.reverse.map flipSign
  have turn (b c : List (A × Bool))
      (hw : ∃ u v, (u ++ v = r ∨ u ++ v = inv) ∧ b ++ e :: c = v ++ u) :
      r.IsRotated (e :: (c ++ b)) ∨ inv.IsRotated (e :: (c ++ b)) := by
    obtain ⟨u, v, huv, hb⟩ := hw
    have hrot : (u ++ v).IsRotated (e :: (c ++ b)) := by
      apply List.isRotated_append.trans
      rw [← hb]
      exact List.isRotated_append
    rcases huv with hr | hr
    · exact Or.inl (hr ▸ hrot)
    · exact Or.inr (hr ▸ hrot)
  have disj (x y : List (A × Bool)) (hx : r.IsRotated (e :: x))
      (hy : inv.IsRotated (e :: y)) : False := by
    have ht := hp e (hx.mem_iff.mpr (by simp))
    have hm : e ∈ r.reverse.map flipSign := hy.mem_iff.mpr (by simp)
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    rw [← he] at ht
    simp [flipSign, hp a (List.mem_reverse.mp ha)] at ht
  subst s
  subst s'
  rcases turn p q hs with hr | hr <;> rcases turn p' q' hs' with hr' | hr'
  · exact same_tail hn hr hr'
  · exact (disj _ _ hr hr').elim
  · exact (disj _ _ hr' hr).elim
  · have hi : Function.Injective flipSign := by
      apply Function.LeftInverse.injective (g := flipSign)
      intro a
      simp [flipSign]
    exact same_tail (List.Nodup.map hi (List.nodup_reverse.mpr hn)) hr hr'
