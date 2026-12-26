import OMAStatements.S_mo_76657

open OMA.S_mo_76657

theorem OMA.solution : type_of% @OMA.S_mo_76657.main := fun n rank f =>
  ⟨fun ⟨B, h1, h2, h3, h4, h5⟩ => by
    have uniq t s r (hs : B t s = true) (hr : B t r = true) : s = r :=
      by_contra fun hne => (h2 t s r hne).elim (by simp [hs]) (by simp [hr])
    let g t := (h1 t).choose; have hg t : B t (g t) = true := (h1 t).choose_spec
    refine ⟨g, fun t s hs => uniq t _ _ (hg t) (h3 t s hs),
      fun k a b c d ha hb hc hd => by_contra fun hng => let ⟨i, hi⟩ := h4 k a b c d ha hb hc hd _ hng; by simp [hg] at hi,
      fun hr => let ⟨r1, r2, r3, t, s, hs, hB⟩ := h5 hr
        ⟨⟨fun a b c hab => by_contra fun hne => by have := r1 a b c _ hab hne; simp [hg] at this,
          fun a b c => by_contra fun hne => (r2 a b c _ _ hne).elim (by simp [hg]) (by simp [hg]),
          fun a b c => by_contra fun hne => (r3 a b c _ _ hne).elim (by simp [hg]) (by simp [hg])⟩,
         t, uniq t _ _ (hg t) hB ▸ hs⟩⟩,
  fun ⟨g, e1, e2, e3⟩ =>
    ⟨fun t s => decide (g t = s), fun t => ⟨g t, by simp⟩,
      fun t s r hsr => if h : g t = s then Or.inr (by simp [h, hsr]) else Or.inl (by simp [h]),
      fun t s hs => by simpa using e1 t s hs,
      fun k a b c d ha hb hc hd p hp => by_contra fun hall => by
        push_neg at hall; exact hp ((funext fun i => (by simpa using hall i : g _ = p i).symm) ▸ e2 k a b c d ha hb hc hd),
      fun hr => let ⟨⟨a1, a2, a3⟩, t, ht⟩ := e3 hr
        ⟨fun a b c s hab hs => by simp only [decide_eq_false_iff_not]; rintro rfl; exact hs (a1 a b c hab),
         fun a b c s r hsr => if h : g (a, b, c) = s then Or.inr (by simp only [decide_eq_false_iff_not]; rintro rfl; exact hsr (h ▸ a2 a b c)) else Or.inl (by simp [h]),
         fun a b c s r hsr => if h : g (a, b, c) = s then Or.inr (by simp only [decide_eq_false_iff_not]; rintro rfl; exact hsr (h ▸ a3 a b c)) else Or.inl (by simp [h]),
         t, g t, ht, by simp⟩⟩⟩
