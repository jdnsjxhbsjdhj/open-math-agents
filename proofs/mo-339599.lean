import OMAStatements.S_mo_339599

open OMA.S_mo_339599


theorem OMA.solution : type_of% @OMA.S_mo_339599.main := by
  have weak : ∀ n, ∀ c ∈ K n, ∀ i j k l : Fin (n + 1), i ≤ j → j ≤ k → k ≤ l →
      c j k l - c i k l + c i j l - c i j k = 0 := by
    intro n c hc i j k l h1 h2 h3
    have z := hc.1
    rcases h1.lt_or_eq with h1 | rfl
    · rcases h2.lt_or_eq with h2 | rfl
      · rcases h3.lt_or_eq with h3 | rfl
        · exact hc.2 i j k l h1 h2 h3
        · rw [z j k k (by simp), z i k k (by simp)]; ring
      · rw [z j j l (by simp), z i j j (by simp)]; ring
    · rw [z i i l (by simp), z i i k (by simp)]; ring
  have hpull : ∀ (m n : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)), ∀ c ∈ K n, pull θ c ∈ K m := by
    intro m n θ c hc
    refine ⟨fun i j k h => if_neg h, fun i j k l h1 h2 h3 => ?_⟩
    simp only [pull, if_pos (And.intro h2 h3), if_pos (And.intro (h1.trans h2) h3),
      if_pos (And.intro h1 (h2.trans h3)), if_pos (And.intro h1 h2)]
    exact weak n c hc _ _ _ _ (θ.monotone h1.le) (θ.monotone h2.le) (θ.monotone h3.le)
  have rank : ∀ n, Nonempty (K n ≃+ ({p : Fin n × Fin n // p.1 < p.2} → ℤ)) := by
    intro n
    let E : ({p : Fin n × Fin n // p.1 < p.2} → ℤ) → Fin (n + 1) → Fin (n + 1) → ℤ := fun f a b =>
      if h : a ≠ 0 ∧ a < b then
        f ⟨(a.pred h.1, b.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) h.2))),
          by
            have h1 : a.val ≠ 0 := fun e => h.1 (Fin.ext e)
            have h2 : a.val < b.val := h.2
            simp only [Fin.lt_def, Fin.val_pred]
            omega⟩
      else 0
    let inv : ({p : Fin n × Fin n // p.1 < p.2} → ℤ) → K n := fun f =>
      ⟨fun i j k => if i < j ∧ j < k then E f j k - E f i k + E f i j else 0,
        fun i j k h => if_neg h, fun i j k l h1 h2 h3 => by
          simp only [if_pos (And.intro h2 h3), if_pos (And.intro (h1.trans h2) h3),
            if_pos (And.intro h1 (h2.trans h3)), if_pos (And.intro h1 h2)]
          ring⟩
    let fw : K n → ({p : Fin n × Fin n // p.1 < p.2} → ℤ) := fun c p => c.1 0 p.1.1.succ p.1.2.succ
    have E0 : ∀ f b, E f 0 b = 0 := fun f b => dif_neg (by simp)
    have hE : ∀ (c : K n) (a b : Fin (n + 1)), a < b → E (fw c) a b = c.1 0 a b := by
      intro c a b hab
      by_cases ha : a = 0
      · subst ha
        rw [E0, c.2.1 0 0 b (by simp)]
      · simp only [E, dif_pos (And.intro ha hab), fw, Fin.succ_pred]
    refine ⟨{ toFun := fw, invFun := inv, left_inv := ?_, right_inv := ?_, map_add' := fun a b => rfl }⟩
    · intro c
      refine Subtype.ext ?_
      funext i j k
      change (if i < j ∧ j < k then E (fw c) j k - E (fw c) i k + E (fw c) i j else 0) = c.1 i j k
      split_ifs with h
      · rw [hE c j k h.2, hE c i k (h.1.trans h.2), hE c i j h.1]
        by_cases hi : i = 0
        · subst hi
          rw [c.2.1 0 0 k (by simp), c.2.1 0 0 j (by simp)]; ring
        · have := c.2.2 0 i j k (Fin.pos_iff_ne_zero.mpr hi) h.1 h.2
          omega
      · exact (c.2.1 i j k h).symm
    · intro f
      funext p
      have hp : p.1.1.succ < p.1.2.succ := Fin.succ_lt_succ_iff.mpr p.2
      change (if (0 : Fin (n + 1)) < p.1.1.succ ∧ p.1.1.succ < p.1.2.succ then
        E f p.1.1.succ p.1.2.succ - E f 0 p.1.2.succ + E f 0 p.1.1.succ else 0) = f p
      rw [if_pos ⟨Fin.succ_pos _, hp⟩, E0, E0, sub_zero, add_zero]
      simp only [E, dif_pos (And.intro (Fin.succ_ne_zero p.1.1) hp), Fin.pred_succ]
  refine ⟨hpull, ?_, ?_, rank, ?_, ?_, ?_⟩
  · intro n c hc
    funext i j k
    change (if i < j ∧ j < k then c i j k else 0) = c i j k
    split_ifs with h
    · rfl
    · exact (hc.1 i j k h).symm
  · intro l m n η θ c hc
    funext i j k
    change (if i < j ∧ j < k then c (θ (η i)) (θ (η j)) (θ (η k)) else 0) =
      (if i < j ∧ j < k then
        (if η i < η j ∧ η j < η k then c (θ (η i)) (θ (η j)) (θ (η k)) else 0) else 0)
    split_ifs with h h'
    · rfl
    · apply hc.1
      rintro ⟨x, y⟩
      apply h'
      exact ⟨lt_of_le_of_ne (η.monotone h.1.le) (fun e => by rw [e] at x; exact lt_irrefl _ x),
        lt_of_le_of_ne (η.monotone h.2.le) (fun e => by rw [e] at y; exact lt_irrefl _ y)⟩
    · rfl
  · intro m hm c hc hface
    funext a b d
    by_cases h : a < b ∧ b < d
    swap
    · exact hc.1 a b d h
    have hm2 : 2 ≤ m := by
      have h1 : a.val < b.val := h.1
      have h2 : b.val < d.val := h.2
      have := d.isLt
      omega
    have zero : ∀ j k : Fin (m + 2), j < k → c 0 j k = 0 := by
      intro j k hjk
      obtain ⟨i, hi0, hij, hik⟩ : ∃ i : Fin (m + 2), i ≠ 0 ∧ j ≠ i ∧ k ≠ i := by
        have : (({0, j, k} : Finset (Fin (m + 2))))ᶜ.Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
          have := Finset.card_le_three (a := (0 : Fin (m + 2))) (b := j) (c := k)
          omega
        obtain ⟨i, hi⟩ := this
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact ⟨i, hi.1, Ne.symm hi.2.1, Ne.symm hi.2.2⟩
      by_cases hj : j = 0
      · subst hj
        exact hc.1 0 0 k (by simp)
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hik
      have h0 : i.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero hi0
      have hjk' : j' < k' := Fin.succAbove_lt_succAbove_iff.mp hjk
      have hj' : (0 : Fin (m + 1)) < j' := by
        rw [Fin.pos_iff_ne_zero]
        rintro rfl
        exact hj h0
      have := congrFun (congrFun (congrFun (hface i hi0) 0) j') k'
      simp only [pull, if_pos (And.intro hj' hjk'), Pi.zero_apply] at this
      change c (i.succAbove 0) (i.succAbove j') (i.succAbove k') = 0 at this
      rwa [h0] at this
    change c a b d = 0
    by_cases ha : a = 0
    · subst ha
      exact zero b d h.2
    have := hc.2 0 a b d (Fin.pos_iff_ne_zero.mpr ha) h.1 h.2
    rw [zero b d h.2, zero a d (h.1.trans h.2), zero a b h.1] at this
    omega
  · intro c _ i
    funext a b d
    refine if_neg ?_
    rintro ⟨x, y⟩
    have x' : a.val < b.val := x
    have y' : b.val < d.val := y
    have := d.isLt
    omega
  · obtain ⟨e⟩ := rank 2
    let p0 : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
    have : Unique {p : Fin 2 × Fin 2 // p.1 < p.2} :=
      ⟨⟨p0⟩, fun ⟨⟨a, b⟩, h⟩ => by
        refine Subtype.ext ?_
        change (a, b) = (0, 1)
        revert h
        fin_cases a <;> fin_cases b <;> simp⟩
    exact ⟨e.trans
      { Equiv.funUnique {p : Fin 2 × Fin 2 // p.1 < p.2} ℤ with map_add' := fun _ _ => rfl }⟩
