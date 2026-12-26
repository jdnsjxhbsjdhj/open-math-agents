import OMAStatements.S_mo_225349

open OMA.S_mo_225349

theorem OMA.solution : type_of% @OMA.S_mo_225349.main := by
  intro L
  have pos : ∀ (K : Kripke L) (p : Fm L), Pos p → ∀ w e, (Force K w e p ↔ Sat (K.str w) e p) := by
    intro K p hp
    induction hp with
    | rel r a => intro w e; exact Iff.rfl
    | eq s t => intro w e; exact Iff.rfl
    | fls => intro w e; exact Iff.rfl
    | and _ _ a b => intro w e; exact and_congr (a w e) (b w e)
    | or _ _ a b => intro w e; exact or_congr (a w e) (b w e)
    | ex _ a => intro w e; exact exists_congr fun d => a w _
  have geo : ∀ (K : Kripke L) (s : Fm L), Geo s → ∀ w e, Force K w e s → Sat (K.str w) e s := by
    intro K s hs
    induction hs with
    | pos hp => intro w e h; exact (pos K _ hp w e).1 h
    | imp hp hq =>
      intro w e h a
      have e0 : (fun n => K.tr w w (K.refl w) (e n)) = e := funext fun n => K.tr_refl w (e n)
      have := h w (K.refl w)
      rw [e0] at this
      exact (pos K _ hq w e).1 (this ((pos K _ hp w e).2 a))
    | all _ ih =>
      intro w e h d
      have e0 : (fun n => K.tr w w (K.refl w) (e n)) = e := funext fun n => K.tr_refl w (e n)
      have := h w (K.refl w) d
      rw [e0] at this
      exact ih w _ this
  refine ⟨pos, geo, ?_, ?_⟩
  · intro G s hs h K hK w e
    exact geo K s hs w e (h K hK w e)
  · intro G s h D M hM e
    let K : Kripke L :=
      { W := Unit
        le := fun _ _ => True
        refl := fun _ => trivial
        trans := fun _ _ _ _ _ => trivial
        D := fun _ => D
        str := fun _ => M
        tr := fun _ _ _ d => d
        tr_refl := fun _ _ => rfl
        tr_trans := fun _ _ _ _ _ _ => rfl
        tr_fn := fun _ _ _ _ _ => rfl
        tr_rl := fun _ _ _ _ _ h => h }
    have key : ∀ (p : Fm L) (e : ℕ → D), Force K () e p ↔ Sat M e p := by
      intro p
      induction p with
      | rel r a => intro e; exact Iff.rfl
      | eq s t => intro e; exact Iff.rfl
      | fls => intro e; exact Iff.rfl
      | and p q a b => intro e; exact and_congr (a e) (b e)
      | or p q a b => intro e; exact or_congr (a e) (b e)
      | imp p q a b =>
        intro e
        constructor
        · intro h hp
          exact (b e).1 (h () trivial ((a e).2 hp))
        · intro h _ _ hp
          exact (b e).2 (h ((a e).1 hp))
      | all p a =>
        intro e
        constructor
        · intro h d
          exact (a _).1 (h () trivial d)
        · intro h _ _ d
          exact (a _).2 (h d)
      | ex p a => intro e; exact exists_congr fun d => a _
    exact h K (fun _ e g hg => (key g e).2 (hM e g hg)) () e
