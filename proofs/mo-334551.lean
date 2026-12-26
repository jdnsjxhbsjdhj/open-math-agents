import OMAStatements.S_mo_334551

/-!
Source: https://mathoverflow.net/questions/334551
Credit: @Kay0k1

Syntactic cut admissibility and consistency for a finitary one-sided sequent calculus of classical propositional logic in negation normal form: a cut on any formula can be removed from cut-free derivations (by induction on the cut formula with inversion, no infinitary rule, no semantics), and the empty sequent is underivable. This is the propositional skeleton of the Gentzen argument only; quantifiers, induction rules and the ordinal assignment up to epsilon zero needed for arithmetic are not formalized.
-/

open OMA.S_mo_334551 in
theorem OMA.solution : type_of% @OMA.S_mo_334551.main := by
  have mono : ∀ Δ, D Δ → ∀ Γ, Δ ⊆ Γ → D Γ := by
    intro Δ h
    induction h with
    | init Δ p h1 h2 => intro Γ hs; exact D.init Γ p (hs h1) (hs h2)
    | conj Δ A B hm _ _ ihA ihB =>
      intro Γ hs
      exact D.conj Γ A B (hs hm) (ihA _ (List.cons_subset_cons A hs))
        (ihB _ (List.cons_subset_cons B hs))
    | disj Δ A B hm _ ih =>
      intro Γ hs
      exact D.disj Γ A B (hs hm)
        (ih _ (List.cons_subset_cons A (List.cons_subset_cons B hs)))
  have sw : ∀ (X A : F) (Δ Γ : List F), Δ ⊆ X :: Γ → A :: Δ ⊆ X :: A :: Γ := by
    intro X A Δ Γ hs x hx
    rcases List.mem_cons.1 hx with h | h
    · simp [h]
    · have := hs h
      simp only [List.mem_cons] at this ⊢
      tauto
  have invConj : ∀ Δ, D Δ → ∀ A B Γ, Δ ⊆ F.conj A B :: Γ → D (A :: Γ) ∧ D (B :: Γ) := by
    intro Δ h
    induction h with
    | init Δ p h1 h2 =>
      intro A B Γ hs
      have m1 : F.atom p ∈ Γ := by simpa using hs h1
      have m2 : F.natom p ∈ Γ := by simpa using hs h2
      exact ⟨D.init _ p (List.mem_cons_of_mem _ m1) (List.mem_cons_of_mem _ m2),
        D.init _ p (List.mem_cons_of_mem _ m1) (List.mem_cons_of_mem _ m2)⟩
    | conj Δ C E hm _ _ ihC ihE =>
      intro A B Γ hs
      obtain ⟨c1, c2⟩ := ihC A B (C :: Γ) (sw _ _ _ _ hs)
      obtain ⟨e1, e2⟩ := ihE A B (E :: Γ) (sw _ _ _ _ hs)
      rcases List.mem_cons.1 (hs hm) with heq | hin
      · injection heq with hA hB
        subst hA; subst hB
        exact ⟨mono _ c1 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto),
          mono _ e2 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)⟩
      · exact ⟨D.conj _ C E (List.mem_cons_of_mem _ hin)
            (mono _ c1 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto))
            (mono _ e1 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)),
          D.conj _ C E (List.mem_cons_of_mem _ hin)
            (mono _ c2 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto))
            (mono _ e2 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto))⟩
    | disj Δ C E hm _ ih =>
      intro A B Γ hs
      have hin : F.disj C E ∈ Γ := by simpa using hs hm
      obtain ⟨c1, c2⟩ := ih A B (C :: E :: Γ) (sw _ _ _ _ (sw _ _ _ _ hs))
      exact ⟨D.disj _ C E (List.mem_cons_of_mem _ hin)
          (mono _ c1 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)),
        D.disj _ C E (List.mem_cons_of_mem _ hin)
          (mono _ c2 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto))⟩
  have invDisj : ∀ Δ, D Δ → ∀ A B Γ, Δ ⊆ F.disj A B :: Γ → D (A :: B :: Γ) := by
    intro Δ h
    induction h with
    | init Δ p h1 h2 =>
      intro A B Γ hs
      have m1 : F.atom p ∈ Γ := by simpa using hs h1
      have m2 : F.natom p ∈ Γ := by simpa using hs h2
      exact D.init _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2))
    | conj Δ C E hm _ _ ihC ihE =>
      intro A B Γ hs
      have hin : F.conj C E ∈ Γ := by simpa using hs hm
      have c := ihC A B (C :: Γ) (sw _ _ _ _ hs)
      have e := ihE A B (E :: Γ) (sw _ _ _ _ hs)
      exact D.conj _ C E (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hin))
        (mono _ c _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto))
        (mono _ e _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto))
    | disj Δ C E hm _ ih =>
      intro A B Γ hs
      have c := ih A B (C :: E :: Γ) (sw _ _ _ _ (sw _ _ _ _ hs))
      rcases List.mem_cons.1 (hs hm) with heq | hin
      · injection heq with hA hB
        subst hA; subst hB
        exact mono _ c _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)
      · exact D.disj _ C E (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hin))
          (mono _ c _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto))
  have atomCut : ∀ Δ, D Δ → ∀ p Γ, Δ ⊆ F.atom p :: Γ → D (F.natom p :: Γ) → D Γ := by
    intro Δ h
    induction h with
    | init Δ r h1 h2 =>
      intro p Γ hs d2
      have m2 : F.natom r ∈ Γ := by simpa using hs h2
      rcases List.mem_cons.1 (hs h1) with heq | hin
      · injection heq with hr
        subst hr
        exact mono _ d2 _ (by
          intro x hx
          rcases List.mem_cons.1 hx with h | h
          · rw [h]; exact m2
          · exact h)
      · exact D.init Γ r hin m2
    | conj Δ C E hm _ _ ihC ihE =>
      intro p Γ hs d2
      have hin : F.conj C E ∈ Γ := by simpa using hs hm
      exact D.conj Γ C E hin
        (ihC p (C :: Γ) (sw _ _ _ _ hs)
          (mono _ d2 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)))
        (ihE p (E :: Γ) (sw _ _ _ _ hs)
          (mono _ d2 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)))
    | disj Δ C E hm _ ih =>
      intro p Γ hs d2
      have hin : F.disj C E ∈ Γ := by simpa using hs hm
      exact D.disj Γ C E hin
        (ih p (C :: E :: Γ) (sw _ _ _ _ (sw _ _ _ _ hs))
          (mono _ d2 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)))
  have natomCut : ∀ Δ, D Δ → ∀ p Γ, Δ ⊆ F.natom p :: Γ → D (F.atom p :: Γ) → D Γ := by
    intro Δ h
    induction h with
    | init Δ r h1 h2 =>
      intro p Γ hs d2
      have m1 : F.atom r ∈ Γ := by simpa using hs h1
      rcases List.mem_cons.1 (hs h2) with heq | hin
      · injection heq with hr
        subst hr
        exact mono _ d2 _ (by
          intro x hx
          rcases List.mem_cons.1 hx with h | h
          · rw [h]; exact m1
          · exact h)
      · exact D.init Γ r m1 hin
    | conj Δ C E hm _ _ ihC ihE =>
      intro p Γ hs d2
      have hin : F.conj C E ∈ Γ := by simpa using hs hm
      exact D.conj Γ C E hin
        (ihC p (C :: Γ) (sw _ _ _ _ hs)
          (mono _ d2 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)))
        (ihE p (E :: Γ) (sw _ _ _ _ hs)
          (mono _ d2 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)))
    | disj Δ C E hm _ ih =>
      intro p Γ hs d2
      have hin : F.disj C E ∈ Γ := by simpa using hs hm
      exact D.disj Γ C E hin
        (ih p (C :: E :: Γ) (sw _ _ _ _ (sw _ _ _ _ hs))
          (mono _ d2 _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)))
  have cut : ∀ (A : F) (Γ : List F), D (A :: Γ) → D (neg A :: Γ) → D Γ := by
    intro A
    induction A with
    | atom p =>
      intro Γ d1 d2
      have d2' : D (F.natom p :: Γ) := d2
      exact atomCut _ d1 p Γ (List.Subset.refl _) d2'
    | natom p =>
      intro Γ d1 d2
      have d2' : D (F.atom p :: Γ) := d2
      exact natomCut _ d1 p Γ (List.Subset.refl _) d2'
    | conj A B ihA ihB =>
      intro Γ d1 d2
      have d2' : D (F.disj (neg A) (neg B) :: Γ) := d2
      obtain ⟨a, b⟩ := invConj _ d1 A B Γ (List.Subset.refl _)
      have c : D (neg A :: neg B :: Γ) := invDisj _ d2' (neg A) (neg B) Γ (List.Subset.refl _)
      have nb : D (neg B :: Γ) :=
        ihA (neg B :: Γ) (mono _ a _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)) c
      exact ihB Γ b nb
    | disj A B ihA ihB =>
      intro Γ d1 d2
      have d2' : D (F.conj (neg A) (neg B) :: Γ) := d2
      have c : D (A :: B :: Γ) := invDisj _ d1 A B Γ (List.Subset.refl _)
      obtain ⟨na, nb⟩ := invConj _ d2' (neg A) (neg B) Γ (List.Subset.refl _)
      have b : D (B :: Γ) :=
        ihA (B :: Γ) c (mono _ na _ (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto))
      exact ihB Γ b nb
  have ne : ∀ Δ, D Δ → Δ ≠ [] := by
    intro Δ h
    induction h with
    | init Δ p h1 _ => intro e; subst e; simp at h1
    | conj Δ A B hm _ _ _ _ => intro e; subst e; simp at hm
    | disj Δ A B hm _ _ => intro e; subst e; simp at hm
  exact ⟨cut, fun h => ne _ h rfl⟩
