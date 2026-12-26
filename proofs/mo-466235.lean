import OMAStatements.S_mo_466235

open OMA.S_mo_466235

section
variable {C : Type*} {Lines : Set (Finset C)}

lemma mem_free {M B : Set C} {a : C} : a ∈ Free M B ↔ a ∉ M ∧ a ∉ B := by
  simp [Free, not_or]

lemma free_insert {M B : Set C} (h : (Free M B).Infinite) (a : C) :
    (Free (insert a M) B).Infinite := by
  apply (h.diff (Set.finite_singleton a)).mono
  intro x hx
  simp only [Set.mem_diff, mem_free, Set.mem_singleton_iff, Set.mem_insert_iff] at hx ⊢
  tauto

lemma free_insert' {M B : Set C} (h : (Free M B).Infinite) (b : C) :
    (Free M (insert b B)).Infinite := by
  apply (h.diff (Set.finite_singleton b)).mono
  intro x hx
  simp only [Set.mem_diff, mem_free, Set.mem_singleton_iff, Set.mem_insert_iff] at hx ⊢
  tauto

lemma mono (n : ℕ) : ∀ M B M' B' : Set C, (Free M B).Infinite → (Free M' B').Infinite →
    M ⊆ M' → B' ⊆ B → WinIn Lines n M B → WinIn Lines n M' B' := by
  induction n with
  | zero => intro M B M' B' _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro M B M' B' hF hF' hM hB h
    obtain ⟨a, ha, h⟩ := h
    have key : ∃ a' ∈ Free M' B', insert a M ⊆ insert a' M' := by
      by_cases haM : a ∈ M'
      · obtain ⟨a', ha'⟩ := hF'.nonempty
        refine ⟨a', ha', Set.insert_subset (Set.mem_insert_of_mem _ haM) ?_⟩
        exact hM.trans (Set.subset_insert _ _)
      · refine ⟨a, mem_free.2 ⟨haM, fun h' => (mem_free.1 ha).2 (hB h')⟩, ?_⟩
        exact Set.insert_subset_insert hM
    obtain ⟨a', ha', hsub⟩ := key
    refine ⟨a', ha', ?_⟩
    rcases h with ⟨L, hL, hLs⟩ | h
    · exact Or.inl ⟨L, hL, hLs.trans hsub⟩
    refine Or.inr fun b hb => ?_
    rw [mem_free] at hb
    have hF1 := free_insert' (free_insert hF' a') b
    by_cases hbB : b ∈ B
    · obtain ⟨b0, hb0⟩ := (free_insert hF a).nonempty
      exact ih _ _ _ _ (free_insert' (free_insert hF a) b0) hF1 hsub
        (Set.insert_subset (Set.mem_insert_of_mem _ hbB) (hB.trans (Set.subset_insert _ _))) (h b0 hb0)
    · have hb' : b ∈ Free (insert a M) B := mem_free.2 ⟨fun h' => hb.1 (hsub h'), hbB⟩
      exact ih _ _ _ _ (free_insert' (free_insert hF a) b) hF1 hsub
        (Set.insert_subset_insert hB) (h b hb')

lemma step_n (n : ℕ) : ∀ M B : Set C, WinIn Lines n M B → WinIn Lines (n + 1) M B := by
  induction n with
  | zero => intro M B h; exact h.elim
  | succ n ih =>
    rintro M B ⟨a, ha, h⟩
    exact ⟨a, ha, h.imp id fun h b hb => ih _ _ (h b hb)⟩

lemma mono_n {n m : ℕ} (h : n ≤ m) (M B : Set C) (hw : WinIn Lines n M B) : WinIn Lines m M B := by
  induction h with
  | refl => exact hw
  | step _ ih => exact step_n _ _ _ ih

lemma support (n : ℕ) : ∀ M B : Set C, (Free M B).Infinite → WinIn Lines n M B →
    ∃ S : Finset C, ∀ M' B' : Set C, M ∩ S ⊆ M' → B' ∩ S ⊆ B → (Free M' B').Infinite →
      WinIn Lines n M' B' := by
  classical
  induction n with
  | zero => intro M B _ h; exact h.elim
  | succ n ih =>
    intro M B hF h
    obtain ⟨a, ha, h⟩ := h
    have pick : ∀ (S : Finset C) (M' B' : Set C), a ∈ S → M ∩ S ⊆ M' → B' ∩ S ⊆ B →
        (Free M' B').Infinite → ∃ a' ∈ Free M' B', a ∈ insert a' M' := by
      intro S M' B' haS _ hB hF'
      by_cases haM : a ∈ M'
      · obtain ⟨a', ha'⟩ := hF'.nonempty
        exact ⟨a', ha', Set.mem_insert_of_mem _ haM⟩
      · exact ⟨a, mem_free.2 ⟨haM, fun h' => (mem_free.1 ha).2 (hB ⟨h', haS⟩)⟩, Set.mem_insert _ _⟩
    rcases h with ⟨L, hL, hLs⟩ | h
    · refine ⟨insert a L, fun M' B' hM hB hF' => ?_⟩
      obtain ⟨a', ha', haa⟩ := pick _ M' B' (Finset.mem_insert_self _ _) hM hB hF'
      refine ⟨a', ha', Or.inl ⟨L, hL, fun x hx => ?_⟩⟩
      rcases Set.mem_insert_iff.1 (hLs hx) with rfl | hxM
      · exact haa
      · exact Set.mem_insert_of_mem _ (hM ⟨hxM, Finset.mem_insert_of_mem hx⟩)
    have hQ := free_insert hF a
    obtain ⟨b0, hb0⟩ := hQ.nonempty
    have hQw : WinIn Lines n (insert a M) B :=
      mono n _ _ _ _ (free_insert' hQ b0) hQ subset_rfl (Set.subset_insert _ _) (h b0 hb0)
    obtain ⟨S0, hS0⟩ := ih _ _ hQ hQw
    have hb : ∀ b, ∃ S : Finset C, b ∈ Free (insert a M) B →
        ∀ M' B' : Set C, insert a M ∩ S ⊆ M' → B' ∩ S ⊆ insert b B → (Free M' B').Infinite →
          WinIn Lines n M' B' := by
      intro b
      by_cases hb : b ∈ Free (insert a M) B
      · obtain ⟨S, hS⟩ := ih _ _ (free_insert' hQ b) (h b hb)
        exact ⟨S, fun _ => hS⟩
      · exact ⟨∅, fun h' => (hb h').elim⟩
    choose Sb hSb using hb
    refine ⟨insert a (S0 ∪ S0.biUnion Sb), fun M' B' hM hB hF' => ?_⟩
    obtain ⟨a', ha', haa⟩ := pick _ M' B' (Finset.mem_insert_self _ _) hM hB hF'
    refine ⟨a', ha', Or.inr fun b hbf => ?_⟩
    have hsub : ∀ S : Finset C, S ⊆ insert a (S0 ∪ S0.biUnion Sb) →
        insert a M ∩ (S : Set C) ⊆ insert a' M' := by
      rintro S hS x ⟨hx, hxS⟩
      rcases Set.mem_insert_iff.1 hx with rfl | hxM
      · exact haa
      · exact Set.mem_insert_of_mem _ (hM ⟨hxM, hS hxS⟩)
    have hF1 := free_insert' (free_insert hF' a') b
    have h0 : S0 ⊆ insert a (S0 ∪ S0.biUnion Sb) :=
      Finset.subset_union_left.trans (Finset.subset_insert _ _)
    by_cases hc : b ∈ S0 ∧ b ∈ Free (insert a M) B
    · have h1 : Sb b ⊆ insert a (S0 ∪ S0.biUnion Sb) :=
        ((Finset.subset_biUnion_of_mem Sb hc.1).trans Finset.subset_union_right).trans
          (Finset.subset_insert _ _)
      refine hSb b hc.2 _ _ (hsub _ h1) ?_ hF1
      rintro x ⟨hx, hxS⟩
      rcases Set.mem_insert_iff.1 hx with rfl | hxB
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hB ⟨hxB, h1 hxS⟩)
    · refine hS0 _ _ (hsub _ h0) ?_ hF1
      rintro x ⟨hx, hxS⟩
      rcases Set.mem_insert_iff.1 hx with rfl | hxB
      · have : x ∉ Free (insert a M) B := fun h' => hc ⟨hxS, h'⟩
        rw [mem_free, not_and_or, not_not, not_not] at this
        rcases this with h' | h'
        · refine ((mem_free.1 hbf).1 ?_).elim
          rcases Set.mem_insert_iff.1 h' with rfl | hxM
          · exact haa
          · exact Set.mem_insert_of_mem _ (hM ⟨hxM, h0 hxS⟩)
        · exact h'
      · exact hB ⟨hxB, h0 hxS⟩

lemma finite_value {M B : Set C} (h : Wins Lines M B) :
    (Free M B).Infinite → ∃ n, WinIn Lines n M B := by
  classical
  induction h with
  | now M B a ha h => intro _; exact ⟨1, a, ha, Or.inl h⟩
  | step M B a ha _ ih =>
    intro hF
    have hQ := free_insert hF a
    obtain ⟨b0, hb0⟩ := hQ.nonempty
    obtain ⟨n0, hn0⟩ := ih b0 hb0 (free_insert' hQ b0)
    have hQw : WinIn Lines n0 (insert a M) B :=
      mono n0 _ _ _ _ (free_insert' hQ b0) hQ subset_rfl (Set.subset_insert _ _) hn0
    obtain ⟨S0, hS0⟩ := support n0 _ _ hQ hQw
    have hb : ∀ b, ∃ n, b ∈ Free (insert a M) B → WinIn Lines n (insert a M) (insert b B) := by
      intro b
      by_cases hb : b ∈ Free (insert a M) B
      · obtain ⟨n, hn⟩ := ih b hb (free_insert' hQ b)
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h' => (hb h').elim⟩
    choose nb hnb using hb
    refine ⟨max n0 (S0.sup nb) + 1, a, ha, Or.inr fun b hbf => ?_⟩
    by_cases hbS : b ∈ S0
    · exact mono_n (le_trans (Finset.le_sup hbS) (le_max_right _ _)) _ _ (hnb b hbf)
    · refine mono_n (le_max_left _ _) _ _ (hS0 _ _ Set.inter_subset_left ?_ (free_insert' hQ b))
      rintro x ⟨hx, hxS⟩
      rcases Set.mem_insert_iff.1 hx with rfl | hxB
      · exact (hbS hxS).elim
      · exact hxB

lemma of_winIn (n : ℕ) : ∀ M B : Set C, WinIn Lines n M B → Wins Lines M B := by
  induction n with
  | zero => intro M B h; exact h.elim
  | succ n ih =>
    rintro M B ⟨a, ha, h | h⟩
    · exact Wins.now M B a ha h
    · exact Wins.step M B a ha fun b hb => ih _ _ (h b hb)

lemma iff_fin {M B : Set C} (hF : (Free M B).Infinite) :
    Wins Lines M B ↔ ∃ n, WinIn Lines n M B :=
  ⟨fun h => finite_value h hF, fun ⟨n, h⟩ => of_winIn n _ _ h⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_466235.main := by
  refine ⟨fun C Lines => ⟨fun M B hF => iff_fin hF, fun n M B hF h => support n M B hF h, ?_, ?_⟩, ?_⟩
  · intro M B hW a ha
    constructor
    · intro L hL hs
      exact hW (Wins.now M B a ha ⟨L, hL, hs⟩)
    · by_contra hc
      apply hW
      refine Wins.step M B a ha fun b hb => ?_
      by_contra h
      exact hc ⟨b, hb, h⟩
  · intro T _ _ _ M B hM hB hF hlose hwin
    obtain ⟨n, hn⟩ := (iff_fin hF).1 hwin
    obtain ⟨S, hS⟩ := support n _ _ hF hn
    have hfin : ∀ U : Finset C, (U : Set C) ⊆ ⋃ t, M t → ∃ t, (U : Set C) ⊆ M t := fun U hU =>
      Directed.exists_mem_subset_of_finset_subset_biUnion hM.directed_le hU
    classical
    obtain ⟨t, ht⟩ := hfin (S.filter (· ∈ ⋃ t, M t)) (by
      intro x hx
      exact (Finset.mem_filter.1 hx).2)
    refine hlose t ((iff_fin ?_).2 ⟨n, hS _ _ ?_ ?_ ?_⟩)
    all_goals try
      apply hF.mono
      intro x hx
      rw [mem_free] at hx ⊢
      exact ⟨fun h => hx.1 (Set.mem_iUnion_of_mem t h), fun h => hx.2 (Set.mem_iUnion_of_mem t h)⟩
    · rintro x ⟨hx, hxS⟩
      exact ht (Finset.mem_filter.2 ⟨hxS, hx⟩)
    · rintro x ⟨hx, _⟩
      exact Set.mem_iUnion_of_mem t hx
  · intro M B hM hB
    exact iff_fin ((hM.union hB).infinite_compl)
