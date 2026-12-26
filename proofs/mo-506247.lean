import OMAStatements.S_mo_506247

private lemma tr {X : Type} {s t : Set X} {f g h : X → ℕ} (hs : s ⊆ t)
    (h1 : {a ∈ s | f a ≠ g a}.Finite) (h2 : {a ∈ t | g a ≠ h a}.Finite) :
    {a ∈ s | f a ≠ h a}.Finite :=
  (h1.union h2).subset fun a ⟨ha, e⟩ => by
    by_cases c : f a = g a
    exacts [Or.inr ⟨hs ha, c ▸ e⟩, Or.inl ⟨ha, c⟩]

private lemma limit_step {X : Type} (S : Set X) (D : ℕ → Set X) (hD : Monotone D)
    (hS : ∀ a ∈ S, ∃ k, a ∈ D k) (G : ℕ → X → ℕ) (hi : ∀ k, Set.InjOn (G k) (D k))
    (hn : ∀ k, (G k '' D k)ᶜ.Infinite) (hc : ∀ k, {a ∈ D k | G k a ≠ G (k + 1) a}.Finite) :
    ∃ f : X → ℕ, Set.InjOn f S ∧ (f '' S)ᶜ.Infinite ∧ ∀ k, {a ∈ D k | G k a ≠ f a}.Finite := by
  classical
  let P : ℕ → (X → ℕ) × Finset ℕ → Prop := fun k p =>
    Set.InjOn p.1 (D k) ∧ {a ∈ D k | p.1 a ≠ G k a}.Finite ∧ (∀ a ∈ D k, p.1 a ∉ p.2) ∧
      p.2.card = k
  have hstep : ∀ k p, P k p → ∃ q, P (k + 1) q ∧ (∀ a ∈ D k, q.1 a = p.1 a) ∧ p.2 ⊆ q.2 := by
    intro k ⟨hk, R⟩ ⟨h_inj, h_fin, h_disj, h_card⟩
    let g1 := G (k + 1)
    have hDk : D k ⊆ D (k + 1) := hD k.le_succ
    have hE := tr subset_rfl h_fin (hc k)
    let V := hk '' D k ∪ R
    let F := hk '' {a ∈ D k | hk a ≠ g1 a} ∪ R
    have hF : F.Finite := (hE.image hk).union R.finite_toSet
    let U := (g1 '' D (k + 1))ᶜ \ F
    have hU : U.Infinite := (hn (k + 1)).sdiff hF
    let φ := Nat.nth (· ∈ U)
    have hφ : ∀ i, φ i ∈ U := fun i => Nat.nth_mem_of_infinite hU i
    have hφi := (Nat.nth_strictMono hU).injective
    have hkU : ∀ a ∈ D k, hk a ∉ U := fun a ha h => by
      by_cases e : hk a = g1 a
      exacts [h.1 ⟨a, hDk ha, e.symm⟩, h.2 (Or.inl ⟨a, ⟨ha, e⟩, rfl⟩)]
    have hB : {a ∈ D (k + 1) | a ∉ D k ∧ g1 a ∈ V}.Finite := by
      refine Set.Finite.of_finite_image (hF.subset ?_) ((hi _).mono fun a h => h.1)
      rintro _ ⟨a, ⟨ha, hak, ⟨b, hb, e⟩ | h⟩, rfl⟩
      · by_cases c : hk b = g1 b
        · exact (hak (hi _ ha (hDk hb) (e.symm.trans c) ▸ hb)).elim
        · exact Or.inl ⟨b, ⟨hb, c⟩, e⟩
      · exact Or.inr h
    let h1 : X → ℕ := fun a => if a ∈ D k then hk a else if g1 a ∈ V then φ (g1 a + 1) else g1 a
    refine ⟨(h1, insert (φ 0) R), ⟨fun a ha b hb e => ?_, (hE.union hB).subset fun a ⟨ha, e⟩ => ?_,
      fun a ha => ?_, ?_⟩, fun a ha => if_pos ha, Finset.subset_insert _ _⟩
    · simp only [h1] at e
      split_ifs at e <;> first
        | exact h_inj ‹_› ‹_› e
        | exact hi _ ha hb e
        | exact hi _ ha hb (Nat.succ_injective (hφi e))
        | exact (hkU a ‹_› (e ▸ hφ _)).elim
        | exact (hkU b ‹_› (e ▸ hφ _)).elim
        | exact (‹g1 b ∉ V› (Or.inl ⟨a, ‹_›, e⟩)).elim
        | exact (‹g1 a ∉ V› (Or.inl ⟨b, ‹_›, e.symm⟩)).elim
        | exact ((hφ _).1 ⟨b, hb, e.symm⟩).elim
        | exact ((hφ _).1 ⟨a, ha, e⟩).elim
    · simp only [h1] at e
      split_ifs at e <;> first
        | exact (e rfl).elim
        | exact Or.inl ⟨‹_›, e⟩
        | exact Or.inr ⟨ha, ‹_›, ‹_›⟩
    · simp only [h1]
      split_ifs with A C
      · exact fun h => (Finset.mem_insert.1 h).elim (fun e => hkU a A (e ▸ hφ 0)) (h_disj a A)
      · exact fun h => (Finset.mem_insert.1 h).elim (fun e => Nat.succ_ne_zero _ (hφi e))
          fun h => (hφ _).2 (Or.inr h)
      · exact fun h => (Finset.mem_insert.1 h).elim (fun e => (hφ 0).1 ⟨a, ha, e⟩)
          fun h => C (Or.inr h)
    · rw [Finset.card_insert_of_notMem (fun h => (hφ 0).2 (Or.inr h) : φ 0 ∉ R), h_card]
  have h0 : P 0 (G 0, ∅) := ⟨hi 0, by simp, by simp, rfl⟩
  choose! st hs using hstep
  let b : ℕ → (X → ℕ) × Finset ℕ := fun k => Nat.rec (G 0, ∅) st k
  have hb : ∀ k, P k (b k) := fun k => Nat.rec h0 (fun k h => (hs k _ h).1) k
  have hR : Monotone fun k => (b k).2 := monotone_nat_of_le_succ fun k => (hs k _ (hb k)).2.2
  have hext : ∀ j k, j ≤ k → ∀ a ∈ D j, (b k).1 a = (b j).1 a := fun j k h => by
    induction h with
    | refl => simp
    | @step m h ih => exact fun a ha => ((hs m _ (hb m)).2.1 a (hD h ha)).trans (ih a ha)
  let f : X → ℕ := fun a => if h : ∃ k, a ∈ D k then (b h.choose).1 a else 0
  have hf : ∀ k, ∀ a ∈ D k, f a = (b k).1 a := fun k a ha => by
    have h : ∃ k, a ∈ D k := ⟨k, ha⟩
    simp only [f, dif_pos h]
    rcases le_total h.choose k with c | c
    exacts [(hext _ _ c a h.choose_spec).symm, hext _ _ c a ha]
  refine ⟨f, fun a ha c hc e => ?_, fun hfin => ?_, fun k => (hb k).2.1.subset fun a ⟨ha, e⟩ =>
    ⟨ha, fun h => e (h.symm.trans (hf k a ha).symm)⟩⟩
  · obtain ⟨i, hi'⟩ := hS a ha
    obtain ⟨j, hj⟩ := hS c hc
    have h1 := hD (le_max_left i j) hi'
    have h2 := hD (le_max_right i j) hj
    exact (hb _).1 h1 h2 ((hf _ a h1).symm.trans (e.trans (hf _ c h2)))
  · have hd : ∀ k, k ≤ (f '' S)ᶜ.ncard := fun k => by
      have : ((b k).2 : Set ℕ) ⊆ (f '' S)ᶜ := fun n hn ⟨a, ha, e⟩ => by
        obtain ⟨j, hj⟩ := hS a ha
        have h1 := hD (le_max_left j k) hj
        exact (hb _).2.2.1 a h1 (e.symm.trans (hf _ a h1) ▸ hR (le_max_right j k) hn)
      simpa [(hb k).2.2.2] using Set.ncard_le_ncard this hfin
    exact Nat.not_succ_le_self _ (hd _)

theorem OMA.solution : type_of% @OMA.S_mo_506247.main := by
  intro X _ _ hc
  classical
  by_cases hX : Countable X
  · obtain ⟨g, hg⟩ := exists_injective_nat X
    exact ⟨fun _ => g, fun _ => hg.injOn, by simp⟩
  let Q := fun (x : X) (ih : ∀ y < x, X → ℕ) (f : X → ℕ) =>
    Set.InjOn f (Set.Iic x) ∧ (f '' Set.Iic x)ᶜ.Infinite ∧
      ∀ y h, {a ∈ Set.Iic y | ih y h a ≠ f a}.Finite
  let g : X → X → ℕ := WellFoundedLT.fix fun x ih => Classical.epsilon (Q x ih)
  have hg : ∀ x, Q x (fun y _ => g y) (g x) := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
    rw [show g x = _ from WellFoundedLT.fix_eq _ x]
    refine Classical.epsilon_spec (p := Q x _) ?_
    have hco : ∀ y z, y ≤ z → z < x → {a ∈ Set.Iic y | g y a ≠ g z a}.Finite := fun y z h hz => by
      rcases h.lt_or_eq with h | rfl
      exacts [(ih z hz).2.2 y h, by simp]
    obtain ⟨f, h1, h2, h3⟩ : ∃ f : X → ℕ, Set.InjOn f (Set.Iio x) ∧ (f '' Set.Iio x)ᶜ.Infinite ∧
        ∀ y < x, {a ∈ Set.Iic y | g y a ≠ f a}.Finite := by
      rcases (Set.Iio x).eq_empty_or_nonempty with h | h
      · exact ⟨fun _ => 0, by simp [h], by simpa [h] using Set.infinite_univ,
          fun y hy => (Set.notMem_empty y (h ▸ hy)).elim⟩
      obtain ⟨e, he⟩ := (hc x).exists_eq_range h
      have he' : ∀ k, e k < x := fun k => he.symm.subset (Set.mem_range_self k)
      let u : ℕ → X := Nat.rec (e 0) fun k v => max v (e (k + 1))
      have hu : ∀ k, u k < x := fun k => Nat.rec (he' 0) (fun k h => max_lt h (he' _)) k
      have hu' : Monotone u := monotone_nat_of_le_succ fun k => le_max_left _ _
      have hS : ∀ y ∈ Set.Iio x, ∃ k, y ≤ u k := fun y hy => by
        obtain ⟨k, rfl⟩ := he.subset hy
        exact ⟨k, Nat.casesOn k le_rfl fun _ => le_max_right _ _⟩
      obtain ⟨f, h1, h2, h3⟩ := limit_step (Set.Iio x) (fun k => Set.Iic (u k))
        (fun _ _ h => Set.Iic_subset_Iic.2 (hu' h)) hS (fun k => g (u k)) (fun k => (ih _ (hu k)).1)
        (fun k => (ih _ (hu k)).2.1) (fun k => hco _ _ (hu' k.le_succ) (hu (k + 1)))
      exact ⟨f, h1, h2, fun y hy => let ⟨k, hk⟩ := hS y hy
        tr (Set.Iic_subset_Iic.2 hk) (hco y _ hk (hu k)) (h3 k)⟩
    obtain ⟨n, hn⟩ := h2.nonempty
    refine ⟨fun a => if a < x then f a else n, fun a ha b hb e => ?_,
      (h2.sdiff (Set.finite_singleton n)).mono ?_,
      fun y hy => (h3 y hy).subset fun a ⟨ha, e⟩ =>
        ⟨ha, fun h' => e (h'.trans (if_pos (lt_of_le_of_lt ha hy)).symm)⟩⟩
    · by_cases h : a < x <;> by_cases h' : b < x
      · exact h1 h h' ((if_pos h).symm.trans (e.trans (if_pos h')))
      · exact (hn ⟨a, h, (if_pos h).symm.trans (e.trans (if_neg h'))⟩).elim
      · exact (hn ⟨b, h', (if_pos h').symm.trans (e.symm.trans (if_neg h))⟩).elim
      · exact (le_antisymm ha (not_lt.1 h)).trans (le_antisymm hb (not_lt.1 h')).symm
    · rintro m ⟨hm, hmn⟩ ⟨a, _, e⟩
      by_cases h : a < x
      exacts [hm ⟨a, h, (if_pos h).symm.trans e⟩, hmn ((if_neg h).symm.trans e).symm]
  have hb : ∀ s : Set X, s.Countable → ∃ b, ∀ a ∈ s, a ≤ b := fun s hs => by
    by_contra! H
    exact hX (Set.countable_univ_iff.1 ((hs.biUnion fun a _ => hc a).mono fun y _ =>
      let ⟨a, h, h'⟩ := H y
      Set.mem_biUnion h h'))
  choose B hB using hb
  refine ⟨fun s => g (B s.1 s.2), fun s => (hg _).1.mono (hB s.1 s.2), fun s t => ?_⟩
  rcases lt_trichotomy (B s.1 s.2) (B t.1 t.2) with h | h | h
  · exact ((hg _).2.2 _ h).subset fun a ⟨⟨ha, _⟩, e⟩ => ⟨hB _ _ a ha, e⟩
  · simp [h]
  · exact ((hg _).2.2 _ h).subset fun a ⟨⟨_, ha⟩, e⟩ => ⟨hB _ _ a ha, Ne.symm e⟩
