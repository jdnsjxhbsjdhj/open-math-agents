import OMAStatements.S_mo_306421

open OMA.S_mo_306421

namespace OMA.P306421

open FirstOrder

variable {V : Type} {G : SimpleGraph V}

/-- two families with the same equalities and the same edges -/
def Same (G : SimpleGraph V) {ι : Type} (u w : ι → V) : Prop :=
  ∀ i j, (u i = u j ↔ w i = w j) ∧ (G.Adj (u i) (u j) ↔ G.Adj (w i) (w j))

theorem extend (hG : IsRandom G) {ι : Type} [Finite ι] {u w : ι → V} {x : V}
    (H1 : ∀ i j, w i = w j → u i = u j)
    (H2 : ∀ i j, u i = x → (u j = x → w j = w i) ∧ (G.Adj (u i) (u j) ↔ G.Adj (w i) (w j))) :
    ∃ y, ∀ i, (u i = x ↔ w i = y) ∧ (G.Adj (u i) x ↔ G.Adj (w i) y) := by
  classical
  haveI := Fintype.ofFinite ι
  by_cases h : ∃ i, u i = x
  · obtain ⟨i, hi⟩ := h
    refine ⟨w i, fun j => ⟨⟨fun hj => (H2 i j hi).1 hj, fun hj => (H1 _ _ hj).trans hi⟩, ?_⟩⟩
    have h2 := (H2 i j hi).2
    rw [G.adj_comm (u j) x, G.adj_comm (w j), ← h2, hi]
  · push Not at h
    obtain ⟨y, h1, h2, h3, h4⟩ := hG ((Finset.univ.filter fun i => G.Adj (u i) x).image w)
      ((Finset.univ.filter fun i => ¬ G.Adj (u i) x).image w) (by
        rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 hv'
        have h5 := (Finset.mem_filter.1 hi).2
        have h6 := (Finset.mem_filter.1 hj).2
        rw [H1 _ _ hij] at h6
        exact h6 h5)
    refine ⟨y, fun i => ?_⟩
    by_cases hi : G.Adj (u i) x
    · have h5 : w i ∈ (Finset.univ.filter fun i => G.Adj (u i) x).image w :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      exact ⟨⟨fun h6 => absurd h6 (h i), fun h6 => absurd (h6 ▸ h5) h1⟩, ⟨fun _ => h3 _ h5, fun _ => hi⟩⟩
    · have h5 : w i ∈ (Finset.univ.filter fun i => ¬ G.Adj (u i) x).image w :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      exact ⟨⟨fun h6 => absurd h6 (h i), fun h6 => absurd (h6 ▸ h5) h2⟩,
        ⟨fun h6 => absurd h6 hi, fun h6 => absurd h6 (h4 _ h5)⟩⟩

theorem snoc_index {α : Type} {l : ℕ} (t : α ⊕ Fin (l + 1)) :
    (∃ s : α ⊕ Fin l, ∀ (v : α → V) (xs : Fin l → V) (x : V),
      Sum.elim v (Fin.snoc xs x : Fin (l + 1) → V) t = Sum.elim v xs s) ∨
    ∀ (v : α → V) (xs : Fin l → V) (x : V), Sum.elim v (Fin.snoc xs x : Fin (l + 1) → V) t = x := by
  rcases t with a | i
  · exact Or.inl ⟨Sum.inl a, fun _ _ _ => rfl⟩
  · induction i using Fin.lastCases with
    | last => exact Or.inr fun v xs x => by simp
    | cast i => exact Or.inl ⟨Sum.inr i, fun v xs x => by simp⟩

theorem same_snoc (hG : IsRandom G) {α : Type} [Finite α] {l : ℕ} (v w : α → V) (xs ys : Fin l → V)
    (h : Same G (Sum.elim v xs) (Sum.elim w ys)) (x : V) :
    ∃ y, Same G (Sum.elim v (Fin.snoc xs x : Fin (l + 1) → V)) (Sum.elim w (Fin.snoc ys y : Fin (l + 1) → V)) := by
  obtain ⟨y, hy⟩ := extend hG (u := Sum.elim v xs) (w := Sum.elim w ys) (x := x)
    (fun i j hij => (h i j).1.2 hij)
    (fun i j hi => ⟨fun hj => (h j i).1.1 (hj.trans hi.symm), (h i j).2⟩)
  refine ⟨y, fun i j => ?_⟩
  rcases snoc_index (V := V) i with ⟨i', hi⟩ | hi <;> rcases snoc_index (V := V) j with ⟨j', hj⟩ | hj
  · rw [hi, hi, hj, hj]
    exact h i' j'
  · rw [hi, hi, hj, hj]
    exact hy i'
  · rw [hi, hi, hj, hj, eq_comm, G.adj_comm x, eq_comm (a := y), G.adj_comm y]
    exact hy j'
  · rw [hi, hi, hj, hj]
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => absurd h (G.irrefl), fun h => absurd h (G.irrefl)⟩⟩

theorem term_var {β : Type} (t : Language.graph.Term β) :
    ∃ i, ∀ v : β → V, @Language.Term.realize Language.graph V G.structure β v t = v i := by
  cases t with
  | var i => exact ⟨i, fun v => rfl⟩
  | func f ts => exact Empty.elim f

theorem same_realize (hG : IsRandom G) {α : Type} [Finite α] {l : ℕ} (φ : Language.graph.BoundedFormula α l) :
    ∀ (v w : α → V) (xs ys : Fin l → V), Same G (Sum.elim v xs) (Sum.elim w ys) →
      (@Language.BoundedFormula.Realize Language.graph V G.structure α l φ v xs ↔
        @Language.BoundedFormula.Realize Language.graph V G.structure α l φ w ys) := by
  letI := G.structure
  induction φ with
  | falsum => intro v w xs ys _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro v w xs ys h
    obtain ⟨i, hi⟩ := term_var (G := G) t₁
    obtain ⟨j, hj⟩ := term_var (G := G) t₂
    show (t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)) ↔
      (t₁.realize (Sum.elim w ys) = t₂.realize (Sum.elim w ys))
    rw [hi, hj, hi, hj]
    exact (h i j).1
  | rel R ts =>
    intro v w xs ys h
    cases R
    obtain ⟨i, hi⟩ := term_var (G := G) (ts 0)
    obtain ⟨j, hj⟩ := term_var (G := G) (ts 1)
    show G.Adj ((ts 0).realize (Sum.elim v xs)) ((ts 1).realize (Sum.elim v xs)) ↔
      G.Adj ((ts 0).realize (Sum.elim w ys)) ((ts 1).realize (Sum.elim w ys))
    rw [hi, hj, hi, hj]
    exact (h i j).2
  | imp f₁ f₂ ih₁ ih₂ =>
    intro v w xs ys h
    exact imp_congr (ih₁ v w xs ys h) (ih₂ v w xs ys h)
  | all f ih =>
    intro v w xs ys h
    constructor
    · intro hv y
      have h' : Same G (Sum.elim w ys) (Sum.elim v xs) := fun i j => ⟨(h i j).1.symm, (h i j).2.symm⟩
      obtain ⟨x, hx⟩ := same_snoc hG w v ys xs h' y
      exact (ih _ _ _ _ hx).2 (hv x)
    · intro hw x
      obtain ⟨y, hy⟩ := same_snoc hG v w xs ys h x
      exact (ih _ _ _ _ hy).2 (hw y)

theorem same_holds (hG : IsRandom G) {n m : ℕ} (φ : Language.graph.Formula (Fin n ⊕ Fin m))
    {c c' : Fin n → V} {b b' : Fin m → V} (h : Same G (Sum.elim c b) (Sum.elim c' b')) :
    Holds G φ c b → Holds G φ c' b' := by
  refine (same_realize hG φ _ _ _ _ ?_).1
  rintro (i | i) (j | j)
  · exact h i j
  · exact j.elim0
  · exact i.elim0
  · exact i.elim0

section node

open Filter

theorem ev_iff (P : ℕ → Prop) : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), (P j ↔ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), P i) := by
  by_cases h : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), P i
  · filter_upwards [h] with j hj
    exact ⟨fun _ => h, fun _ => hj⟩
  · have h1 := Ultrafilter.eventually_not.2 h
    filter_upwards [h1] with j hj
    exact ⟨fun h2 => absurd h2 hj, fun h2 => absurd h2 h⟩

/-- the data of a node: the constant coordinates, their values, and the common type -/
structure Good (G : SimpleGraph V) {m : ℕ} (f : ℕ → Fin m → V) (R : Fin m → Prop) (r : Fin m → V)
    (E D : Fin m → Fin m → Prop) (j : ℕ) : Prop where
  root : ∀ q, R q → f j q = r q
  eq : ∀ q q', f j q = f j q' ↔ E q q'
  adj : ∀ q q', G.Adj (f j q) (f j q') ↔ D q q'

theorem node (G : SimpleGraph V) {m : ℕ} (f : ℕ → Fin m → V) : ∃ R r E D, ∀ (Q : Finset V) (F : Finset ℕ),
    ∃ j, j ∉ F ∧ Good G f R r E D j ∧ ∀ q, ¬ R q → f j q ∉ Q := by
  classical
  let U : Filter ℕ := hyperfilter ℕ
  refine ⟨fun q => ∃ v, ∀ᶠ j in U, f j q = v, fun q => if h : ∃ v, ∀ᶠ j in U, f j q = v then h.choose else f 0 q,
    fun q q' => ∀ᶠ j in U, f j q = f j q', fun q q' => ∀ᶠ j in U, G.Adj (f j q) (f j q'), fun Q F => ?_⟩
  have h1 : ∀ᶠ j in U, j ∉ F := by
    have : ∀ᶠ j in cofinite, j ∉ F := F.finite_toSet.eventually_cofinite_notMem
    exact hyperfilter_le_cofinite this
  have h2 : ∀ᶠ j in U, ∀ q, (∃ v, ∀ᶠ j in U, f j q = v) →
      f j q = if h : ∃ v, ∀ᶠ j in U, f j q = v then h.choose else f 0 q := by
    rw [eventually_all]
    intro q
    by_cases h : ∃ v, ∀ᶠ j in U, f j q = v
    · filter_upwards [h.choose_spec] with j hj _
      rw [dif_pos h]
      exact hj
    · exact Eventually.of_forall fun j hj => absurd hj h
  have h3 : ∀ᶠ j in U, ∀ q q', (f j q = f j q' ↔ ∀ᶠ j in U, f j q = f j q') := by
    rw [eventually_all]
    intro q
    rw [eventually_all]
    intro q'
    exact ev_iff _
  have h4 : ∀ᶠ j in U, ∀ q q', (G.Adj (f j q) (f j q') ↔ ∀ᶠ j in U, G.Adj (f j q) (f j q')) := by
    rw [eventually_all]
    intro q
    rw [eventually_all]
    intro q'
    exact ev_iff _
  have h5 : ∀ᶠ j in U, ∀ q, (¬ ∃ v, ∀ᶠ j in U, f j q = v) → f j q ∉ Q := by
    rw [eventually_all]
    intro q
    by_cases h : ∃ v, ∀ᶠ j in U, f j q = v
    · exact Eventually.of_forall fun j hj => absurd h hj
    · have h6 : ∀ᶠ j in U, ∀ v ∈ Q, f j q ≠ v := by
        rw [eventually_all_finset]
        intro v _
        refine Ultrafilter.eventually_not.2 fun h7 => h ⟨v, h7⟩
      filter_upwards [h6] with j hj _ hj'
      exact hj _ hj' rfl
  obtain ⟨j, g1, g2, g3, g4, g5⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists
  exact ⟨j, g1, ⟨g2, g3, g4⟩, g5⟩

end node

section amalgam

variable {m : ℕ} {f : ℕ → Fin m → V} {R : Fin m → Prop} {r : Fin m → V} {E D : Fin m → Fin m → Prop}

theorem siblings (H : ∀ (Q : Finset V) (F : Finset ℕ), ∃ j, j ∉ F ∧ Good G f R r E D j ∧ ∀ q, ¬ R q → f j q ∉ Q)
    (k : ℕ) : ∃ F : Finset ℕ, F.card = k ∧ (∀ j ∈ F, Good G f R r E D j) ∧
      ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ q q', ¬ R q → f i q ≠ f j q' := by
  classical
  induction k with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨F, h1, h2, h3⟩ := ih
    obtain ⟨j, hj, hg, hq⟩ := H (F.biUnion fun i => Finset.univ.image (f i)) F
    have hQ : ∀ i ∈ F, ∀ q, f i q ∈ F.biUnion fun i => Finset.univ.image (f i) := fun i hi q =>
      Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have h4 : ∀ i ∈ F, ∀ q q', ¬ R q → f j q ≠ f i q' := fun i hi q q' hr h => hq q hr (h ▸ hQ i hi q')
    have h5 : ∀ i ∈ F, ∀ q q', ¬ R q → f i q ≠ f j q' := by
      intro i hi q q' hr h
      by_cases hr' : R q'
      · have e1 : f i q = f i q' := by rw [h, hg.root _ hr', (h2 i hi).root _ hr']
        have e2 : f j q = f j q' := (hg.eq q q').2 (((h2 i hi).eq q q').1 e1)
        exact h4 i hi q q hr (e2.trans h.symm)
      · exact h4 i hi q' q hr' h.symm
    refine ⟨insert j F, by rw [Finset.card_insert_of_notMem hj, h1], ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hg
      · exact h2 i hi
    · intro i hi i' hi' hne
      rcases Finset.mem_insert.1 hi with e1 | g1 <;> rcases Finset.mem_insert.1 hi' with e2 | g2
      · exact absurd (e1.trans e2.symm) hne
      · rw [e1]
        exact h4 i' g2
      · rw [e2]
        exact h5 i g1
      · exact h3 i g1 i' g2 hne

theorem amalgam (hG : IsRandom G) {n : ℕ} {F : Finset ℕ} (h2 : ∀ j ∈ F, Good G f R r E D j)
    (h3 : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ q q', ¬ R q → f i q ≠ f j q') {b : ℕ} (hb : Good G f R r E D b)
    (c : Fin n → V) (hc : ∀ l q, ¬ R q → c l ≠ f b q) :
    ∃ c' : Fin n → V, ∀ j ∈ F, Same G (Sum.elim c (f b)) (Sum.elim c' (f j)) := by
  classical
  have step : ∀ L : Finset (Fin n), ∃ c' : Fin n → V,
      (∀ l ∈ L, ∀ l' ∈ L, (c l = c l' ↔ c' l = c' l') ∧ (G.Adj (c l) (c l') ↔ G.Adj (c' l) (c' l'))) ∧
      (∀ l ∈ L, ∀ j ∈ F, ∀ q, (c l = f b q ↔ c' l = f j q) ∧ (G.Adj (c l) (f b q) ↔ G.Adj (c' l) (f j q))) := by
    intro L
    induction L using Finset.induction_on with
    | empty => exact ⟨c, by simp, by simp⟩
    | insert l₀ L hl ih =>
      obtain ⟨c', a1, a2⟩ := ih
      have hroot : ∀ q, f b q = c l₀ → R q := fun q hq => by
        by_contra hr
        exact hc l₀ q hr hq.symm
      obtain ⟨y, hy⟩ := extend hG (ι := {l // l ∈ L} ⊕ (Fin m × {j // j ∈ F}))
        (u := Sum.elim (fun l => c l.1) (fun p => f b p.1)) (w := Sum.elim (fun l => c' l.1) (fun p => f p.2.1 p.1))
        (x := c l₀) (by
          rintro (⟨l, hl⟩ | ⟨q, i, hi⟩) (⟨l', hl'⟩ | ⟨q', j, hj⟩) h
          · exact (a1 l hl l' hl').1.2 h
          · exact (a2 l hl j hj q').1.2 h
          · exact ((a2 l' hl' i hi q).1.2 h.symm).symm
          · change f i q = f j q' at h
            show f b q = f b q'
            by_cases hij : i = j
            · subst hij
              exact (hb.eq q q').2 (((h2 i hi).eq q q').1 h)
            · have r1 : R q := by
                by_contra hr
                exact h3 i hi j hj hij q q' hr h
              have r2 : R q' := by
                by_contra hr
                exact h3 j hj i hi (Ne.symm hij) q' q hr h.symm
              rw [hb.root _ r1, hb.root _ r2, ← (h2 i hi).root _ r1, ← (h2 j hj).root _ r2, h]) (by
          rintro (⟨l, hl⟩ | ⟨q, i, hi⟩) (⟨l', hl'⟩ | ⟨q', j, hj⟩) h
          · change c l = c l₀ at h
            exact ⟨fun h' => (a1 l' hl' l hl).1.1 (Eq.trans h' h.symm), (a1 l hl l' hl').2⟩
          · change c l = c l₀ at h
            exact ⟨fun h' => ((a2 l hl j hj q').1.1 (h.trans (Eq.symm h'))).symm, (a2 l hl j hj q').2⟩
          · change f b q = c l₀ at h
            refine ⟨fun h' => (a2 l' hl' i hi q).1.1 (Eq.trans h' h.symm), ?_⟩
            have h4 := (a2 l' hl' i hi q).2
            exact (G.adj_comm _ _).trans (h4.trans (G.adj_comm _ _))
          · change f b q = c l₀ at h
            have r1 := hroot q h
            have e1 : f i q = f j q := by rw [(h2 i hi).root _ r1, (h2 j hj).root _ r1]
            constructor
            · intro h'
              change f b q' = c l₀ at h'
              show f j q' = f i q
              rw [e1]
              exact ((h2 j hj).eq _ _).2 ((hb.eq _ _).1 (h'.trans h.symm))
            · show G.Adj (f b q) (f b q') ↔ G.Adj (f i q) (f j q')
              rw [e1]
              exact (hb.adj _ _).trans ((h2 j hj).adj _ _).symm)
      have hne : ∀ l ∈ L, Function.update c' l₀ y l = c' l := fun l h =>
        Function.update_of_ne (by rintro rfl; exact hl h) _ _
      have hyL : ∀ l ∈ L, (c l = c l₀ ↔ c' l = y) ∧ (G.Adj (c l) (c l₀) ↔ G.Adj (c' l) y) :=
        fun l h => hy (Sum.inl ⟨l, h⟩)
      have hyF : ∀ j ∈ F, ∀ q, (f b q = c l₀ ↔ f j q = y) ∧ (G.Adj (f b q) (c l₀) ↔ G.Adj (f j q) y) :=
        fun j h q => hy (Sum.inr (q, ⟨j, h⟩))
      refine ⟨Function.update c' l₀ y, ?_, ?_⟩
      · intro l h l' h'
        rcases Finset.mem_insert.1 h with e1 | g1 <;> rcases Finset.mem_insert.1 h' with e2 | g2
        · rw [e1, e2]
          exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => absurd h G.irrefl, fun h => absurd h G.irrefl⟩⟩
        · rw [e1, Function.update_self, hne _ g2, eq_comm, G.adj_comm (c l₀), eq_comm (a := y), G.adj_comm y]
          exact hyL _ g2
        · rw [e2, Function.update_self, hne _ g1]
          exact hyL _ g1
        · rw [hne _ g1, hne _ g2]
          exact a1 l g1 l' g2
      · intro l h j hj q
        rcases Finset.mem_insert.1 h with e1 | g1
        · rw [e1, Function.update_self, eq_comm, G.adj_comm (c l₀), eq_comm (a := y), G.adj_comm y]
          exact hyF j hj q
        · rw [hne _ g1]
          exact a2 l g1 j hj q
  obtain ⟨c', a1, a2⟩ := step Finset.univ
  refine ⟨c', fun j hj => ?_⟩
  rintro (l | q) (l' | q')
  · exact a1 l (Finset.mem_univ _) l' (Finset.mem_univ _)
  · exact a2 l (Finset.mem_univ _) j hj q'
  · have h4 := a2 l' (Finset.mem_univ _) j hj q
    exact ⟨eq_comm.trans (h4.1.trans eq_comm), (G.adj_comm _ _).trans (h4.2.trans (G.adj_comm _ _))⟩
  · exact ⟨(hb.eq q q').trans ((h2 j hj).eq q q').symm, (hb.adj q q').trans ((h2 j hj).adj q q').symm⟩

end amalgam

theorem no_tree (hG : IsRandom G) {n m : ℕ} (φ : Language.graph.Formula (Fin n ⊕ Fin m)) :
    ¬ TreeProperty (Holds G φ) := by
  classical
  rintro ⟨k, a, hk, hp⟩
  choose R r E D H using fun s : List ℕ => node G fun j => a (s ++ [j])
  choose pick hpick using fun (s : List ℕ) (Q : Finset V) => H s Q ∅
  let st : ℕ → List ℕ × Finset V := fun i => Nat.rec ([], ∅)
    (fun _ p => (p.1 ++ [pick p.1 p.2], p.2 ∪ Finset.univ.image (a (p.1 ++ [pick p.1 p.2])))) i
  let g : ℕ → ℕ := fun i => pick (st i).1 (st i).2
  have s1 : ∀ i, (st (i + 1)).1 = (st i).1 ++ [g i] := fun i => rfl
  have s2 : ∀ i, (st (i + 1)).2 = (st i).2 ∪ Finset.univ.image (a (st (i + 1)).1) := fun i => rfl
  have s3 : ∀ i, (List.range i).map g = (st i).1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [List.range_succ, List.map_append, ih, s1]; rfl
  have s4 : Monotone fun i => (st i).2 := monotone_nat_of_le_succ fun i => by
    show (st i).2 ⊆ (st (i + 1)).2
    rw [s2]
    exact Finset.subset_union_left
  obtain ⟨c, hc⟩ := hp g (n + 1)
  have key : ∀ i < n + 1, ∃ l q, ¬ R (st i).1 q ∧ c l = a (st (i + 1)).1 q := by
    intro i hi
    by_contra hcon
    push Not at hcon
    have hb := (hpick (st i).1 (st i).2).2.1
    obtain ⟨F, f1, f2, f3⟩ := siblings (H (st i).1) k
    obtain ⟨c', hc'⟩ := amalgam hG f2 f3 hb c hcon
    refine hk (st i).1 F f1 ⟨c', fun j hj => same_holds hG φ (hc' j hj) ?_⟩
    have h1 := hc i hi
    rw [s3] at h1
    exact h1
  choose l q hq hl using fun i : Fin (n + 1) => key i i.2
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt l (by simp)
  have main : ∀ i j : Fin (n + 1), i < j → l i = l j → False := by
    intro i j hij he
    have h1 : a (st (i.1 + 1)).1 (q i) ∈ (st j.1).2 := by
      have h2 : (st (i.1 + 1)).2 ⊆ (st j.1).2 := s4 (Nat.succ_le_of_lt hij)
      apply h2
      rw [s2]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [← hl i, he, hl j] at h1
    exact (hpick (st j.1).1 (st j.1).2).2.2 _ (hq j) h1
  rcases lt_or_gt_of_ne hij with h | h
  · exact main i j h he
  · exact main j i h he.symm

theorem indep (hG : IsRandom G) : ∃ φ : Language.graph.Formula (Fin 1 ⊕ Fin 1), IndependenceProperty (Holds G φ) := by
  classical
  haveI : Infinite V := by
    refine not_finite_iff_infinite.1 fun h => ?_
    haveI := Fintype.ofFinite V
    obtain ⟨z, hz, -⟩ := hG Finset.univ ∅ (Finset.disjoint_empty_right _)
    exact hz (Finset.mem_univ _)
  let e := Infinite.natEmbedding V
  refine ⟨Language.Relations.formula₂ Language.adj (Language.Term.var (Sum.inr 0)) (Language.Term.var (Sum.inl 0)),
    fun j _ => e j, fun F S => ?_⟩
  obtain ⟨z, -, -, h1, h2⟩ := hG ((F ∩ S).image e) ((F \ S).image e) (by
    rw [Finset.disjoint_image e.injective]
    exact (Finset.disjoint_sdiff_inter F S).symm)
  refine ⟨fun _ => z, fun j hj => ?_⟩
  have h3 : Holds G (Language.Relations.formula₂ Language.adj (Language.Term.var (Sum.inr 0))
      (Language.Term.var (Sum.inl 0)) : Language.graph.Formula (Fin 1 ⊕ Fin 1)) (fun _ => z) (fun _ => e j) ↔
      G.Adj (e j) z := by
    letI := G.structure
    unfold Holds
    rw [Language.Formula.realize_rel₂]
    exact Iff.rfl
  rw [h3]
  constructor
  · intro h
    by_contra hs
    exact h2 _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hj, hs⟩)) h
  · intro hs
    exact h1 _ (Finset.mem_image_of_mem _ (Finset.mem_inter.2 ⟨hj, hs⟩))

theorem exists_random : ∃ G : SimpleGraph ℕ, IsRandom G := by
  classical
  refine ⟨SimpleGraph.fromRel fun x y => x < y ∧ y.testBit x = true, fun A B hAB => ?_⟩
  let N := (A ∪ B).sup id + 1
  have hN : ∀ x ∈ A ∪ B, x < N := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  let z := Nat.ofBits fun i : Fin (N + 1) => decide (i.1 = N ∨ i.1 ∈ A)
  have hz : ∀ i (_ : i < N + 1), z.testBit i = decide (i = N ∨ i ∈ A) := fun i hi => Nat.testBit_ofBits_lt _ _ hi
  have hzN : N < z := by
    have h1 : z.testBit N = true := by
      rw [hz N (Nat.lt_succ_self N)]
      simp
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h1)
  have hadj : ∀ x ∈ A ∪ B, ((SimpleGraph.fromRel fun x y : ℕ => x < y ∧ y.testBit x = true).Adj x z ↔ x ∈ A) := by
    intro x hx
    have h1 := hN x hx
    rw [SimpleGraph.fromRel_adj, hz x (by omega)]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨-, ⟨-, h2 | h2⟩ | ⟨h2, -⟩⟩
      · omega
      · exact h2
      · omega
    · intro h2
      exact ⟨by omega, Or.inl ⟨by omega, Or.inr h2⟩⟩
  refine ⟨z, fun h => ?_, fun h => ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · have := hN z (Finset.mem_union_left _ h)
    omega
  · have := hN z (Finset.mem_union_right _ h)
    omega
  · exact (hadj x (Finset.mem_union_left _ hx)).2 hx
  · exact Finset.disjoint_left.1 hAB ((hadj x (Finset.mem_union_right _ hx)).1 h) hx

end OMA.P306421

theorem OMA.solution : type_of% @OMA.S_mo_306421.main :=
  ⟨OMA.P306421.exists_random, fun _ _ hG => ⟨fun _ _ φ => OMA.P306421.no_tree hG φ, OMA.P306421.indep hG⟩⟩
