import OMAStatements.S_mo_353286

open OMA.S_mo_353286 Cardinal

namespace OMA.P353286

/-- A well ordered type of cardinality aleph 1 with countable initial segments. -/
abbrev I : Type := (aleph 1).ord.ToType

theorem mk_I : #I = aleph 1 := mk_ord_toType _

theorem iio_countable (i : I) : {j : I | j < i}.Countable := by
  have h : #(Set.Iio i) < #I := Cardinal.mk_Iio_lt i (by rw [mk_I]; exact (Ordinal.type_toType _).symm)
  rw [mk_I] at h
  exact (countable_iff_lt_aleph_one _).2 h

theorem iic_countable (i : I) : {j : I | j ≤ i}.Countable := by
  have : {j : I | j ≤ i} = insert i {j : I | j < i} := by
    ext j; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, le_iff_eq_or_lt]
  rw [this]; exact (iio_countable i).insert i

theorem univ_not_countable : ¬ (Set.univ : Set I).Countable := by
  intro h
  have := (countable_iff_lt_aleph_one _).1 h
  rw [mk_univ, mk_I] at this
  exact lt_irrefl _ this

theorem mk_reals : #(ℕ → ℕ) = continuum := by
  rw [← power_def, mk_nat, aleph0_power_aleph0]

/-- The construction of Luzin, by transfinite recursion. -/
theorem scheme {X : Type} (F : I → Set X) (hp : ∀ x, ∃ i, x ∈ F i)
    (hc : ∀ s : Set I, s.Countable → ∃ y, ∀ i ∈ s, y ∉ F i) :
    ∃ A : Set X, ¬ A.Countable ∧ ∀ i, (A ∩ F i).Countable := by
  choose z hz using hp
  let S : (i : I) → ((j : I) → j < i → X) → Set I :=
    fun i rec => {j | j < i} ∪ Set.range (fun j : {j : I | j < i} => z (rec j.1 j.2))
  have hS : ∀ i rec, (S i rec).Countable := by
    intro i rec
    have := (iio_countable i).to_subtype
    exact (iio_countable i).union (Set.countable_range _)
  let x : I → X := (wellFounded_lt (α := I)).fix fun i rec => (hc _ (hS i rec)).choose
  have hx : ∀ i, ∀ k ∈ S i (fun j _ => x j), x i ∉ F k := by
    intro i
    have e : x i = (hc _ (hS i fun j _ => x j)).choose := WellFounded.fix_eq _ _ _
    rw [e]
    exact (hc _ (hS i fun j _ => x j)).choose_spec
  have h1 : ∀ i j, j < i → x i ∉ F j := fun i j hj => hx i j (.inl hj)
  have h2 : ∀ i j, j < i → x i ≠ x j := by
    intro i j hj e
    apply hx i (z (x j)) (.inr ⟨⟨j, hj⟩, rfl⟩)
    rw [e]; exact hz _
  have hinj : Function.Injective x := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e.symm (h2 j i h)
    · exact h
    · exact absurd e (h2 i j h)
  refine ⟨Set.range x, fun h => univ_not_countable ?_, fun k => ?_⟩
  · have := h.preimage hinj
    rwa [Set.preimage_range] at this
  · refine ((iic_countable k).image x).mono ?_
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    refine ⟨i, ?_, rfl⟩
    by_contra hk
    exact h1 i k (not_le.1 hk) hi

/-! ### Sierpinski's decomposition -/

theorem join_even (x y : ℕ → ℕ) (k : ℕ) : join x y (2 * k) = x k := by
  simp [join]

theorem join_odd (x y : ℕ → ℕ) (k : ℕ) : join x y (2 * k + 1) = y k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [join, h1, h2]

theorem join_inj {x y x' y' : ℕ → ℕ} (h : join x y = join x' y') : x = x' ∧ y = y' := by
  constructor
  · funext k; rw [← join_even x y, h, join_even]
  · funext k; rw [← join_odd x y, h, join_odd]

theorem code_countable {S : Set (ℕ → ℕ)} (h : S.Countable) : ∃ c : ℕ → ℕ, ∀ y ∈ S, ∃ n, y = row c n := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 h
  refine ⟨fun m => f m.unpair.1 m.unpair.2, fun y hy => ?_⟩
  obtain ⟨n, hn⟩ := hf hy
  refine ⟨n, ?_⟩
  funext k
  simp [row, hn]

theorem countable_code {S : Set (ℕ → ℕ)} (c : ℕ → ℕ) (h : ∀ y ∈ S, ∃ n, y = row c n) : S.Countable :=
  (Set.countable_range (row c)).mono fun y hy => by
    obtain ⟨n, hn⟩ := h y hy
    exact ⟨n, hn.symm⟩

theorem ch_equiv {X : Type} (h : CH) (hX : #X = continuum) : Nonempty (X ≃ I) := by
  rw [← Cardinal.eq, hX, mk_I]; exact h.symm

theorem sierpinski_of_ch (h : CH) : ∃ A : Set (ℕ → ℕ), Sierpinski A := by
  obtain ⟨e⟩ := ch_equiv h mk_reals
  refine ⟨{w | ∃ x y, w = join x y ∧ e y ≤ e x}, fun x => ?_, fun y => ?_⟩
  · obtain ⟨c, hc⟩ := code_countable ((iic_countable (e x)).preimage e.injective)
    refine ⟨c, fun y hy => hc y ?_⟩
    obtain ⟨x', y', e1, e2⟩ := hy
    obtain ⟨rfl, rfl⟩ := join_inj e1
    exact e2
  · obtain ⟨c, hc⟩ := code_countable ((iio_countable (e y)).preimage e.injective)
    refine ⟨c, fun x hx => hc x ?_⟩
    by_contra hn
    exact hx ⟨x, y, rfl, not_lt.1 hn⟩

theorem ch_of_sierpinski (h : ∃ A : Set (ℕ → ℕ), Sierpinski A) : CH := by
  obtain ⟨A, h1, h2⟩ := h
  refine le_antisymm aleph_one_le_continuum ?_
  obtain ⟨Y, hY⟩ : ∃ Y : Set (ℕ → ℕ), #Y = aleph 1 := by
    rw [← le_mk_iff_exists_set, mk_reals]; exact aleph_one_le_continuum
  have hcov : (⋃ y : Y, {x : ℕ → ℕ | join x y.1 ∉ A}) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hc
    obtain ⟨c, hc'⟩ := h1 x
    have : Y.Countable := countable_code c fun y hy => hc' y (hc ⟨y, hy⟩)
    have := (countable_iff_lt_aleph_one _).1 this
    rw [hY] at this
    exact lt_irrefl _ this
  calc continuum = #(⋃ y : Y, {x : ℕ → ℕ | join x y.1 ∉ A}) := by rw [hcov, mk_univ, mk_reals]
    _ ≤ #Y * ⨆ y : Y, #{x : ℕ → ℕ | join x y.1 ∉ A} := mk_iUnion_le _
    _ ≤ aleph 1 * aleph0 := by
      rw [hY]
      refine mul_le_mul_right (ciSup_le' fun y => ?_) _
      obtain ⟨c, hc⟩ := h2 y
      exact le_aleph0_iff_set_countable.2 (countable_code c hc)
    _ = aleph 1 := aleph_mul_aleph0 1

/-! ### Luzin sets -/

theorem luzin_scheme (h : CH) (F : (ℕ → ℕ) → Set (ℕ → ℕ)) (hp : ∀ y, ∃ x, y ∈ F x)
    (hc : ∀ c : ℕ → ℕ → ℕ, ∃ y, ∀ n, y ∉ F (c n)) :
    ∃ A : Set (ℕ → ℕ), ¬ A.Countable ∧ ∀ x, (A ∩ F x).Countable := by
  obtain ⟨e⟩ := ch_equiv h mk_reals
  obtain ⟨A, h1, h2⟩ := scheme (fun i => F (e.symm i)) (fun y => by
      obtain ⟨x, hx⟩ := hp y
      exact ⟨e x, by simpa using hx⟩) (fun s hs => by
      obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 (hs.image e.symm)
      obtain ⟨y, hy⟩ := hc f
      refine ⟨y, fun i hi => ?_⟩
      obtain ⟨n, hn⟩ := hf ⟨i, hi, rfl⟩
      rw [← hn]; exact hy n)
  exact ⟨A, h1, fun x => by simpa using h2 (e x)⟩

theorem mk_closed : #{C : Set ℝ // IsClosed C} ≤ continuum := by
  let B := TopologicalSpace.countableBasis ℝ
  have hB : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis ℝ
  have hBc : B.Countable := TopologicalSpace.countable_countableBasis ℝ
  let f : {C : Set ℝ // IsClosed C} → Set B := fun C => {b | b.1 ⊆ C.1ᶜ}
  have hf : Function.Injective f := by
    intro C D h
    have key : ∀ C : {C : Set ℝ // IsClosed C}, C.1ᶜ = ⋃ b ∈ f C, b.1 := by
      intro C
      ext x
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hx
        obtain ⟨b, hb, h1, h2⟩ := hB.exists_subset_of_mem_open hx C.2.isOpen_compl
        exact ⟨⟨b, hb⟩, h2, h1⟩
      · rintro ⟨b, hb, h1⟩; exact hb h1
    exact Subtype.ext (compl_injective (by rw [key C, key D, h]))
  calc #{C : Set ℝ // IsClosed C} ≤ #(Set B) := mk_le_of_injective hf
    _ = 2 ^ #B := mk_set
    _ ≤ 2 ^ aleph0 := power_le_power_left two_ne_zero (le_aleph0_iff_set_countable.2 hBc)
    _ = continuum := two_power_aleph0

theorem luzin (h : CH) : ∃ A : Set ℝ, ¬ A.Countable ∧ ∀ N : Set ℝ, IsMeagre N → (A ∩ N).Countable := by
  let T := {C : Set ℝ // IsClosed C ∧ IsNowhereDense C}
  have hT : #T ≤ #I := by
    rw [mk_I, show aleph 1 = continuum from h]
    refine le_trans (mk_le_of_injective (f := fun C : T => (⟨C.1, C.2.1⟩ : {C : Set ℝ // IsClosed C})) ?_) mk_closed
    intro C D e
    exact Subtype.ext (congrArg (fun C : {C : Set ℝ // IsClosed C} => C.1) e)
  have hne : Nonempty T := ⟨⟨∅, isClosed_empty, by simp [IsNowhereDense]⟩⟩
  obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hT
  let F : I → T := Function.invFun g
  have hF : Function.Surjective F := Function.invFun_surjective g.injective
  obtain ⟨A, h1, h2⟩ := scheme (fun i => (F i).1) (fun x => by
      obtain ⟨i, hi⟩ := hF ⟨{x}, isClosed_singleton, by
        rw [IsNowhereDense, closure_singleton, interior_singleton]⟩
      exact ⟨i, by rw [hi]; rfl⟩) (fun s hs => by
      have hm : IsMeagre (⋃ i ∈ s, (F i).1) := by
        refine isMeagre_iff_countable_union_isNowhereDense.2 ⟨(fun i => (F i).1) '' s, ?_, hs.image _, ?_⟩
        · rintro _ ⟨i, _, rfl⟩; exact (F i).2.2
        · rw [Set.sUnion_image]
      have hd : Dense (⋃ i ∈ s, (F i).1)ᶜ := dense_of_mem_residual hm
      obtain ⟨y, hy⟩ := hd.nonempty
      refine ⟨y, fun i hi h => hy ?_⟩
      simp only [Set.mem_iUnion]
      exact ⟨i, hi, h⟩)
  refine ⟨A, h1, fun N hN => ?_⟩
  obtain ⟨S, hS1, hS2, hS3⟩ := isMeagre_iff_countable_union_isNowhereDense.1 hN
  refine (hS2.biUnion (t := fun t _ => A ∩ closure t) fun t ht => ?_).mono ?_
  · obtain ⟨i, hi⟩ := hF ⟨closure t, isClosed_closure, (hS1 t ht).closure⟩
    have := h2 i
    rwa [hi] at this
  · rintro x ⟨hxA, hxN⟩
    obtain ⟨t, ht, hxt⟩ := hS3 hxN
    exact Set.mem_biUnion ht ⟨hxA, subset_closure hxt⟩

end OMA.P353286

open OMA.P353286 in
theorem OMA.solution : type_of% @OMA.S_mo_353286.main :=
  ⟨⟨sierpinski_of_ch, ch_of_sierpinski⟩, fun h F hp hc => luzin_scheme h F hp hc, luzin⟩
