import OMAStatements.S_mo_500389

open OMA.S_mo_500389 MeasureTheory TopologicalSpace

theorem gap_aux {a e : ENNReal} (h : a < e) : ∃ d, 0 < d ∧ a + d < e := by
  obtain ⟨b, h1, h2⟩ := exists_between h
  exact ⟨b - a, tsub_pos_of_lt h1, by rwa [add_tsub_cancel_of_le h1.le]⟩

/-- The open set coded by a finite set of basic open sets. -/
def cset (C : Finset (countableBasis ℝ)) : Set ℝ := ⋃ b ∈ C, (b : Set ℝ)

theorem approx_aux (U : Set ℝ) (hU : IsOpen U) (hf : volume U ≠ ⊤) (d : ENNReal) (hd : d ≠ 0) :
    ∃ C : Finset (countableBasis ℝ), cset C ⊆ U ∧ volume (U \ cset C) ≤ d := by
  classical
  obtain ⟨K, hKU, hK, hKd⟩ := hU.measurableSet.exists_isCompact_sdiff_lt hf hd
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun b : countableBasis ℝ => if (b : Set ℝ) ⊆ U then (b : Set ℝ) else ∅) (by
      intro b
      split
      · exact isOpen_of_mem_countableBasis b.2
      · exact isOpen_empty) (by
      intro x hx
      obtain ⟨b, hb, hxb, hbU⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open (hKU hx) hU
      refine Set.mem_iUnion.2 ⟨⟨b, hb⟩, ?_⟩
      simp only [hbU, if_true]
      exact hxb)
  refine ⟨t.filter fun b => (b : Set ℝ) ⊆ U, ?_, ?_⟩
  · intro x hx
    simp only [cset, Set.mem_iUnion, Finset.mem_filter] at hx
    obtain ⟨b, ⟨_, hb⟩, hx⟩ := hx
    exact hb hx
  · refine (measure_mono ?_).trans hKd.le
    rintro x ⟨hxU, hx⟩
    refine ⟨hxU, fun hxK => hx ?_⟩
    have := ht hxK
    simp only [Set.mem_iUnion] at this
    obtain ⟨b, hb, hxb⟩ := this
    by_cases h : (b : Set ℝ) ⊆ U
    · simp only [h, if_true] at hxb
      simp only [cset, Set.mem_iUnion, Finset.mem_filter]
      exact ⟨b, ⟨hb, h⟩, hxb⟩
    · simp [h] at hxb

theorem linked_aux (e : ENNReal) (he : 0 < e) (n : ℕ) : ∃ c : Amoeba e → ℕ, ∀ x : Fin n → Amoeba e,
    (∀ i j, c (x i) = c (x j)) → ∃ V : Amoeba e, ∀ i, (x i).1 ⊆ V.1 := by
  classical
  have key : ∀ U : Amoeba e, ∃ q : Finset (countableBasis ℝ) × ℕ, cset q.1 ⊆ U.1 ∧
      volume (U.1 \ cset q.1) ≤ (q.2 : ENNReal)⁻¹ ∧
      volume (cset q.1) + n * (q.2 : ENNReal)⁻¹ < e := by
    rintro ⟨U, hU, hUe⟩
    obtain ⟨d, hd, hde⟩ := gap_aux hUe
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (a := d / (n + 1)) (by
      refine (ENNReal.div_pos hd.ne' ?_).ne'
      exact_mod_cast ENNReal.natCast_ne_top (n + 1))
    obtain ⟨C, h1, h2⟩ := approx_aux U hU (ne_top_of_lt hUe) ((m : ENNReal)⁻¹)
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top m))
    refine ⟨(C, m), h1, h2, lt_of_le_of_lt (add_le_add (measure_mono h1) ?_) hde⟩
    calc (n : ENNReal) * (m : ENNReal)⁻¹ ≤ (n + 1) * (d / (n + 1)) := mul_le_mul' (by simp) hm.le
      _ ≤ d := ENNReal.mul_div_le
  choose q h1 h2 h3 using key
  have : Countable (countableBasis ℝ) := (countable_countableBasis ℝ).to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Finset (countableBasis ℝ) × ℕ)
  refine ⟨fun U => g (q U), fun x hx => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⟨∅, isOpen_empty, by simpa using he⟩, fun i => i.elim0⟩
  have hq : ∀ i, q (x i) = q (x ⟨0, hn⟩) := fun i => hg (hx i _)
  refine ⟨⟨⋃ i, (x i).1, isOpen_iUnion fun i => (x i).2.1, ?_⟩, fun i => Set.subset_iUnion (fun i => (x i).1) i⟩
  refine lt_of_le_of_lt ?_ (h3 (x ⟨0, hn⟩))
  have hsub : (⋃ i, (x i).1) ⊆ cset (q (x ⟨0, hn⟩)).1 ∪ ⋃ i, ((x i).1 \ cset (q (x ⟨0, hn⟩)).1) := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
    by_cases h : y ∈ cset (q (x ⟨0, hn⟩)).1
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2 ⟨i, hi, h⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  calc _ ≤ ∑ _i : Fin n, ((q (x ⟨0, hn⟩)).2 : ENNReal)⁻¹ := Finset.sum_le_sum fun i _ => by
        rw [← hq i]; exact h2 (x i)
    _ = _ := by simp

theorem names_aux (e : ENNReal) (he : 0 < e) (X : Type) (R : Amoeba e → ℕ → X → Prop)
    (hp : ∀ U V n v, U.1 ⊆ V.1 → R U n v → R V n v) (hs : ∀ U n v w, R U n v → R U n w → v = w) :
    {v | ∃ U n, R U n v}.Countable := by
  obtain ⟨c, hc⟩ := linked_aux e he 2
  choose U n hU using fun v : {v | ∃ U n, R U n v} => v.2
  have : Function.Injective fun v => (c (U v), n v) := by
    intro v w h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨V, hV⟩ := hc ![U v, U w] (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h1])
    have a1 : R V (n v) v := hp _ _ _ _ (hV 0) (hU v)
    have a2 : R V (n v) w := by rw [h2]; exact hp _ _ _ _ (hV 1) (hU w)
    exact Subtype.ext (hs V _ _ _ a1 a2)
  exact Set.countable_coe_iff.1 this.countable

theorem null_dense (e : ENNReal) (N : Set ℝ) (hN : volume N = 0) : IsDense {V : Amoeba e | N ⊆ V.1} := by
  rintro ⟨U, hU, hUe⟩
  obtain ⟨d, hd, hde⟩ := gap_aux hUe
  obtain ⟨W, h1, h2, h3⟩ := N.exists_isOpen_lt_of_lt d (by rw [hN]; exact hd)
  exact ⟨⟨U ∪ W, hU.union h2, ((measure_union_le _ _).trans (add_le_add le_rfl h3.le)).trans_lt hde⟩,
    h1.trans Set.subset_union_right, Set.subset_union_left⟩

theorem union_null (I : Type) (hI : AmoebaAxiom I) (N : I → Set ℝ) (hN : ∀ i, volume (N i) = 0) :
    volume (⋃ i, N i) = 0 := by
  refine le_antisymm (le_of_forall_gt fun e he => ?_) (zero_le)
  obtain ⟨e', he', hee⟩ := exists_between he
  obtain ⟨G, hG, hdir, hmeet⟩ := hI e' he' (fun i => {V | N i ⊆ V.1}) fun i => null_dense e' _ (hN i)
  have : Nonempty G := hG.to_subtype
  have hsub : (⋃ i, N i) ⊆ ⋃ U : G, U.1.1 := by
    refine Set.iUnion_subset fun i => ?_
    obtain ⟨U, hU, h⟩ := hmeet i
    exact h.trans (Set.subset_iUnion (fun U : G => U.1.1) ⟨U, hU⟩)
  refine ((measure_mono hsub).trans ?_).trans_lt hee
  rw [(isOpen_iUnion fun U : G => U.1.2.1).measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hK => iSup_le fun hKc => ?_
  obtain ⟨U, hU⟩ := hKc.elim_directed_cover (fun U : G => U.1.1) (fun U => U.1.2.1) hK (by
    intro U V
    obtain ⟨W, hW, h1, h2⟩ := hdir U.1 U.2 V.1 V.2
    exact ⟨⟨W, hW⟩, h1, h2⟩)
  exact (measure_mono hU).trans U.1.2.2.le

theorem exhaust_aux (I : Type) (m : Measure ℝ) [IsFiniteMeasure m] (A : I → Set ℝ)
    (hA : ∀ i, NullMeasurableSet (A i) m) :
    ∃ J : Set I, J.Countable ∧ ∀ i, m (A i \ ⋃ j ∈ J, A j) = 0 := by
  let S : Set ENNReal := {r | ∃ J : Set I, J.Countable ∧ m (⋃ j ∈ J, A j) = r}
  have hne : S.Nonempty := ⟨_, ∅, Set.countable_empty, rfl⟩
  obtain ⟨u, _, hu, huS⟩ := exists_seq_tendsto_sSup hne (OrderTop.bddAbove S)
  choose J hJ hJu using huS
  have hJc : (⋃ n, J n).Countable := Set.countable_iUnion hJ
  refine ⟨⋃ n, J n, hJc, fun i => ?_⟩
  have h1 : sSup S ≤ m (⋃ j ∈ ⋃ n, J n, A j) := by
    refine le_of_tendsto' hu fun n => ?_
    rw [← hJu n]
    exact measure_mono (Set.biUnion_subset_biUnion_left (Set.subset_iUnion J n))
  have h2 : m (⋃ j ∈ insert i (⋃ n, J n), A j) ≤ sSup S := le_sSup ⟨_, hJc.insert i, rfl⟩
  have hB : NullMeasurableSet (⋃ j ∈ ⋃ n, J n, A j) m := NullMeasurableSet.biUnion hJc fun j _ => hA j
  have h3 : m (⋃ j ∈ insert i (⋃ n, J n), A j) =
      m (⋃ j ∈ ⋃ n, J n, A j) + m (A i \ ⋃ j ∈ ⋃ n, J n, A j) := by
    rw [Set.biUnion_insert, Set.union_comm, ← Set.union_sdiff_self]
    exact measure_union₀ ((hA i).diff hB) Set.disjoint_sdiff_right.aedisjoint
  have h4 := h2.trans h1
  rw [h3] at h4
  by_contra hpos
  exact absurd h4 (not_le.2 (ENNReal.lt_add_right (measure_ne_top _ _) hpos))

theorem measurable_aux (I : Type) (hI : AmoebaAxiom I) (A : I → Set ℝ)
    (hA : ∀ i, NullMeasurableSet (A i) volume) : NullMeasurableSet (⋃ i, A i) volume := by
  have hac : (volume : Measure ℝ).toFinite.AbsolutelyContinuous volume := fun s hs =>
    toFinite_apply_eq_zero_iff.2 hs
  obtain ⟨J, hJ, h⟩ := exhaust_aux I (volume : Measure ℝ).toFinite A fun i => (hA i).mono_ac hac
  have h0 := union_null I hI (fun i => A i \ ⋃ j ∈ J, A j) fun i => toFinite_apply_eq_zero_iff.1 (h i)
  have e : (⋃ i, A i) = (⋃ j ∈ J, A j) ∪ ⋃ i, (A i \ ⋃ j ∈ J, A j) := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, exists_prop]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hx : ∃ j, j ∈ J ∧ x ∈ A j
      · exact Or.inl hx
      · exact Or.inr ⟨i, hi, hx⟩
    · rintro (⟨j, _, hj⟩ | ⟨i, hi, _⟩)
      · exact ⟨j, hj⟩
      · exact ⟨i, hi⟩
  rw [e]
  exact (NullMeasurableSet.biUnion hJ fun j _ => hA j).union (NullMeasurableSet.of_null h0)

theorem OMA.solution : type_of% @OMA.S_mo_500389.main :=
  ⟨linked_aux, names_aux, null_dense, measurable_aux⟩
