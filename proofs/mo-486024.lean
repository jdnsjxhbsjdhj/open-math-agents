import OMAStatements.S_mo_486024

open OMA.S_mo_486024 MeasureTheory

namespace OMA.P486024

lemma discrete_of_continuous {X : Type} [TopologicalSpace X] (r : X → X → Prop)
    [IsStrictTotalOrder X r] (m : X × X → Bool) (hm : Continuous m) (h : RealizesTotal r m) :
    DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have h1 : IsOpen (m ⁻¹' {m (x, x)}) := (isOpen_discrete _).preimage hm
  obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := isOpen_prod_iff.1 h1 x x rfl
  have h2 : u ∩ v = {x} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hxu, hxv⟩, fun y hy => ?_⟩
    have h3 : m (x, y) = m (x, x) := huv ⟨hxu, hy.2⟩
    have h4 : m (y, x) = m (x, x) := huv ⟨hy.1, hxv⟩
    by_contra hne
    rcases hb : m (x, x) with _ | _
    · have h5 := ((h x y).2 (h3.trans hb)).resolve_right (Ne.symm hne)
      have h6 := ((h y x).2 (h4.trans hb)).resolve_right hne
      exact irrefl_of r x (trans_of r h6 h5)
    · have h5 := ((h x y).1 (h3.trans hb)).resolve_right (Ne.symm hne)
      have h6 := ((h y x).1 (h4.trans hb)).resolve_right hne
      exact irrefl_of r x (trans_of r h5 h6)
  rw [← h2]
  exact hu.inter hv

lemma exists_realizer {X : Type} (r : X → X → Prop) [IsStrictTotalOrder X r] :
    ∃ m, RealizesTotal r m := by
  classical
  refine ⟨fun p => decide (r p.1 p.2), fun x y => ⟨fun h => Or.inl (by simpa using h), fun h => ?_⟩⟩
  have h' : ¬ r x y := by simpa using h
  rcases trichotomous_of r x y with h1 | h1 | h1
  · exact absurd h1 h'
  · exact Or.inr h1
  · exact Or.inl h1

/-- If almost all initial segments of a measurable relation are null and the relation is total, then
the measure is zero (Sierpinski). -/
lemma measure_zero (r : ℝ → ℝ → Prop) [IsWellOrder ℝ r]
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) (ν : Measure ℝ) [SFinite ν] [NullSingletonClass ν]
    (h : ∀ᵐ y ∂ν, ν {x | r x y} = 0) : ν = 0 := by
  have h1 : ν.prod ν {p : ℝ × ℝ | r p.2 p.1} = 0 := by
    have hs : MeasurableSet {p : ℝ × ℝ | r p.2 p.1} := hr.preimage measurable_swap
    exact (Measure.measure_prod_null hs).2 h
  have h2 : ν.prod ν {p : ℝ × ℝ | r p.1 p.2} = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hr]
    exact h1
  have h3 : ∀ᵐ x ∂ν, ν {y | r x y} = 0 := (Measure.measure_prod_null hr).1 h2
  by_contra hne
  have : (ae ν).NeBot := ae_neBot.2 hne
  obtain ⟨x, hx1, hx2⟩ := (h.and h3).exists
  apply hne
  rw [← Measure.measure_univ_eq_zero]
  have huniv : (Set.univ : Set ℝ) = ({y | r y x} ∪ {x}) ∪ {y | r x y} := by
    ext y
    simp only [Set.mem_univ, true_iff]
    rcases trichotomous_of r x y with h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inl (Or.inl h)
  rw [huniv]
  exact measure_union_null (measure_union_null hx1 (measure_singleton x)) hx2

/-- No well-order of the line is a measurable subset of the plane. -/
lemma not_measurable (r : ℝ → ℝ → Prop) [IsWellOrder ℝ r]
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) : False := by
  by_cases h : ∀ y, volume {x | r x y} = 0
  · have := measure_zero r hr volume (Filter.Eventually.of_forall h)
    have h2 : (volume : Measure ℝ) Set.univ = 0 := by rw [this]; simp
    simp at h2
  · push Not at h
    have hwf : WellFounded r := IsWellFounded.wf
    obtain ⟨y0, hy0, hmin⟩ := hwf.has_min {y | volume {x | r x y} ≠ 0} h
    have hI : MeasurableSet {x | r x y0} := hr.preimage (measurable_id.prodMk measurable_const)
    have h1 : ∀ᵐ y ∂(volume.restrict {x | r x y0}),
        (volume.restrict {x | r x y0}) {x | r x y} = 0 := by
      rw [ae_restrict_iff' hI]
      refine Filter.Eventually.of_forall fun y hy => ?_
      have h2 : volume {x | r x y} = 0 := by
        by_contra hne
        exact hmin y hne hy
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans h2.le) zero_le
    have h3 := measure_zero r hr _ h1
    apply hy0
    rw [← Measure.restrict_apply_self, h3]; simp

lemma no_borel (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (hX : ¬ Countable X)
    (r : X → X → Prop) [IsWellOrder X r] (m : X × X → Bool) (hm : Measurable m)
    (h : RealizesTotal r m) : False := by
  have e : ℝ ≃ᵐ X := PolishSpace.measurableEquivOfNotCountable
    (fun h => Cardinal.not_countable_real (Set.countable_univ_iff.2 h)) hX
  let r' : ℝ → ℝ → Prop := fun a b => r (e a) (e b)
  have : IsWellOrder ℝ r' :=
    (⟨⟨e, e.injective⟩, Iff.rfl⟩ : r' ↪r r).isWellOrder
  refine not_measurable r' ?_
  have h1 : {p : ℝ × ℝ | r' p.1 p.2} =
      ((fun p : ℝ × ℝ => m (e p.1, e p.2)) ⁻¹' {true}) ∩ {p : ℝ × ℝ | p.1 = p.2}ᶜ := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_compl_iff, r']
    constructor
    · intro hab
      refine ⟨?_, fun h2 => irrefl_of r (e a) (by rw [h2] at hab ⊢; exact hab)⟩
      by_contra hb
      rcases (h _ _).2 (Bool.eq_false_iff.2 hb) with h2 | h2
      · exact irrefl_of r _ (trans_of r h2 hab)
      · rw [h2] at hab; exact irrefl_of r _ hab
    · rintro ⟨h1, h2⟩
      exact ((h _ _).1 h1).resolve_right fun h3 => h2 (e.injective h3)
  rw [h1]
  refine MeasurableSet.inter ?_ (measurableSet_eq_fun measurable_fst measurable_snd).compl
  exact (hm.comp ((e.measurable.comp measurable_fst).prodMk (e.measurable.comp measurable_snd)))
    (measurableSet_singleton true)

end OMA.P486024

open OMA.P486024

theorem OMA.solution : type_of% @OMA.S_mo_486024.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ r _
    constructor
    · rintro ⟨m, hm, h⟩
      exact discrete_of_continuous r m hm h
    · intro hX
      obtain ⟨m, hm⟩ := exists_realizer r
      exact ⟨m, continuous_of_discreteTopology, hm⟩
  · rintro r _ ⟨m, hm, h⟩
    have h1 : DiscreteTopology (ℕ → ℕ) := discrete_of_continuous r m hm h
    have h2 : IsOpen ({fun _ => 0} : Set (ℕ → ℕ)) := isOpen_discrete _
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 h2 (fun _ => 0) rfl
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset I
    have h3 : (Function.update (fun _ => 0) n 1 : ℕ → ℕ) ∈ ({fun _ => 0} : Set (ℕ → ℕ)) := by
      refine hsub fun i hi => ?_
      have : i ≠ n := fun h => hn (h ▸ hi)
      rw [Function.update_of_ne this]
      exact (hu i hi).2
    have h4 := congrFun h3 n
    simp at h4
  · intro X _ _ hX r _
    constructor
    · rintro ⟨m, hm, h⟩
      exact no_borel X hX r m hm h
    · rintro ⟨F, hF, h⟩
      classical
      let q : X × X → ℕ → X := fun p n => if n = 0 then p.1 else p.2
      have hq : Measurable q := by
        refine measurable_pi_lambda _ fun n => ?_
        by_cases hn : n = 0
        · simpa [q, hn] using measurable_fst
        · simpa [q, hn] using measurable_snd
      refine no_borel X hX r (fun p => decide (F (q p) = 0)) ?_ ?_
      · exact (measurable_from_top (f := fun n : ℕ => decide (n = 0))).comp (hF.comp hq)
      · intro x y
        have h0 := h (q (x, y)) 0
        have h1 := h (q (x, y)) 1
        constructor
        · intro h2
          have h3 : F (q (x, y)) = 0 := by simpa using h2
          rw [h3] at h1
          simpa [q] using h1
        · intro h2
          have h3 : F (q (x, y)) ≠ 0 := by simpa using h2
          simp only [q, h3, if_false, if_true] at h0
          exact h0.imp id Eq.symm
  · classical
    refine ⟨fun p => decide (p.1 ≤ p.2), ?_, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
    · refine measurable_to_bool ?_
      have : (fun p : ℝ × ℝ => decide (p.1 ≤ p.2)) ⁻¹' {true} = {p | p.1 ≤ p.2} := by
        ext p; simp
      rw [this]
      exact measurableSet_le measurable_fst measurable_snd
    · exact lt_or_eq_of_le (by simpa using h)
    · exact Or.inl (by simpa using h)
