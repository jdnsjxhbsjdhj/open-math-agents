import OMAReductions.R_arxiv_2411_07234_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R2

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

section
variable {X A : Type} [m₀ : MeasurableSpace X] [MeasurableSpace A]

private abbrev past (T : X ≃ᵐ X) (a : X → A) (t : ℤ) : MeasurableSpace X :=
  ⨆ q : {q : ℤ // q < t},
    MeasurableSpace.comap (fun x => a (((T.toEquiv : Equiv.Perm X) ^ q.val) x))
      inferInstance

private abbrev relativeCompletion (μ : Measure X) (m : MeasurableSpace X) :
    MeasurableSpace X where
  MeasurableSet' s := MeasurableSet[m₀] s ∧ ∃ t : Set X, MeasurableSet[m] t ∧
    ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ t
  measurableSet_empty := ⟨@MeasurableSet.empty X m₀, ∅, @MeasurableSet.empty X m,
    Eventually.of_forall fun _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro s ⟨hs, t, ht, he⟩
    exact ⟨hs.compl, tᶜ, ht.compl, he.mono fun _ hx => not_congr hx⟩
  measurableSet_iUnion := by
    intro s hs
    choose t ht he using fun n => (hs n).2
    refine ⟨MeasurableSet.iUnion fun n => (hs n).1, ⋃ n, t n,
      MeasurableSet.iUnion ht, ?_⟩
    filter_upwards [ae_all_iff.mpr he] with x hx
    simp only [Set.mem_iUnion]
    exact exists_congr fun n => hx n

private abbrev tail (μ : Measure X) (T : X ≃ᵐ X) (a : X → A) : MeasurableSpace X :=
  ⨅ n : ℕ, relativeCompletion μ (past T a (-(n : ℤ)))

private theorem tail_le (μ : Measure X) (T : X ≃ᵐ X) (a : X → A) :
    tail μ T a ≤ m₀ :=
  (iInf_le _ 0).trans (fun _ hs => hs.1)

end

private theorem fiber_expansion {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {J A : Type} [Fintype J] [Fintype A]
    (b : ℕ → X → J → A) (hB : ∀ r z, MeasurableSet ((b r) ⁻¹' {z}))
    (c : (J → A) → ℝ) (v : ℕ → X → ℝ)
    (hv : ∀ r, Measurable (v r)) (hvb : ∀ r x, ‖v r x‖ ≤ 1) (M : ℝ)
    (h : ∀ z : J → A, Tendsto (fun r =>
      let B := (b r) ⁻¹' {z}
      (∫ x, v r x * B.indicator (fun _ => (1 : ℝ)) x ∂μ) -
        M * (∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂μ)) atTop (𝓝 0)) :
    Tendsto (fun r => (∫ x, v r x * c (b r x) ∂μ) -
      M * (∫ x, c (b r x) ∂μ)) atTop (𝓝 0) := by
  classical
  let W r (z : J → A) := ((b r) ⁻¹' {z}).indicator (fun _ => (1 : ℝ))
  have hwz r z : Measurable (W r z) := measurable_const.indicator (hB r z)
  have hW r z x : ‖W r z x‖ ≤ 1 := by
    by_cases hx : b r x = z <;> simp [W, hx]
  have hWint r z : Integrable (W r z) μ :=
    Integrable.of_bound (hwz r z).aestronglyMeasurable 1 (Eventually.of_forall (hW r z))
  have hprod r z : Integrable (fun x => v r x * W r z x) μ :=
    (hWint r z).bdd_mul (hv r).aestronglyMeasurable (Eventually.of_forall (hvb r))
  have hex r x : c (b r x) = ∑ z, c z * W r z x := by
    symm
    rw [Finset.sum_eq_single (b r x)]
    · simp [W]
    · intro z hz hne
      have hne' : b r x ≠ z := Ne.symm hne
      simp [W, hne']
    · simp
  have hsum := tendsto_finsetSum Finset.univ (fun z _ => (h z).const_mul (c z))
  simp only [mul_zero, Finset.sum_const_zero] at hsum
  convert hsum using 1
  funext r
  simp_rw [hex r]
  have hvex : (fun x => v r x * ∑ z, c z * W r z x) =
      (fun x => ∑ z, c z * (v r x * W r z x)) := by
    funext x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  rw [hvex, integral_finsetSum _ (fun z _ => (hprod r z).const_mul (c z)),
    integral_finsetSum _ (fun z _ => (hWint r z).const_mul (c z))]
  simp only [integral_const_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  ring

private theorem separated_of_pairs {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) {k : ℕ} (hk : 3 ≤ k) (d : ℕ → Fin k → ℕ)
    (hrect : ∀ J : Finset (Fin k), J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) →
      Tendsto (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j))
        atTop (𝓝 (∏ j : J, μ (s j))))
    {S : Set X} (hS : MeasurableSet S) (h0 : μ S ≠ 0) (h1 : μ S ≠ 1) :
    ∀ i j : Fin k, i ≠ j → ∀ N : ℕ,
      ∀ᶠ r in atTop, d r i + N ≤ d r j ∨ d r j + N ≤ d r i := by
  classical
  have hpre (n : ℕ) : μ ((T^[n]) ⁻¹' S) = μ S := (hT.iterate n).measure_preimage hS.nullMeasurableSet
  have hsq : μ S * μ S ≠ μ S := by
    intro he
    have hreal := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_mul] at hreal
    have hh := mul_eq_zero.mp (show (μ S).toReal * ((μ S).toReal - 1) = 0 by linarith)
    rcases hh with hz | ho
    · exact h0 (((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _))
    · have ho' : (μ S).toReal = 1 := by linarith
      exact h1 (by
        have := congrArg ENNReal.ofReal ho'
        simpa [ENNReal.ofReal_toReal (measure_ne_top μ S)] using this)
  have no_fixed (i j : Fin k) (hij : i ≠ j) (n : ℕ) :
      ∀ᶠ r in atTop, d r j ≠ d r i + n := by
    let J : Finset (Fin k) := {i, j}
    have hcard : J.card = 2 := Finset.card_pair_eq_two_iff.mpr hij
    have hJ : J ≠ Finset.univ := by
      intro he
      rw [he, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    let s : J → Set X := fun q => if q.val = i then (T^[n]) ⁻¹' S else S
    have hmeas q : MeasurableSet (s q) := by
      by_cases hq : q.val = i
      · simpa [s, hq] using hS.preimage (T.measurable.iterate n)
      · simpa [s, hq] using hS
    have hmass q : μ (s q) = μ S := by
      by_cases hq : q.val = i <;> simp [s, hq, hpre]
    have ht := hrect J hJ s hmeas
    have hp : (∏ q : J, μ (s q)) = μ S * μ S := by
      simp only [hmass, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard, pow_two]
    rw [hp] at ht
    have hn := ht.eventually (isClosed_singleton.isOpen_compl.mem_nhds
      (show μ S * μ S ∈ ({μ S} : Set ℝ≥0∞)ᶜ from hsq))
    filter_upwards [hn] with r hr he
    apply hr
    have hs_eq : (⋂ q : J, (T^[d r q]) ⁻¹' s q) = (T^[d r j]) ⁻¹' S := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro hx
        simpa [s, hij.symm] using hx ⟨j, by simp [J]⟩
      · intro hx q
        obtain hqi | hqj : q.val = i ∨ q.val = j := by simpa only [Finset.mem_singleton] using (Finset.mem_insert.mp q.property)
        · simp only [s, hqi, if_true, Set.mem_preimage, ← Function.iterate_add_apply]
          rwa [show n + d r i = d r j by omega]
        · simpa [s, hqj, hij.symm] using hx
    rw [hs_eq, hpre]
    rfl
  intro i j hij N
  have evij := (Filter.eventually_all_finset (Finset.range N)).mpr
    (fun n (_ : n ∈ Finset.range N) => no_fixed i j hij n)
  have evji := (Filter.eventually_all_finset (Finset.range N)).mpr
    (fun n (_ : n ∈ Finset.range N) => no_fixed j i hij.symm n)
  filter_upwards [evij, evji] with r hr hs
  by_contra hn
  push Not at hn
  by_cases h : d r i ≤ d r j
  · exact hr (d r j - d r i) (Finset.mem_range.mpr (by omega)) (by omega)
  · exact hs (d r i - d r j) (Finset.mem_range.mpr (by omega)) (by omega)

private theorem indicator_correlation_of_trivial {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {s : Set X} (hs : MeasurableSet s)
    (h : μ s = 0 ∨ μ s = 1) {U : X → X} (hU : MeasurePreserving U μ μ) (w : X → ℝ) :
    (∫ x, s.indicator (fun _ => (1 : ℝ)) (U x) * w x ∂μ) -
      (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ) * (∫ x, w x ∂μ) = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, s.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] fun _ => c := by
    rcases h with h | h
    · have hout : ∀ᵐ x ∂μ, x ∉ s := by simpa [ae_iff] using h
      exact ⟨0, hout.mono fun x hx => Set.indicator_of_notMem hx _⟩
    · have hin : ∀ᵐ x ∂μ, x ∈ s := (ae_mem_iff_measure_eq hs.nullMeasurableSet).mpr (by simpa using h)
      exact ⟨1, hin.mono fun x hx => Set.indicator_of_mem hx _⟩
  have hcomp := hU.quasiMeasurePreserving.ae_eq_comp hc
  have hprod : (fun x => s.indicator (fun _ => (1 : ℝ)) (U x) * w x) =ᵐ[μ]
      fun x => c * w x := hcomp.mul EventuallyEq.rfl
  rw [integral_congr_ae hprod, integral_congr_ae hc, integral_const_mul]
  simp

def H1 : Prop :=
  ∀ (X A : Type) [MeasurableSpace X] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    (∀ s t : Set X, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s * μ t))) →
    ∀ k, 3 ≤ k → ∀ d : ℕ → Fin k → ℕ,
    (∀ J : Finset (Fin k), J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) →
      Tendsto (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j))
        atTop (𝓝 (∏ j : J, μ (s j)))) →
    ∀ (a : X → A), Measurable a → ∀ s : Set X, MeasurableSet[tail μ T a] s →
    μ s ≠ 0 → μ s ≠ 1 →
    (∀ i j : Fin k, i ≠ j → ∀ N : ℕ,
      ∀ᶠ r in atTop, d r i + N ≤ d r j ∨ d r j + N ≤ d r i) →
    ∀ (i : Fin k) (z : ↥(Finset.univ.erase i) → A),
    Tendsto (fun r =>
      let B := ⋂ j : ↥(Finset.univ.erase i),
        (T^[d r j]) ⁻¹' (a ⁻¹' {z j})
      let w := B.indicator (fun _ => (1 : ℝ))
      (∫ x, s.indicator (fun _ => (1 : ℝ)) ((T^[d r i]) x) * w x ∂μ) -
        (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ) * (∫ x, w x ∂μ))
      atTop (𝓝 0)

def H2 : Prop :=
  ∀ (X : Type) [m₀ : MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (m : MeasurableSpace X), letI : MeasurableSpace X := m₀
    m ≤ m₀ → ∀ (U : ℕ → X → X),
    (∀ r, MeasurePreserving (U r) μ μ) → ∀ (w : ℕ → X → ℝ),
    (∀ r, Measurable (w r)) → (∀ r x, ‖w r x‖ ≤ 1) →
    (∀ s : Set X, MeasurableSet[m] s →
      Tendsto (fun r =>
        (∫ x, s.indicator (fun _ => (1 : ℝ)) (U r x) * w r x ∂μ) -
          (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ) * (∫ x, w r x ∂μ))
        atTop (𝓝 0)) →
    ∀ g : X → ℝ, Measurable[m] g → Integrable g μ →
      Tendsto (fun r => (∫ x, g (U r x) * w r x ∂μ) -
        (∫ x, g x ∂μ) * (∫ x, w r x ∂μ)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_arxiv_2411_07234_R1_H2_R1.H2 := by
  intro hevent hdense X A _ _ _ _ μ _ T hT hmix k hk d hrect a ha g hg hgb i f hf
  classical
  let U r := (T : X → X)^[d r i]
  let w r x := ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x))
  have hU r : MeasurePreserving (U r) μ μ := hT.iterate _
  have hw r : Measurable (w r) := by
    apply Finset.measurable_prod
    intro j hj
    exact (measurable_of_finite (f j)).comp (ha.comp (T.measurable.iterate _))
  have hwb r x : ‖w r x‖ ≤ 1 := by
    simp only [Real.norm_eq_abs, w, Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hf j _)
  have hle := tail_le μ T a
  change Measurable[tail μ T a] g at hg
  have hgi := OMA.R_arxiv_2411_07234_R1_H2_R1.real_integrable_bound μ (hg.mono hle le_rfl) 1
    (fun x => by rw [abs_of_nonneg (hgb x).1]; exact (hgb x).2)
  let J := Finset.univ.erase i
  let b (r : ℕ) (x : X) (j : J) := a ((T^[d r j]) x)
  let c (z : J → A) := ∏ j : J, f j (z j)
  have hB r (z : J → A) :
      (b r) ⁻¹' {z} = ⋂ j : J, (T^[d r j]) ⁻¹' (a ⁻¹' {z j}) := by
    ext x
    simp [b, funext_iff]
  have hmB r z : MeasurableSet ((b r) ⁻¹' {z}) := by
    rw [hB]
    exact MeasurableSet.iInter fun j =>
      ((measurableSet_singleton (z j)).preimage ha).preimage (T.measurable.iterate _)
  have he s (hs : MeasurableSet[tail μ T a] s) :
      Tendsto (fun r =>
        (∫ x, s.indicator (fun _ => (1 : ℝ)) (U r x) * w r x ∂μ) -
          (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ) * (∫ x, w r x ∂μ)) atTop (𝓝 0) := by
    by_cases ht : μ s = 0 ∨ μ s = 1
    · have hzero r := indicator_correlation_of_trivial μ (hle s hs) ht (hU r) (w r)
      simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    push Not at ht
    have hsep := separated_of_pairs μ T hT hk d hrect (hle s hs) ht.1 ht.2
    let v r x := s.indicator (fun _ => (1 : ℝ)) (U r x)
    have hv r : Measurable (v r) :=
      (measurable_const.indicator (hle s hs)).comp (hU r).measurable
    have hvb r x : ‖v r x‖ ≤ 1 := by
      by_cases hx : U r x ∈ s <;> simp [v, Set.indicator, hx]
    have hz z := hevent X A μ T hT hmix k hk d hrect a ha s hs ht.1 ht.2 hsep i z
    have ht := fiber_expansion μ b hmB c v hv hvb (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ)
      (fun z => by simpa only [hB] using hz z)
    have hw_eq r x : c (b r x) = w r x :=
      Finset.prod_coe_sort J (fun j => f j (a ((T^[d r j]) x)))
    simpa only [hw_eq] using ht
  have hh := hdense X μ (tail μ T a) hle U hU w hw hwb he g hg hgi
  convert hh using 1
  funext r
  change (∫ x, (g (U r x) - ∫ y, g y ∂μ) * w r x ∂μ) =
    (∫ x, g (U r x) * w r x ∂μ) - (∫ x, g x ∂μ) * (∫ x, w r x ∂μ)
  have hwint : Integrable (w r) μ :=
    Integrable.of_bound (hw r).aestronglyMeasurable 1 (Eventually.of_forall (hwb r))
  simp only [sub_mul]
  rw [integral_sub, integral_const_mul]
  · apply ((hU r).integrable_comp_of_integrable hgi).mul_bdd
    · exact (hw r).aestronglyMeasurable
    · exact Eventually.of_forall (hwb r)
  · exact hwint.const_mul _

end OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R2
