import OMAStatements.S_mo_208638

open OMA.S_mo_208638 MeasureTheory

namespace P208638

instance : PolishSpace Cantor := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace Cantor :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable
  infer_instance

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

/-- flip the digit p -/
def flip (p : ℕ) (x : Cantor) : Cantor := fun n => if n = p then !(x n) else x n

theorem flip_flip (k : ℕ) (x : Cantor) : flip k (flip k x) = x := by
  funext n
  by_cases h : n = k <;> simp [flip, h]

theorem continuous_flip (k : ℕ) : Continuous (flip k) := by
  refine continuous_pi fun n => ?_
  by_cases h : n = k
  · simp only [flip, h, if_true]
    exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply _)
  · simp only [flip, h, if_false]
    exact continuous_apply _

def flipH (k : ℕ) : Cantor ≃ₜ Cantor where
  toFun := flip k
  invFun := flip k
  left_inv := flip_flip k
  right_inv := flip_flip k
  continuous_toFun := continuous_flip k
  continuous_invFun := continuous_flip k

theorem map_flip (k : ℕ) : coin.map (flip k) = coin := by
  let f : (n : ℕ) → Bool → Bool := fun n => if n = k then Bool.not else id
  have h1 : flip k = fun x n => f n (x n) := by
    funext x n
    by_cases h : n = k <;> simp [flip, f, h]
  rw [h1]
  unfold coin
  rw [Measure.infinitePi_map_pi _ (fun n => measurable_of_finite (f n))]
  congr 1
  funext n
  by_cases h : n = k
  · simp only [f, h, if_true]
    refine Measure.ext_of_singleton fun b => ?_
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
    have : Bool.not ⁻¹' {b} = {!b} := by
      ext c; cases b <;> cases c <;> simp
    rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp
  · simp only [f, h, if_false]
    exact Measure.map_id

theorem null_of_flips {G : Set Cantor} (hG : MeasurableSet G) (p : ℕ → ℕ)
    (h : ∀ k l, k ≠ l → ∀ x, flip (p k) x ∈ G → flip (p l) x ∉ G) : coin G = 0 := by
  have h1 : ∀ k, coin (flip (p k) ⁻¹' G) = coin G := by
    intro k
    rw [← Measure.map_apply (continuous_flip _).measurable hG, map_flip]
  have h2 : Pairwise (Function.onFun Disjoint fun k => flip (p k) ⁻¹' G) := by
    intro k l hkl
    exact Set.disjoint_left.2 fun x hx hy => h k l hkl x hx hy
  by_contra hne
  have h3 := measure_iUnion (μ := coin) h2 fun k => (continuous_flip (p k)).measurable hG
  simp only [h1] at h3
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at h3
  exact measure_ne_top coin _ h3

theorem meagre_of_flips {G : Set Cantor} (hG : MeasurableSet G)
    (h : ∀ m, ∃ p, m < p ∧ ∀ x ∈ G, flip p x ∉ G) : IsMeagre G := by
  obtain ⟨u, hu, hGu⟩ := hG.baireMeasurableSet.residualEq_isOpen
  rcases u.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have h1 : ∀ᶠ y in residual Cantor, y ∉ G := by
      filter_upwards [hGu] with y hy hy'
      exact (hy.mp hy' : y ∈ (∅ : Set Cantor))
    exact h1
  · exfalso
    obtain ⟨I, v, hv, hI⟩ := isOpen_pi_iff.1 hu x hx
    obtain ⟨k, hkI, hk'⟩ := h (I.sup id)
    have hk : ∀ i ∈ I, i ≠ k := by
      intro i hi he
      have : i ≤ I.sup id := Finset.le_sup (f := id) hi
      omega
    let W : Set Cantor := (I : Set ℕ).pi v
    have hW : IsOpen W := isOpen_set_pi I.finite_toSet fun i hi => (hv i hi).1
    have hWx : x ∈ W := fun i hi => (hv i hi).2
    have hWf : ∀ y ∈ W, flip k y ∈ W := by
      intro y hy i hi
      have := hk i hi
      simp only [flip, this, if_false]
      exact hy i hi
    have h1 : ∀ᶠ y in residual Cantor, y ∈ W → y ∈ G := by
      filter_upwards [hGu] with y hy hy'
      exact hy.mpr (hI hy')
    have h2 : ∀ᶠ y in residual Cantor, flip k y ∈ W → flip k y ∈ G := by
      have h3 : Filter.Tendsto (flipH k) (residual Cantor) (residual Cantor) :=
        tendsto_residual_of_isOpenMap (flipH k).continuous (flipH k).isOpenMap
      exact h3.eventually h1
    obtain ⟨y, hyW, hy1, hy2⟩ :=
      (dense_of_mem_residual (h1.and h2)).inter_open_nonempty W hW ⟨x, hWx⟩
    exact hk' y (hy1 hyW) (hy2 (hWf y hyW))

theorem even_flip_odd (k : ℕ) (x : Cantor) : even (flip (2 * k + 1) x) = even x := by
  funext n
  have : 2 * n ≠ 2 * k + 1 := by omega
  simp [even, flip, this]

theorem flip_ne {k l : ℕ} (h : k ≠ l) (x : Cantor) : flip k x k ≠ flip l x k := by
  simp [flip, h]

/-- sets on which the even half is constant or injective are small -/
theorem small {G : Set Cantor} (hG : MeasurableSet G)
    (h : (∃ z, ∀ x ∈ G, even x = z) ∨ Set.InjOn even G) : coin G = 0 ∧ IsMeagre G := by
  rcases h with ⟨z, hz⟩ | h
  · constructor
    · refine null_of_flips hG (fun k => 2 * k) fun k l hkl x h1 h2 => ?_
      have h3 := congrFun ((hz _ h1).trans (hz _ h2).symm) k
      exact flip_ne (k := 2 * k) (l := 2 * l) (by omega) x h3
    · refine meagre_of_flips hG fun m => ⟨2 * (m + 1), by omega, fun x h1 h2 => ?_⟩
      have h3 := congrFun ((hz _ h1).trans (hz _ h2).symm) (m + 1)
      simp [even, flip] at h3
  · constructor
    · refine null_of_flips hG (fun k => 2 * k + 1) fun k l hkl x h1 h2 => ?_
      have h3 := h h1 h2 (by rw [even_flip_odd, even_flip_odd])
      exact flip_ne (k := 2 * k + 1) (l := 2 * l + 1) (by omega) x (congrFun h3 _)
    · refine meagre_of_flips hG fun m => ⟨2 * m + 1, by omega, fun x h1 h2 => ?_⟩
      have h3 := congrFun (h h2 h1 (even_flip_odd m x)) (2 * m + 1)
      simp [flip] at h3

theorem measurable_even : Measurable even :=
  measurable_pi_iff.2 fun n => measurable_pi_apply (2 * n)

theorem intermediate {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] {J : Set (Set X)} (hJ : IsSigmaIdeal J) {B : Set X} {g : X → Cantor}
    (h : AddsCohen J B g ∨ AddsRandom J B g) : Intermediate J B (even ∘ g) := by
  have hg : Measurable g := h.elim (fun h => h.1) (fun h => h.1)
  have hsm : ∀ G : Set Cantor, MeasurableSet G →
      ((∃ z, ∀ x ∈ G, even x = z) ∨ Set.InjOn even G) → B ∩ g ⁻¹' G ∈ J := by
    intro G hG h1
    rcases h with h | h
    · exact h.2 G (small hG h1).2
    · exact h.2 G (small hG h1).1
  refine ⟨measurable_even.comp hg, fun C hCB hC => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz⟩
    refine hC.2 (hJ.mono _ _ ?_ (hsm (even ⁻¹' {z}) (measurable_even (measurableSet_singleton z))
      (Or.inl ⟨z, fun x hx => hx⟩)))
    exact fun x hx => ⟨hCB hx, hz x hx⟩
  · intro hinj
    have hgi : Set.InjOn g C := fun x hx y hy hxy => hinj hx hy (congrArg even hxy)
    have hGm : MeasurableSet (g '' C) := hC.1.image_of_measurable_injOn hg hgi
    refine hC.2 (hJ.mono _ _ ?_ (hsm (g '' C) hGm (Or.inr ?_)))
    · exact fun x hx => ⟨hCB hx, x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact congrArg g (hinj hx hy hxy)

theorem not_minimal {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] {J : Set (Set X)} (hJ : IsSigmaIdeal J) {B : Set X} {g : X → Cantor}
    (h : AddsCohen J B g ∨ AddsRandom J B g) (hB : Cond J B) : ¬ AddsMinimal J := by
  intro hm
  obtain ⟨h1, h2⟩ := intermediate hJ h
  obtain ⟨C, hCB, hC, h3 | h3⟩ := hm B hB _ h1
  · exact (h2 C hCB hC).1 h3
  · exact (h2 C hCB hC).2 h3

end P208638

theorem OMA.solution : type_of% @OMA.S_mo_208638.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ _ _ _ J hJ B g h
    exact ⟨P208638.intermediate hJ h, P208638.not_minimal hJ h⟩
  · intro hP X _ _ _ _ J hJ
    obtain ⟨B, g, hB, h⟩ := hP X J hJ
    exact P208638.not_minimal hJ.ideal h hB
  · refine P208638.not_minimal (B := Set.univ) (g := id) ⟨IsMeagre.empty, fun s t h ht => ht.mono h,
      fun s hs => isMeagre_iUnion hs⟩ (Or.inl ⟨measurable_id, fun N hN => ?_⟩)
      ⟨MeasurableSet.univ, ?_⟩
    · simpa using hN
    · intro h
      have h1 : (∅ : Set Cantor) ∈ residual Cantor := by
        have h2 : (Set.univ : Set Cantor)ᶜ ∈ residual Cantor := h
        rwa [Set.compl_univ] at h2
      exact (dense_of_mem_residual h1).nonempty.ne_empty rfl
  · refine P208638.not_minimal (B := Set.univ) (g := id) ⟨measure_empty, fun s t h ht =>
      measure_mono_null h ht, fun s hs => measure_iUnion_null hs⟩
      (Or.inr ⟨measurable_id, fun N hN => ?_⟩) ⟨MeasurableSet.univ, ?_⟩
    · simpa using hN
    · intro h
      have h1 : coin Set.univ = 0 := h
      rw [measure_univ] at h1
      exact one_ne_zero h1
