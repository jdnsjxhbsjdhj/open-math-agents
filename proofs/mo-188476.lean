import OMAStatements.S_mo_188476
open OMA.S_mo_188476
open MeasureTheory Set Cardinal Filter

/-- A family of functions that eventually avoids every slalom of width `2 ^ n`. -/
def SlalomAvoid (F : Set (ℕ → ℕ)) : Prop :=
  ∀ σ : ℕ → Finset ℕ, (∀ n, (σ n).card ≤ 2 ^ n) → ∃ f ∈ F, ∀ᶠ n in atTop, f n ∉ σ n

/-- Open sets, pairwise disjoint in `k`, inside each dyadic interval of length `2⁻ⁿ`. -/
def Sb (n k : ℕ) : Set ℝ :=
  ⋃ j : ℤ, Ioo ((j + 1 - (1 / 2 : ℝ) ^ k) / 2 ^ n) ((j + 1 - (1 / 2 : ℝ) ^ (k + 1)) / 2 ^ n)

/-- The closed pieces of the meagre set `⋃ k, Kc f k`. -/
def Kc (f : ℕ → ℕ) (k : ℕ) : Set ℝ := ⋂ n ≥ k, (Sb n (f n))ᶜ

/-! ### Slaloms -/

theorem slalomAvoid_univ : SlalomAvoid univ := by
  intro σ _
  choose f hf using fun n => Infinite.exists_notMem_finset (σ n)
  exact ⟨f, mem_univ _, Eventually.of_forall hf⟩

theorem slalom_uncountable (F : Set (ℕ → ℕ)) (hF : SlalomAvoid F) : ¬ F.Countable := by
  intro hc
  have hne : F.Nonempty := by
    obtain ⟨f, hf, _⟩ := hF (fun _ => ∅) (fun n => by simp)
    exact ⟨f, hf⟩
  obtain ⟨e, rfl⟩ := hc.exists_eq_range hne
  obtain ⟨f, ⟨i, rfl⟩, hi⟩ := hF (fun n => (Finset.range (n + 1)).image (fun i => e i n))
    (fun n => Finset.card_image_le.trans (by
      rw [Finset.card_range]
      exact Nat.lt_two_pow_self))
  obtain ⟨n, hn, hin⟩ := (hi.and (eventually_ge_atTop i)).exists
  exact hn (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hin), rfl⟩)

/-! ### The meagre sets -/

theorem Sb_open (n k : ℕ) : IsOpen (Sb n k) := isOpen_iUnion fun _ => isOpen_Ioo

theorem Kc_closed (f : ℕ → ℕ) (k : ℕ) : IsClosed (Kc f k) :=
  isClosed_biInter fun n _ => (Sb_open n (f n)).isClosed_compl

theorem Sb_near (n k : ℕ) (x : ℝ) : ∃ y ∈ Sb n k, |y - x| ≤ (1 / 2 : ℝ) ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have ha : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have ha1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hfl := Int.floor_le (x * 2 ^ n)
  have hfu := Int.lt_floor_add_one (x * 2 ^ n)
  refine ⟨((⌊x * 2 ^ n⌋ : ℝ) + 1 - 3 / 4 * (1 / 2 : ℝ) ^ k) / 2 ^ n,
    mem_iUnion.2 ⟨⌊x * 2 ^ n⌋, ?_, ?_⟩, ?_⟩
  · apply div_lt_div_of_pos_right _ h2
    linarith
  · apply div_lt_div_of_pos_right _ h2
    rw [pow_succ]
    linarith
  · have hx : x = x * 2 ^ n / 2 ^ n := by field_simp
    have h1 : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := by rw [div_pow, one_pow]
    rw [h1]
    nth_rewrite 2 [hx]
    rw [← sub_div, abs_div, abs_of_pos h2]
    apply div_le_div_of_nonneg_right _ h2.le
    rw [abs_le]
    constructor <;> linarith

theorem Zc_meagre (f : ℕ → ℕ) : IsMeagre (⋃ k, Kc f k) := by
  refine isMeagre_iUnion fun k => ?_
  refine residual_of_dense_open (Kc_closed f k).isOpen_compl ?_
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨y, hy, hyx⟩ := Sb_near (max N k) (f (max N k)) x
  refine ⟨y, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    exact (hyx.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left N k))).trans_lt hN
  · intro hK
    exact (mem_iInter₂.1 hK (max N k) (le_max_right N k)) hy

theorem Sb_floor {n k : ℕ} {x : ℝ} (hx : x ∈ Sb n k) :
    (1 / 2 : ℝ) ^ (k + 1) < (⌊x * 2 ^ n⌋ : ℝ) + 1 - x * 2 ^ n ∧
      (⌊x * 2 ^ n⌋ : ℝ) + 1 - x * 2 ^ n < (1 / 2 : ℝ) ^ k := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have ha : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  have ha1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨j, h3, h4⟩ := mem_iUnion.1 hx
  rw [div_lt_iff₀ h2] at h3
  rw [lt_div_iff₀ h2] at h4
  have hj : ⌊x * 2 ^ n⌋ = j := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rw [hj]
  constructor <;> linarith

theorem Sb_lt_false {n k l : ℕ} (h : k < l) {x : ℝ} (hk : x ∈ Sb n k) (hl : x ∈ Sb n l) :
    False := by
  have h1 := (Sb_floor hk).1
  have h2 := (Sb_floor hl).2
  have h3 : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  linarith

theorem Sb_disjoint (n : ℕ) : Pairwise (Function.onFun Disjoint (Sb n)) := by
  intro k l hkl
  refine Set.disjoint_left.2 fun x hk hl => ?_
  rcases lt_or_gt_of_ne hkl with h | h
  · exact Sb_lt_false h hk hl
  · exact Sb_lt_false h hl hk

/-! ### Borel-Cantelli -/

theorem bc_null (m : Measure ℝ) (s : ℕ → Set ℝ)
    (h : ∀ᶠ n in atTop, m (s n) ≤ 2 * (2⁻¹ : ENNReal) ^ n) :
    m {x | ∃ᶠ n in atTop, x ∈ s n} = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hsum : ∑' n, m {x | N ≤ n ∧ x ∈ s n} ≠ ⊤ := by
    have hle : ∑' n, m {x | N ≤ n ∧ x ∈ s n} ≤ ∑' n, 2 * (2⁻¹ : ENNReal) ^ n := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      by_cases hn : N ≤ n
      · exact (measure_mono fun x hx => hx.2).trans (hN n hn)
      · simp [hn]
    refine ne_top_of_le_ne_top ?_ hle
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
  refine measure_mono_null ?_ (measure_setOfPred_frequently_eq_zero hsum)
  intro x hx
  exact (Frequently.and_eventually hx (eventually_ge_atTop N)).mono fun n hn => ⟨hn.2, hn.1⟩

theorem capture (F : Set (ℕ → ℕ)) (hF : SlalomAvoid F) (m : Measure ℝ) [IsProbabilityMeasure m] :
    ∃ f ∈ F, m (⋃ k, Kc f k)ᶜ = 0 := by
  have hpos : ∀ n : ℕ, (2⁻¹ : ENNReal) ^ n ≠ 0 := fun n =>
    pow_ne_zero n (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have hfin : ∀ n, {k | (2⁻¹ : ENNReal) ^ n ≤ m (Sb n k)}.Finite := fun n =>
    Measure.finite_const_le_meas_of_disjoint_iUnion m (pos_iff_ne_zero.2 (hpos n))
      (fun k => (Sb_open n k).measurableSet) (Sb_disjoint n) (measure_ne_top m _)
  obtain ⟨f, hf, hav⟩ := hF (fun n => (hfin n).toFinset) (fun n => by
    have h1 : ∑ k ∈ (hfin n).toFinset, m (Sb n k) ≤ m univ :=
      sum_measure_le_measure_univ (fun k _ => (Sb_open n k).measurableSet.nullMeasurableSet)
        (fun k _ l _ hkl => (Sb_disjoint n hkl).aedisjoint)
    have h2 : ((hfin n).toFinset.card : ENNReal) * (2⁻¹ : ENNReal) ^ n ≤ 1 := by
      rw [← nsmul_eq_mul, ← measure_univ (μ := m)]
      exact (Finset.card_nsmul_le_sum _ _ _ fun k hk => (hfin n).mem_toFinset.1 hk).trans h1
    generalize (hfin n).toFinset.card = c at h2 ⊢
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff
      (pow_ne_zero n two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul] at h2
    exact_mod_cast h2)
  refine ⟨f, hf, measure_mono_null ?_ (bc_null m (fun n => Sb n (f n)) ?_)⟩
  · intro x hx
    by_contra hcon
    obtain ⟨k, hk⟩ := eventually_atTop.1 (not_frequently.1 hcon)
    exact hx (mem_iUnion.2 ⟨k, mem_iInter₂.2 fun n hn => hk n hn⟩)
  · filter_upwards [hav] with n hn
    have h3 : m (Sb n (f n)) < (2⁻¹ : ENNReal) ^ n :=
      not_le.1 fun h => hn ((hfin n).mem_toFinset.2 h)
    refine h3.le.trans ?_
    rw [two_mul]
    exact le_self_add

/-! ### Small unions of closed sets -/

theorem exists_cover_enum : ∃ u : ℕ → Set ℝ, ∀ C U : Set ℝ, IsCompact C → IsOpen U → C ⊆ U →
    ∃ k, C ⊆ u k ∧ u k ⊆ U := by
  have hB := TopologicalSpace.isBasis_countableBasis ℝ
  obtain ⟨e, he⟩ := (TopologicalSpace.countable_countableBasis ℝ).exists_eq_range (by
    obtain ⟨v, hv, _⟩ := hB.exists_subset_of_mem_open (mem_univ (0 : ℝ)) isOpen_univ
    exact ⟨v, hv⟩)
  rw [he] at hB
  refine ⟨fun k => ⋃ i ∈ (Denumerable.eqv (Finset ℕ)).symm k, e i, fun C U hC hU hCU => ?_⟩
  obtain ⟨b, hb, hbf, hCb⟩ := hC.elim_finite_subcover_image (b := {i | e i ⊆ U}) (c := e)
    (fun i _ => hB.isOpen (mem_range_self i)) (fun x hx => by
      obtain ⟨_, ⟨i, rfl⟩, hxi, hiU⟩ := hB.exists_subset_of_mem_open (hCU hx) hU
      exact mem_iUnion₂.2 ⟨i, hiU, hxi⟩)
  refine ⟨Denumerable.eqv (Finset ℕ) hbf.toFinset, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hCb hx)
    refine mem_iUnion₂.2 ⟨i, ?_, hxi⟩
    rw [Equiv.symm_apply_apply]
    exact hbf.mem_toFinset.2 hi
  · refine iUnion₂_subset fun i hi => ?_
    rw [Equiv.symm_apply_apply] at hi
    exact hb (hbf.mem_toFinset.1 hi)

theorem null_union {ι : Type} (K : ι → Set ℝ) (hK : ∀ i, IsClosed (K i))
    (hι : ∀ F : Set (ℕ → ℕ), #F ≤ #ι → ¬ SlalomAvoid F) (m : Measure ℝ) [IsFiniteMeasure m]
    (h0 : ∀ i, m (K i) = 0) : m (⋃ i, K i) = 0 := by
  classical
  have hpos : ∀ n : ℕ, (2⁻¹ : ENNReal) ^ n ≠ 0 := fun n =>
    pow_ne_zero n (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have hC : ∀ n : ℕ, ∃ C : Set ℝ, IsCompact C ∧ m Cᶜ < (2⁻¹ : ENNReal) ^ n := fun n => by
    obtain ⟨C, _, hC, hm⟩ :=
      MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top m univ) (hpos n)
    exact ⟨C, hC, by rwa [compl_eq_univ_sdiff]⟩
  choose C hCc hCm using hC
  obtain ⟨u, hu⟩ := exists_cover_enum
  have hg : ∀ i n, ∃ k, K i ∩ C n ⊆ u k ∧
      m (u k) < (2⁻¹ : ENNReal) ^ n * (2⁻¹ : ENNReal) ^ n := fun i n => by
    have hz : m (K i ∩ C n) < (2⁻¹ : ENNReal) ^ n * (2⁻¹ : ENNReal) ^ n := by
      rw [measure_mono_null inter_subset_left (h0 i)]
      exact pos_iff_ne_zero.2 (mul_ne_zero (hpos n) (hpos n))
    obtain ⟨U, hKU, hU, hUm⟩ := Set.exists_isOpen_lt_of_lt _ _ hz
    obtain ⟨k, hk, hkU⟩ := hu _ U ((hCc n).inter_left (hK i)) hU hKU
    exact ⟨k, hk, (measure_mono hkU).trans_lt hUm⟩
  choose g hgK hgm using hg
  have hns := hι (range g) mk_range_le
  unfold SlalomAvoid at hns
  push Not at hns
  obtain ⟨σ, hσ, hcatch⟩ := hns
  let T : ℕ → Set ℝ := fun n =>
    (⋃ k ∈ σ n, {x | m (u k) < (2⁻¹ : ENNReal) ^ n * (2⁻¹ : ENNReal) ^ n ∧ x ∈ u k}) ∪ (C n)ᶜ
  refine measure_mono_null ?_ (bc_null m T (Eventually.of_forall fun n => ?_))
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hfr : ∃ᶠ n in atTop, g i n ∈ σ n := by
      simpa using hcatch (g i) (mem_range_self i)
    refine hfr.mono fun n hn => ?_
    by_cases hxC : x ∈ C n
    · exact Or.inl (mem_iUnion₂.2 ⟨g i n, hn, hgm i n, hgK i n ⟨hi, hxC⟩⟩)
    · exact Or.inr hxC
  · have h1 : m (⋃ k ∈ σ n, {x | m (u k) < (2⁻¹ : ENNReal) ^ n * (2⁻¹ : ENNReal) ^ n ∧ x ∈ u k})
        ≤ (2⁻¹ : ENNReal) ^ n := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      have h2 : ∀ k ∈ σ n,
          m {x | m (u k) < (2⁻¹ : ENNReal) ^ n * (2⁻¹ : ENNReal) ^ n ∧ x ∈ u k}
            ≤ (2⁻¹ : ENNReal) ^ n * (2⁻¹ : ENNReal) ^ n := fun k _ => by
        by_cases hk : m (u k) < (2⁻¹ : ENNReal) ^ n * (2⁻¹ : ENNReal) ^ n
        · exact (measure_mono fun x hx => hx.2).trans hk.le
        · simp [hk]
      refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
      rw [nsmul_eq_mul]
      have h3 : ((σ n).card : ENNReal) ≤ 2 ^ n := by exact_mod_cast hσ n
      calc ((σ n).card : ENNReal) * ((2⁻¹ : ENNReal) ^ n * (2⁻¹ : ENNReal) ^ n)
          ≤ 2 ^ n * ((2⁻¹ : ENNReal) ^ n * (2⁻¹ : ENNReal) ^ n) := mul_le_mul_left h3 _
        _ = (2⁻¹ : ENNReal) ^ n := by
          rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
    rw [two_mul]
    exact (measure_union_le _ _).trans (add_le_add h1 (hCm n).le)

theorem closed_union_ae {ι : Type} (K : ι → Set ℝ) (hK : ∀ i, IsClosed (K i))
    (hι : ∀ F : Set (ℕ → ℕ), #F ≤ #ι → ¬ SlalomAvoid F) (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ S : Set ι, S.Countable ∧ m ((⋃ i, K i) \ ⋃ i ∈ S, K i) = 0 := by
  let A : Set ENNReal := {r | ∃ S : Set ι, S.Countable ∧ m (⋃ i ∈ S, K i) = r}
  have hAne : A.Nonempty := ⟨_, ∅, countable_empty, rfl⟩
  obtain ⟨r, _, hr, hrA⟩ := exists_seq_tendsto_sSup hAne (OrderTop.bddAbove A)
  choose S hS hSr using hrA
  have hSc : (⋃ n, S n).Countable := countable_iUnion hS
  have hsup : sSup A ≤ m (⋃ i ∈ ⋃ n, S n, K i) := by
    refine le_of_tendsto' hr fun n => ?_
    rw [← hSr n]
    exact measure_mono (biUnion_subset_biUnion_left (subset_iUnion S n))
  refine ⟨⋃ n, S n, hSc, ?_⟩
  have hBm : MeasurableSet (⋃ i ∈ ⋃ n, S n, K i) :=
    MeasurableSet.biUnion hSc fun i _ => (hK i).measurableSet
  generalize hB : (⋃ i ∈ ⋃ n, S n, K i) = B at hsup hBm ⊢
  have hnull : ∀ i, m.restrict Bᶜ (K i) = 0 := fun i => by
    rw [Measure.restrict_apply' hBm.compl, ← sdiff_eq]
    have h1 : m (B ∪ K i) ≤ m B := by
      have hmem : m (B ∪ K i) ∈ A :=
        ⟨insert i (⋃ n, S n), hSc.insert i, by rw [biUnion_insert, hB, union_comm]⟩
      exact (le_sSup hmem).trans hsup
    rw [← union_sdiff_self, measure_union disjoint_sdiff_right
      ((hK i).measurableSet.diff hBm)] at h1
    by_contra hne
    exact absurd h1 (not_le.2 (ENNReal.lt_add_right (measure_ne_top m B) hne))
  have := null_union K hK hι (m.restrict Bᶜ) hnull
  rwa [Measure.restrict_apply' hBm.compl, ← sdiff_eq] at this


/-- A set lying between a null-measurable set and its union with a null set is null-measurable. -/
theorem h8_nullMeasurable_of_diff {m : Measure ℝ} {A B : Set ℝ} (hB : NullMeasurableSet B m)
    (hBA : B ⊆ A) (h : m (A \ B) = 0) : NullMeasurableSet A m := by
  rw [← union_sdiff_cancel hBA]
  exact hB.union (NullMeasurableSet.of_null h)

/-- If initial unions of the `Z y` are countable subunions modulo `m`, every union of fibres of the
least-index map is measurable modulo `m`. -/
theorem h8_core {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (Z : ι → Set ℝ)
    (hZ : ∀ x, MeasurableSet (Z x)) (ρ : ℝ → ι) (hρZ : ∀ p, p ∈ Z (ρ p))
    (hρmin : ∀ p x, p ∈ Z x → ρ p ≤ x) (m : Measure ℝ)
    (hsub : ∀ x, ∃ S : Set ι, S.Countable ∧ S ⊆ Iio x ∧
      m ((⋃ y ∈ Iio x, Z y) \ ⋃ y ∈ S, Z y) = 0)
    (x : ι) (hx : m (Z x)ᶜ = 0) (E : Set ι) :
    ∃ B, MeasurableSet B ∧ m (symmDiff (ρ ⁻¹' E) B) = 0 := by
  have hW : ∀ a, NullMeasurableSet (ρ ⁻¹' {a}) m := by
    intro a
    have he : ρ ⁻¹' {a} = Z a \ ⋃ y ∈ Iio a, Z y := by
      ext p
      constructor
      · intro hp
        have hp' : ρ p = a := hp
        refine ⟨hp' ▸ hρZ p, fun hmem => ?_⟩
        obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.1 hmem
        exact absurd (hρmin p b hpb) (not_le.2 (hp' ▸ hb))
      · rintro ⟨h1, h2⟩
        exact le_antisymm (hρmin p a h1)
          (not_lt.1 fun hlt => h2 (mem_iUnion₂.2 ⟨ρ p, hlt, hρZ p⟩))
    obtain ⟨S, hS, hSx, hS0⟩ := hsub a
    rw [he]
    exact (hZ a).nullMeasurableSet.diff (h8_nullMeasurable_of_diff
      (MeasurableSet.biUnion hS fun y _ => hZ y).nullMeasurableSet
      (biUnion_subset_biUnion_left hSx) hS0)
  have hT : ∀ a, ∃ T : Set ι, T.Countable ∧ m (Z a \ ρ ⁻¹' T) = 0 := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      obtain ⟨S, hS, hSx, hS0⟩ := hsub a
      have ih' : ∀ y, ∃ T : Set ι, y ∈ S → T.Countable ∧ m (Z y \ ρ ⁻¹' T) = 0 := by
        intro y
        by_cases hy : y ∈ S
        · obtain ⟨T, h⟩ := ih y (hSx hy)
          exact ⟨T, fun _ => h⟩
        · exact ⟨∅, fun h => absurd h hy⟩
      choose T hT using ih'
      refine ⟨insert a (⋃ y ∈ S, T y), (hS.biUnion fun y hy => (hT y hy).1).insert a, ?_⟩
      have h0 : m (⋃ y ∈ S, Z y \ ρ ⁻¹' T y) = 0 :=
        (measure_biUnion_null_iff hS).2 fun y hy => (hT y hy).2
      refine measure_mono_null (fun p hp => ?_) (measure_union_null hS0 h0)
      obtain ⟨hpa, hpT⟩ := hp
      have hne : ρ p ≠ a := fun h => hpT (Or.inl h)
      have hlt : ρ p < a := lt_of_le_of_ne (hρmin p a hpa) hne
      by_cases hpS : p ∈ ⋃ y ∈ S, Z y
      · obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 hpS
        exact Or.inr (mem_iUnion₂.2 ⟨y, hy, hpy, fun h =>
          hpT (Or.inr (mem_iUnion₂.2 ⟨y, hy, h⟩))⟩)
      · exact Or.inl ⟨mem_iUnion₂.2 ⟨ρ p, hlt, hρZ p⟩, hpS⟩
  obtain ⟨T, hTc, hT0⟩ := hT x
  have hN : NullMeasurableSet (ρ ⁻¹' (E ∩ T)) m := by
    have he : ρ ⁻¹' (E ∩ T) = ⋃ y ∈ E ∩ T, ρ ⁻¹' {y} := by
      ext p
      simp
    rw [he]
    exact NullMeasurableSet.biUnion (hTc.mono inter_subset_right) fun y _ => hW y
  have hA : NullMeasurableSet (ρ ⁻¹' E) m := by
    refine h8_nullMeasurable_of_diff hN (preimage_mono inter_subset_left) ?_
    refine measure_mono_null (fun p hp => ?_) (measure_union_null hx hT0)
    by_cases hpx : p ∈ Z x
    · exact Or.inr ⟨hpx, fun h => hp.2 ⟨hp.1, h⟩⟩
    · exact Or.inl hpx
  obtain ⟨B, -, hB, hBA⟩ := hA.exists_measurable_superset_ae_eq
  exact ⟨B, hB, measure_symmDiff_eq_zero_iff.2 hBA.symm⟩

/-- Assembly of the answer from the capturing, additivity and partition statements. -/
theorem main_of_parts (Kc : (ℕ → ℕ) → ℕ → Set ℝ) (P : Set (ℕ → ℕ) → Prop) (hPu : P univ)
    (hclosed : ∀ f k, IsClosed (Kc f k))
    (hmeagre : ∀ f, IsMeagre (⋃ k, Kc f k))
    (hunc : ∀ F, P F → ¬ F.Countable)
    (hcap : ∀ F, P F → ∀ m : Measure ℝ, IsProbabilityMeasure m → ∃ f ∈ F, m (⋃ k, Kc f k)ᶜ = 0)
    (hadd : ∀ {ι : Type} (K : ι → Set ℝ), (∀ i, IsClosed (K i)) →
      (∀ F : Set (ℕ → ℕ), #F ≤ #ι → ¬ P F) → ∀ m : Measure ℝ, IsFiniteMeasure m →
      ∃ S : Set ι, S.Countable ∧ m ((⋃ i, K i) \ ⋃ i ∈ S, K i) = 0)
    (hefk : ∀ {ι : Type} (ρ : ℝ → ι), (∀ i, IsMeagre (ρ ⁻¹' {i})) →
      ∃ E : Set ι, ¬ HasBaireProperty (ρ ⁻¹' E)) :
    type_of% @OMA.S_mo_188476.main := by
  have key : ∃ A : Set ℝ, UniversallyMeasurable A ∧ ¬ HasBaireProperty A := by
    have hne : {c : Cardinal.{0} | ∃ F, P F ∧ #F = c}.Nonempty := ⟨_, univ, hPu, rfl⟩
    obtain ⟨F0, hF0, hk⟩ := csInf_mem hne
    have hsmall : ∀ F : Set (ℕ → ℕ), #F < #F0 → ¬ P F := fun F hF hPF =>
      have hle : sInf {c : Cardinal.{0} | ∃ F, P F ∧ #F = c} ≤ #F := csInf_le' ⟨F, hPF, rfl⟩
      absurd hF (not_lt.2 (hk.le.trans hle))
    have hinf : ℵ₀ < #F0 := by
      rw [← not_le, le_aleph0_iff_set_countable]
      exact hunc F0 hF0
    let ι : Type := (#F0).ord.ToType
    have hι : #ι = #F0 := by simp [ι, Cardinal.mk_toType]
    obtain ⟨e⟩ := Cardinal.eq.1 hι
    let Z : ι → Set ℝ := fun x => ⋃ k, Kc (e x) k
    have hZ : ∀ x, MeasurableSet (Z x) := fun x =>
      MeasurableSet.iUnion fun k => (hclosed (e x) k).measurableSet
    have hcapZ : ∀ m : Measure ℝ, IsProbabilityMeasure m → ∃ x, m (Z x)ᶜ = 0 := by
      intro m hm
      obtain ⟨f, hf, h⟩ := hcap F0 hF0 m hm
      refine ⟨e.symm ⟨f, hf⟩, ?_⟩
      simpa [Z] using h
    have hcov : ∀ p, ∃ x, p ∈ Z x := by
      intro p
      obtain ⟨x, hx⟩ := hcapZ (Measure.dirac p) inferInstance
      refine ⟨x, ?_⟩
      by_contra hp
      rw [Measure.dirac_apply' _ (hZ x).compl] at hx
      simp [Set.indicator, hp] at hx
    have hwf : WellFounded ((· < ·) : ι → ι → Prop) := wellFounded_lt
    let ρ : ℝ → ι := fun p => hwf.min {x | p ∈ Z x} (hcov p)
    have hρZ : ∀ p, p ∈ Z (ρ p) := fun p => hwf.min_mem {x | p ∈ Z x} (hcov p)
    have hρmin : ∀ p x, p ∈ Z x → ρ p ≤ x := fun p x h =>
      not_lt.1 (hwf.not_lt_min {x | p ∈ Z x} h)
    obtain ⟨E, hE⟩ := hefk ρ fun x => (hmeagre (e x)).mono fun p hp => by
      have hp' : ρ p = x := hp
      exact hp' ▸ hρZ p
    refine ⟨ρ ⁻¹' E, fun m hm => ?_, hE⟩
    obtain ⟨x, hx⟩ := hcapZ m hm
    refine h8_core Z hZ ρ hρZ hρmin m (fun a => ?_) x hx E
    have hcard : #(Iio a × ℕ) < #F0 := by
      rw [mk_prod, lift_id, lift_id]
      exact mul_lt_of_lt hinf.le (Cardinal.mk_Iio_toType_ord_lt a) (by simpa using hinf)
    obtain ⟨S, hS, hS0⟩ := hadd (fun q : Iio a × ℕ => Kc (e q.1) q.2)
      (fun q => hclosed _ _) (fun F hF => hsmall F (hF.trans_lt hcard)) m inferInstance
    refine ⟨(fun q : Iio a × ℕ => (q.1 : ι)) '' S, hS.image _, ?_, ?_⟩
    · rintro _ ⟨q, -, rfl⟩
      exact q.1.2
    · refine measure_mono_null (fun p hp => ?_) hS0
      obtain ⟨h1, h2⟩ := hp
      obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 h1
      obtain ⟨k, hk⟩ := mem_iUnion.1 hpy
      refine ⟨mem_iUnion.2 ⟨(⟨y, hy⟩, k), hk⟩, fun h => h2 ?_⟩
      obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨q.1, ⟨q, hq, rfl⟩, mem_iUnion.2 ⟨q.2, hpq⟩⟩
  refine ⟨key, ?_⟩
  obtain ⟨A, h1, h2⟩ := key
  exact ⟨A, h1, fun h => h2 (h ℝ id continuous_id)⟩


theorem h9_open_of_baire (A : Set ℝ) (hA : HasBaireProperty A) (hn : ¬ IsMeagre A) :
    ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ IsMeagre (U \ A) := by
  obtain ⟨U, hU, hm⟩ := hA
  refine ⟨U, hU, ?_, hm.mono fun x hx => Or.inr hx⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  exact hn (hm.mono fun x hx => Or.inl ⟨hx, by simp [hne]⟩)

/-- A map all of whose preimages have the Baire property is continuous on a dense Gδ set. -/
theorem h9_continuousOn (h : ℝ → ℝ) (hh : ∀ S : Set ℝ, HasBaireProperty (h ⁻¹' S)) :
    ∃ G : Set ℝ, IsGδ G ∧ Dense G ∧ ContinuousOn h G := by
  have hB := TopologicalSpace.isBasis_countableBasis ℝ
  have hc := (TopologicalSpace.countable_countableBasis ℝ).to_subtype
  choose O hO hm using hh
  have h1 : IsMeagre (⋃ b : TopologicalSpace.countableBasis ℝ,
      symmDiff (h ⁻¹' (b : Set ℝ)) (O b)) := isMeagre_iUnion fun b => hm b
  obtain ⟨G, hGs, hG, hGd⟩ := mem_residual.1 h1
  refine ⟨G, hG, hGd, fun x hx => ?_⟩
  rw [ContinuousWithinAt, hB.nhds_hasBasis.tendsto_right_iff]
  rintro b ⟨hb, hxb⟩
  have key : ∀ y ∈ G, (h y ∈ b ↔ y ∈ O b) := by
    intro y hy
    have h2 : y ∉ symmDiff (h ⁻¹' b) (O b) := fun h3 =>
      hGs hy (Set.mem_iUnion.2 ⟨⟨b, hb⟩, h3⟩)
    rw [Set.mem_symmDiff] at h2
    have h4 : y ∈ h ⁻¹' b ↔ h y ∈ b := Iff.rfl
    tauto
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((hO b).mem_nhds ((key x hx).1 hxb))] with y hy hy'
  exact (key y hy).2 hy'

/-- Splitting step of the Cantor scheme. -/
theorem h9_split (h : ℝ → ℝ) (hm : ∀ t, IsMeagre (h ⁻¹' {t})) (G : Set ℝ) (hG : G ∈ residual ℝ)
    (hc : ContinuousOn h G) (O : Set ℝ) (hO : IsOpen O) (hGO : G ⊆ O) (C : Set ℝ)
    (hC : (interior C).Nonempty) :
    ∃ D : Bool → Set ℝ, (∀ a, IsCompact (D a) ∧ (interior (D a)).Nonempty ∧ D a ⊆ C ∩ O) ∧
      ∀ x ∈ D true ∩ G, ∀ y ∈ D false ∩ G, h x ≠ h y := by
  have hGm : IsMeagre Gᶜ := by simpa [IsMeagre] using hG
  have hn : ¬ IsMeagre (interior C ∩ G) := fun h1 =>
    not_isMeagre_of_isOpen isOpen_interior hC ((h1.union hGm).mono fun x hx => by
      by_cases hxG : x ∈ G
      · exact Or.inl ⟨hx, hxG⟩
      · exact Or.inr hxG)
  obtain ⟨x, hx, hxG⟩ := nonempty_of_not_isMeagre hn
  have hy : ∃ y ∈ interior C ∩ G, h x ≠ h y := by
    by_contra hcon
    push Not at hcon
    exact hn ((hm (h x)).mono fun y hy => (hcon y hy).symm)
  obtain ⟨y, ⟨hy, hyG⟩, hxy⟩ := hy
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  have ball : ∀ z ∈ interior C ∩ G, ∀ W : Set ℝ, IsOpen W → h z ∈ W →
      ∃ K, IsCompact K ∧ (interior K).Nonempty ∧ K ⊆ C ∩ O ∧ ∀ w ∈ K ∩ G, h w ∈ W := by
    rintro z ⟨hz, hzG⟩ W hW hzW
    obtain ⟨N, hN, hzN, hNG⟩ := mem_nhdsWithin.1 (hc z hzG (hW.mem_nhds hzW))
    have hop : IsOpen (interior C ∩ O ∩ N) := (isOpen_interior.inter hO).inter hN
    obtain ⟨K, hK, hzK, hKs⟩ := exists_compact_subset hop ⟨⟨hz, hGO hzG⟩, hzN⟩
    exact ⟨K, hK, ⟨z, hzK⟩, fun w hw => ⟨interior_subset (hKs hw).1.1, (hKs hw).1.2⟩,
      fun w hw => hNG ⟨(hKs hw.1).2, hw.2⟩⟩
  obtain ⟨K, k1, k2, k3, k4⟩ := ball x ⟨hx, hxG⟩ U hU hxU
  obtain ⟨L, l1, l2, l3, l4⟩ := ball y ⟨hy, hyG⟩ V hV hyV
  refine ⟨fun a => if a then K else L, ?_, ?_⟩
  · rintro (_ | _)
    · exact ⟨l1, l2, l3⟩
    · exact ⟨k1, k2, k3⟩
  · intro p hp q hq hpq
    exact Set.disjoint_left.1 hUV (k4 p hp) (hpq ▸ l4 q hq)

/-- On a comeagre part of an open set, a map with meagre fibres has continuum many values. -/
theorem h9_cantor (h : ℝ → ℝ) (hm : ∀ t, IsMeagre (h ⁻¹' {t})) (G : Set ℝ) (hG : IsGδ G)
    (hGd : Dense G) (hc : ContinuousOn h G) (V : Set ℝ) (hV : IsOpen V) (hVn : V.Nonempty) :
    ∃ g : (ℕ → Bool) → ℝ, (∀ x, g x ∈ V ∩ G) ∧ Function.Injective (h ∘ g) := by
  obtain ⟨O, hO, rfl⟩ := isGδ_iff_eq_iInter_nat.1 hG
  have hGr : (⋂ n, O n) ∈ residual ℝ := mem_residual.2 ⟨_, subset_rfl, hG, hGd⟩
  obtain ⟨v, hv⟩ := hVn
  obtain ⟨K, hK, hvK, hKV⟩ := exists_compact_subset hV hv
  let P := {C : Set ℝ // IsCompact C ∧ (interior C).Nonempty}
  choose S hS1 hS2 using fun (n : ℕ) (C : P) =>
    h9_split h hm _ hGr hc (O n) (hO n) (Set.iInter_subset O n) C.1 C.2.2
  let D : List Bool → P := fun l => List.rec ⟨K, hK, ⟨v, hvK⟩⟩
    (fun a l ih => ⟨S l.length ih a, (hS1 l.length ih a).1, (hS1 l.length ih a).2.1⟩) l
  have hD : ∀ a l, (D (a :: l)).1 = S l.length (D l) a := fun a l => rfl
  have hne : ∀ x : ℕ → Bool, (⋂ n, (D (PiNat.res x n)).1).Nonempty := by
    intro x
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ ?_ ?_ ?_ ?_
    · intro n
      rw [PiNat.res_succ, hD]
      exact fun z hz => ((hS1 _ _ _).2.2 hz).1
    · exact fun n => (D _).2.2.mono interior_subset
    · exact (D (PiNat.res x 0)).2.1
    · exact fun n => (D _).2.1.isClosed
  choose g hg using hne
  have hg' : ∀ x n, g x ∈ (D (PiNat.res x n)).1 := fun x n => Set.mem_iInter.1 (hg x) n
  have hgG : ∀ x, g x ∈ ⋂ n, O n := by
    intro x
    refine Set.mem_iInter.2 fun n => ?_
    have h1 := hg' x (n + 1)
    rw [PiNat.res_succ, hD, PiNat.res_length] at h1
    exact ((hS1 _ _ _).2.2 h1).2
  refine ⟨g, fun x => ⟨hKV (hg' x 0), hgG x⟩, fun x y hxy => ?_⟩
  apply PiNat.res_injective
  ext n : 1
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := hg' x (n + 1)
    have h2 := hg' y (n + 1)
    rw [PiNat.res_succ, hD] at h1 h2
    rw [← ih] at h2
    rw [PiNat.res_succ, PiNat.res_succ, ← ih]
    have hxy' : h (g x) = h (g y) := hxy
    congr 1
    cases hx : x n <;> cases hy : y n <;> rw [hx] at h1 <;> rw [hy] at h2
    · exact (hS2 _ _ _ ⟨h2, hgG y⟩ _ ⟨h1, hgG x⟩ hxy'.symm).elim
    · exact (hS2 _ _ _ ⟨h1, hgG x⟩ _ ⟨h2, hgG y⟩ hxy').elim

/-- An injective choice from `κ` many sets of size at least `κ`. -/
theorem h9_choice {T ι : Type} (A : T → Set ι) (hA : ∀ t, #T ≤ #(A t)) :
    ∃ p : T → ι, Function.Injective p ∧ ∀ t, p t ∈ A t := by
  have he : #((#T).ord.ToType) = #T := by simp [Cardinal.mk_toType]
  obtain ⟨e⟩ := Cardinal.eq.1 he
  have hwf : WellFounded ((· < ·) : (#T).ord.ToType → (#T).ord.ToType → Prop) := wellFounded_lt
  have step : ∀ (w : (#T).ord.ToType) (f : ∀ y, y < w → ι),
      ∃ z ∈ A (e w), ∀ y (hy : y < w), f y hy ≠ z := by
    intro w f
    by_contra hcon
    push Not at hcon
    have h1 : A (e w) ⊆ Set.range fun y : Set.Iio w => f y.1 y.2 := fun z hz => by
      obtain ⟨y, hy, hyz⟩ := hcon z hz
      exact ⟨⟨y, hy⟩, hyz⟩
    have h2 : #(A (e w)) ≤ #(Set.Iio w) := (Cardinal.mk_le_mk_of_subset h1).trans Cardinal.mk_range_le
    exact absurd ((hA (e w)).trans h2) (not_le.2 (Cardinal.mk_Iio_toType_ord_lt w))
  choose F hF1 hF2 using step
  let q : (#T).ord.ToType → ι := hwf.fix F
  have hq : ∀ w, q w = F w fun y _ => q y := fun w => hwf.fix_eq F w
  have hlt : ∀ y w, y < w → q y ≠ q w := fun y w hyw => by
    rw [hq w]
    exact hF2 w (fun y _ => q y) y hyw
  refine ⟨fun t => q (e.symm t), ?_, fun t => ?_⟩
  · intro s t hst
    rcases lt_trichotomy (e.symm s) (e.symm t) with h1 | h1 | h1
    · exact (hlt _ _ h1 hst).elim
    · exact e.symm.injective h1
    · exact (hlt _ _ h1 hst.symm).elim
  · have h1 := hF1 (e.symm t) fun y _ => q y
    rw [← hq, e.apply_symm_apply] at h1
    exact h1

/-- Bernstein sets for a family of at most continuum many sets of size at least continuum. -/
theorem h9_bernstein {T ι : Type} (hT : #T ≤ 𝔠) (A : T → Set ι) (hA : ∀ t, 𝔠 ≤ #(A t)) :
    ∃ E : Set ι, ∀ t, (∃ z ∈ A t, z ∈ E) ∧ ∃ z ∈ A t, z ∉ E := by
  have h1 : #(T × Bool) ≤ 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum hT
      ((Cardinal.lt_aleph0_of_finite Bool).le.trans Cardinal.aleph0_le_continuum)
  obtain ⟨p, hp, hpA⟩ := h9_choice (fun t : T × Bool => A t.1) fun t => h1.trans (hA t.1)
  refine ⟨Set.range fun t => p (t, true), fun t =>
    ⟨⟨_, hpA (t, true), t, rfl⟩, _, hpA (t, false), ?_⟩⟩
  rintro ⟨s, hs⟩
  have := hp hs
  simp at this

/-- Emeryk, Frankiewicz and Kulpa: the line has no Kuratowski partition. -/
theorem efk {ι : Type} (ρ : ℝ → ι) (hρ : ∀ i, IsMeagre (ρ ⁻¹' {i})) :
    ∃ E : Set ι, ¬ HasBaireProperty (ρ ⁻¹' E) := by
  by_contra hcon
  push Not at hcon
  let σ : ι → ℝ := Function.invFun ρ
  have hσ : ∀ x, ρ (σ (ρ x)) = ρ x := fun x => Function.invFun_eq ⟨x, rfl⟩
  let h : ℝ → ℝ := fun x => σ (ρ x)
  have hhm : ∀ t, IsMeagre (h ⁻¹' {t}) := fun t => (hρ (ρ t)).mono fun x hx => by
    have hx' : h x = t := hx
    have : ρ (h x) = ρ x := hσ x
    rw [hx'] at this
    exact this.symm
  obtain ⟨G, hG, hGd, hGc⟩ := h9_continuousOn h fun S => hcon (σ ⁻¹' S)
  let T := {Q : Set ℝ // MeasurableSet Q ∧ 𝔠 ≤ #(ρ '' Q)}
  have hT : #T ≤ 𝔠 := by
    have h1 : #{Q : Set ℝ | MeasurableSet Q} ≤ 𝔠 := by
      have h2 := (TopologicalSpace.isBasis_countableBasis ℝ).borel_eq_generateFrom
      rw [BorelSpace.measurable_eq (α := ℝ), h2]
      exact MeasurableSpace.cardinal_measurableSet_le_continuum
        ((Cardinal.le_aleph0_iff_set_countable.2
          (TopologicalSpace.countable_countableBasis ℝ)).trans Cardinal.aleph0_le_continuum)
    exact (Cardinal.mk_le_mk_of_subset fun Q hQ => hQ.1).trans h1
  obtain ⟨E, hE⟩ := h9_bernstein hT (fun Q => ρ '' Q.1) fun Q => Q.2.2
  have big : ∀ V R : Set ℝ, IsOpen V → V.Nonempty → R ∈ residual ℝ →
      (∃ x ∈ V ∩ R, ρ x ∈ E) ∧ ∃ x ∈ V ∩ R, ρ x ∉ E := by
    intro V R hV hVn hR
    obtain ⟨D, hDs, hD, hDd⟩ := mem_residual.1
      (Filter.inter_mem hR (mem_residual.2 ⟨G, subset_rfl, hG, hGd⟩))
    obtain ⟨g, hg, hgi⟩ := h9_cantor h hhm D hD hDd
      (hGc.mono fun x hx => (hDs hx).2) V hV hVn
    have hc : 𝔠 ≤ #(ρ '' (V ∩ D)) := by
      have h1 : #(ℕ → Bool) = 𝔠 := by simp
      rw [← h1]
      refine Cardinal.mk_le_of_injective
        (f := fun x => (⟨ρ (g x), g x, hg x, rfl⟩ : ρ '' (V ∩ D))) fun x y hxy => hgi ?_
      exact congrArg σ (congrArg Subtype.val hxy)
    obtain ⟨⟨_, ⟨x, hx, rfl⟩, hxE⟩, _, ⟨y, hy, rfl⟩, hyE⟩ :=
      hE ⟨V ∩ D, hV.measurableSet.inter hD.measurableSet, hc⟩
    exact ⟨⟨x, ⟨hx.1, (hDs hx.2).1⟩, hxE⟩, y, ⟨hy.1, (hDs hy.2).1⟩, hyE⟩
  by_cases hm : IsMeagre (ρ ⁻¹' E)
  · obtain ⟨⟨x, hx, hxE⟩, -⟩ := big Set.univ _ isOpen_univ Set.univ_nonempty hm
    exact hx.2 hxE
  · obtain ⟨U, hU, hUn, hUm⟩ := h9_open_of_baire _ (hcon E) hm
    obtain ⟨-, x, hx, hxE⟩ := big U _ hU hUn hUm
    exact hx.2 ⟨hx.1, hxE⟩

theorem OMA.solution : type_of% @OMA.S_mo_188476.main :=
  main_of_parts Kc SlalomAvoid slalomAvoid_univ Kc_closed Zc_meagre slalom_uncountable
    (fun F hF m hm => capture F hF m)
    (fun K hK hι m hm => closed_union_ae K hK hι m)
    (fun ρ hρ => efk ρ hρ)
