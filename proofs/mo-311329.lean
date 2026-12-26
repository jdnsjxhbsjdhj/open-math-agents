import OMAStatements.S_mo_311329

open OMA.S_mo_311329

namespace P311329

open MeasureTheory

variable {B : Set (ℝ × ℝ → ℝ)}

theorem gen_sub (x : ℝ) : IsSubmodel B (Gen B x) :=
  ⟨⟨x, fun _ _ h => h⟩, fun F hF y hy z hz I hI hx => hI.2 F hF y (hy I hI hx) z (hz I hI hx)⟩

theorem gen_le {x : ℝ} {I : Set ℝ} (hI : IsSubmodel B I) (hx : x ∈ I) : Gen B x ⊆ I :=
  fun _ hy => hy I hI hx

theorem self_mem (x : ℝ) : x ∈ Gen B x := fun _ _ h => h

/-- The functions given by terms of bounded depth. -/
def T (B : Set (ℝ × ℝ → ℝ)) : ℕ → Set (ℝ → ℝ)
  | 0 => {id}
  | n + 1 => T B n ∪ (fun p : (ℝ × ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) => fun x => p.1 (p.2.1 x, p.2.2 x)) ''
      (B ×ˢ (T B n ×ˢ T B n))

theorem T_countable (hB : B.Countable) (n : ℕ) : (T B n).Countable := by
  induction n with
  | zero => exact Set.countable_singleton _
  | succ n ih => exact ih.union ((hB.prod (ih.prod ih)).image _)

theorem T_measurable (hB : ∀ F ∈ B, Measurable F) (n : ℕ) : ∀ t ∈ T B n, Measurable t := by
  induction n with
  | zero =>
    rintro t rfl
    exact measurable_id
  | succ n ih =>
    rintro t (ht | ⟨⟨F, s, r⟩, ⟨hF, hs, hr⟩, rfl⟩)
    · exact ih t ht
    · exact (hB F hF).comp ((ih s hs).prodMk (ih r hr))

theorem T_mono : Monotone (T B) := monotone_nat_of_le_succ fun _ => Set.subset_union_left

theorem gen_terms {x y : ℝ} (hy : y ∈ Gen B x) : ∃ t ∈ ⋃ n, T B n, t x = y := by
  refine hy {y | ∃ t ∈ ⋃ n, T B n, t x = y} ⟨⟨x, id, Set.mem_iUnion.2 ⟨0, rfl⟩, rfl⟩, ?_⟩
    ⟨id, Set.mem_iUnion.2 ⟨0, rfl⟩, rfl⟩
  rintro F hF _ ⟨s, hs, rfl⟩ _ ⟨r, hr, rfl⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hr
  refine ⟨fun x => F (s x, r x), Set.mem_iUnion.2 ⟨max n m + 1, Or.inr ?_⟩, rfl⟩
  exact ⟨(F, s, r), ⟨hF, T_mono (le_max_left _ _) hn, T_mono (le_max_right _ _) hm⟩, rfl⟩

theorem null_graph {t : ℝ → ℝ} (ht : Measurable t) :
    (volume : Measure (ℝ × ℝ)) {p | t p.1 = p.2} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | t p.1 = p.2} :=
    measurableSet_eq_fun (ht.comp measurable_fst) measurable_snd
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  refine Filter.Eventually.of_forall fun x => ?_
  have h : Prod.mk x ⁻¹' {p : ℝ × ℝ | t p.1 = p.2} = {t x} := by
    ext y
    simp [eq_comm]
  show volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | t p.1 = p.2}) = 0
  rw [h]
  exact Real.volume_singleton

theorem shear (q : ℝ) : MeasurePreserving (fun p : ℝ × ℝ => (p.1, q * p.1 + p.2))
    (volume : Measure (ℝ × ℝ)) volume := by
  rw [Measure.volume_eq_prod]
  refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun a b => q * a + b) ?_ ?_
  · exact ((measurable_fst.const_mul q).add measurable_snd)
  · exact Filter.Eventually.of_forall fun a => (measurePreserving_add_left volume (q * a)).map_eq

theorem null_shear {t : ℝ → ℝ} (ht : Measurable t) (q : ℝ) :
    ∀ᵐ c : ℝ × ℝ, t (q * c.1 + c.2) ≠ c.1 := by
  have hm : MeasurableSet {p : ℝ × ℝ | t p.1 = p.2} :=
    measurableSet_eq_fun (ht.comp measurable_fst) measurable_snd
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have h := (hsw.comp (shear q)).measure_preimage hm.nullMeasurableSet
  rw [null_graph ht] at h
  rw [ae_iff]
  simpa using h

theorem extend (c : ℝ × ℝ) (I : Set ℝ) (hI : Omits B c I) :
    ∃ J, I ⊆ J ∧ Maximal (Omits B c) J := by
  refine zorn_subset_nonempty {I | Omits B c I} ?_ I hI
  intro C hC hch hne
  obtain ⟨I0, hI0⟩ := hne
  refine ⟨⋃₀ C, ⟨⟨?_, ?_⟩, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
  · obtain ⟨x, hx⟩ := (hC hI0).1.1
    exact ⟨x, I0, hI0, hx⟩
  · rintro F hF x ⟨I1, h1, hx⟩ y ⟨I2, h2, hy⟩
    rcases hch.total h1 h2 with h | h
    · exact ⟨I2, h2, (hC h2).1.2 F hF x (h hx) y hy⟩
    · exact ⟨I1, h1, (hC h1).1.2 F hF x hx y (h hy)⟩
  · rintro ⟨⟨I1, h1, hx⟩, ⟨I2, h2, hy⟩⟩
    rcases hch.total h1 h2 with h | h
    · exact (hC h2).2 ⟨h hx, hy⟩
    · exact (hC h1).2 ⟨hx, h hy⟩

theorem solve_two (ha : (fun p : ℝ × ℝ => p.1 + p.2) ∈ B)
    (hm : (fun p : ℝ × ℝ => p.1 * p.2) ∈ B) (hc : ∀ q : ℚ, (fun _ : ℝ × ℝ => (q : ℝ)) ∈ B)
    {q r : ℚ} (hqr : q ≠ r) {a b : ℝ} {I : Set ℝ} (hI : IsSubmodel B I)
    (h1 : (q : ℝ) * a + b ∈ I) (h2 : (r : ℝ) * a + b ∈ I) : a ∈ I ∧ b ∈ I := by
  have add : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I := hI.2 _ ha
  have mul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := hI.2 _ hm
  have cst : ∀ s : ℚ, (s : ℝ) ∈ I := fun s => hI.2 _ (hc s) _ h1 _ h1
  have hne : (q : ℝ) - r ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hqr)
  have h3 : a ∈ I := by
    have h4 := mul _ (cst (q - r)⁻¹) _ (add _ h1 _ (mul _ (cst (-1)) _ h2))
    have h5 : ((((q - r)⁻¹ : ℚ)) : ℝ) * ((q : ℝ) * a + b + ((-1 : ℚ) : ℝ) * ((r : ℝ) * a + b))
        = a := by
      push_cast
      field_simp
      ring
    rwa [h5] at h4
  refine ⟨h3, ?_⟩
  have h4 := add _ h1 _ (mul _ (cst (-q)) _ h3)
  have h5 : (q : ℝ) * a + b + ((-q : ℚ) : ℝ) * a = b := by
    push_cast
    ring
  rwa [h5] at h4

end P311329

open P311329 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_311329.main := by
  intro B hB hBm ha hm hc
  refine ⟨extend, ?_⟩
  have h1 : ∀ᵐ c : ℝ × ℝ, ∀ q : ℚ, ∀ t ∈ ⋃ n, T B n, t ((q : ℝ) * c.1 + c.2) ≠ c.1 := by
    rw [ae_all_iff]
    intro q
    rw [ae_ball_iff (Set.countable_iUnion fun n => T_countable hB n)]
    intro t ht
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ht
    exact null_shear (T_measurable hBm n t hn) q
  filter_upwards [h1] with c hcq
  have hom : ∀ q : ℚ, Omits B c (Gen B ((q : ℝ) * c.1 + c.2)) := by
    intro q
    refine ⟨gen_sub _, ?_⟩
    rintro ⟨h2, -⟩
    obtain ⟨t, ht, h3⟩ := gen_terms h2
    exact hcq q t ht h3
  have htwo : ∀ q r : ℚ, q ≠ r → ∀ I, IsSubmodel B I → Gen B ((q : ℝ) * c.1 + c.2) ⊆ I →
      Gen B ((r : ℝ) * c.1 + c.2) ⊆ I → c.1 ∈ I ∧ c.2 ∈ I := by
    intro q r hqr I hI h2 h3
    exact solve_two ha hm hc hqr hI (h2 (self_mem _)) (h3 (self_mem _))
  refine ⟨fun q => (q : ℝ) * c.1 + c.2, hom, htwo, ?_, ?_⟩
  · choose J hJ1 hJ2 using fun q => extend c _ (hom q)
    refine ⟨J, ?_, fun q => ⟨hJ1 q, hJ2 q⟩⟩
    intro q r hqr
    by_contra hne
    refine (hJ2 q).1.2 (htwo q r hne (J q) (hJ2 q).1.1 (hJ1 q) ?_)
    rw [hqr]
    exact hJ1 r
  · rintro ⟨J, hJ, hmax⟩
    exact hJ.2 (htwo 0 1 zero_ne_one J hJ.1 (hmax _ (hom 0)) (hmax _ (hom 1)))
