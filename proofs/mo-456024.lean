import OMAStatements.S_mo_456024

/-!
# A wellordering of the reals lies outside every Lebesgue measurable pointclass, and a good one needs CH

Source: https://mathoverflow.net/questions/456024
Credit: @Kay0k1
-/

namespace Mo456024

open OMA.S_mo_456024
open MeasureTheory Cardinal

lemma core (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] {r : ℝ → ℝ → Prop} (hr : IsWellOrder ℝ r)
    {E : Set ℝ} (hE : ∀ S, MeasurableSet S → E ⊆ S → μ Sᶜ = 0) (h0 : ∀ y ∈ E, μ {x | r x y} = 0)
    (hW : NullMeasurableSet (graph r) (μ.prod μ)) : μ = 0 := by
  obtain ⟨W, -, hWm, hWe⟩ := hW.exists_measurable_superset_ae_eq
  have h1 : ∀ᵐ p ∂(μ.prod μ), (p ∈ W ↔ r p.1 p.2) := hWe.mem_iff
  have h2 : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ((x, y) ∈ W ↔ r x y) := Measure.ae_ae_of_ae_prod h1
  have h1' : ∀ᵐ p ∂(μ.prod μ), ((p.2, p.1) ∈ W ↔ r p.2 p.1) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, ((x, y) ∈ W ↔ r x y) := Measure.ae_ae_of_ae_prod h1'
  have key : ∀ (Q : ℝ → Prop) (T : Set ℝ), MeasurableSet T → (∀ᵐ x ∂μ, Q x) →
      (∀ x ∈ E, Q x → x ∈ T) → ∀ᵐ x ∂μ, x ∈ T := by
    intro Q T hT hQ h
    obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
    have h4 := hE (T ∪ N) (hT.union hN2) fun x hx => by
      by_cases hq : Q x
      · exact Or.inl (h x hx hq)
      · exact Or.inr (hN1 hq)
    rw [ae_iff]
    refine measure_mono_null (t := (T ∪ N)ᶜ ∪ N) ?_ (measure_union_null h4 hN3)
    intro x hx
    by_cases hxN : x ∈ N
    · exact Or.inr hxN
    · exact Or.inl fun h => h.elim hx hxN
  have hW0 : (μ.prod μ) (Prod.swap ⁻¹' W) = 0 := by
    have hm : MeasurableSet (Prod.swap ⁻¹' W : Set (ℝ × ℝ)) := measurable_swap hWm
    rw [Measure.measure_prod_null hm]
    refine key _ {y | μ (Prod.mk y ⁻¹' (Prod.swap ⁻¹' W)) = 0}
      (measurable_measure_prodMk_left hm (measurableSet_singleton 0)) h3 fun y hy hq => ?_
    change μ {x | (x, y) ∈ W} = 0
    rw [measure_congr (t := {x | r x y}) (by
      filter_upwards [hq] with x hx using propext hx)]
    exact h0 y hy
  have hW1 : (μ.prod μ) W = 0 := by
    have := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).measure_preimage
      hWm.nullMeasurableSet
    rw [← this]; exact hW0
  have hW2 : (μ.prod μ) Wᶜ = 0 := by
    rw [Measure.measure_prod_null hWm.compl]
    refine key _ {x | μ (Prod.mk x ⁻¹' Wᶜ) = 0}
      (measurable_measure_prodMk_left hWm.compl (measurableSet_singleton 0)) h2 fun x hx hq => ?_
    change μ {y | ¬ (x, y) ∈ W} = 0
    rw [measure_congr (t := {y | ¬ r x y}) (by
      filter_upwards [hq] with y hy using propext (not_congr hy))]
    refine measure_mono_null (t := {y | r y x} ∪ {x}) ?_
      (measure_union_null (h0 x hx) (measure_singleton x))
    intro y hy
    rcases trichotomous_of r x y with h | h | h
    · exact absurd h hy
    · exact Or.inr h.symm
    · exact Or.inl h
  have h5 : (μ.prod μ) Set.univ = 0 := by
    rw [← Set.union_compl_self W]; exact measure_union_null hW1 hW2
  rw [← Set.univ_prod_univ, Measure.prod_prod, mul_self_eq_zero] at h5
  exact Measure.measure_univ_eq_zero.1 h5

lemma sierp (r : ℝ → ℝ → Prop) (hr : IsWellOrder ℝ r) :
    ¬ NullMeasurableSet (graph r) volume := by
  intro hW
  by_cases h : ∀ a, volume {x | r x a} = 0
  · have := core volume hr (E := Set.univ)
      (fun S _ hS => by rw [Set.univ_subset_iff.1 hS]; simp) (fun y _ => h y) hW
    exact (NeZero.ne (volume : Measure ℝ)) this
  · push Not at h
    obtain ⟨a, ha, hmin⟩ := (IsWellFounded.wf (r := r)).has_min {a | volume {x | r x a} ≠ 0} h
    have := core (volume.restrict {x | r x a}) hr (E := {x | r x a})
      (fun S hS hES => by
        rw [Measure.restrict_apply hS.compl]
        have : Sᶜ ∩ {x | r x a} = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
          exact fun hx => hx.1 (hES hx.2)
        rw [this, measure_empty])
      (fun y hy => by
        have h2 : volume {x | r x y} = 0 := by
          by_contra h3
          exact hmin y h3 hy
        exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self h2)
      (by
        rw [Measure.prod_restrict]
        exact hW.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
    rw [Measure.restrict_eq_zero] at this
    exact ha this

lemma good_iff : (∃ r : ℝ → ℝ → Prop, IsWellOrder ℝ r ∧ ∀ a, {x | r x a}.Countable) ↔
    (𝔠 : Cardinal.{0}) = ℵ₁ := by
  constructor
  · rintro ⟨r, hr, h⟩
    refine le_antisymm ?_ aleph_one_le_continuum
    rw [← mk_real]
    by_contra! hlt
    have h2 : (ℵ₁ : Cardinal.{0}).ord < Ordinal.type r := by
      refine (ord_lt_ord.2 hlt).trans_le ?_
      exact ord_le_type r
    have h3 := Ordinal.card_typein (r := r) (Ordinal.enum r ⟨_, h2⟩)
    rw [Ordinal.typein_enum, card_ord] at h3
    have h4 := (h (Ordinal.enum r ⟨_, h2⟩)).le_aleph0
    have h5 : (ℵ₁ : Cardinal.{0}) ≤ ℵ₀ := by
      exact h3.trans_le h4
    exact aleph0_lt_aleph_one.not_ge h5
  · intro h
    obtain ⟨r, hr, h2⟩ := exists_ord_eq ℝ
    refine ⟨r, hr, fun a => ?_⟩
    have h3 := Cardinal.card_typein_lt a h2
    rw [mk_real, h, ← succ_aleph0, Order.lt_succ_iff, Ordinal.card_typein] at h3
    exact mk_le_aleph0_iff.1 h3

theorem mainT :
    (∀ r : ℝ → ℝ → Prop, IsWellOrder ℝ r → ¬ NullMeasurableSet (graph r) volume) ∧
    (∀ G : Set (Set (ℝ × ℝ)), (∀ A ∈ G, NullMeasurableSet A volume) →
      ¬ ∃ r : ℝ → ℝ → Prop, IsWellOrder ℝ r ∧ graph r ∈ G) ∧
    ((∃ r : ℝ → ℝ → Prop, IsWellOrder ℝ r ∧ ∀ a, {x | r x a}.Countable) ↔ (𝔠 : Cardinal.{0}) = ℵ₁) := by
  exact ⟨sierp, fun G hG ⟨r, hr, h⟩ => sierp r hr (hG _ h), good_iff⟩

end Mo456024

theorem OMA.solution : type_of% @OMA.S_mo_456024.main :=
  Mo456024.mainT
