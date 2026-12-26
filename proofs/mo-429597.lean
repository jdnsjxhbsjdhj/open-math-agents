import OMAStatements.S_mo_429597

/-!
Source: https://mathoverflow.net/questions/429597
Credit: @Kay0k1

A set has type at most γ iff its proper initial segments have types below γ; this gives Borelness by
recursion. For sums, two rank functions are combined lexicographically.
-/

namespace OMA.S_mo_429597

open Ordinal

lemma TypeLE.mono {s t : Set ℚ} {γ δ : Ordinal.{0}} (h : TypeLE t γ) (hs : s ⊆ t) (hγ : γ ≤ δ) :
    TypeLE s δ := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, h1.mono hs, fun q hq => (h2 q (hs hq)).trans_le hγ⟩

lemma typeLE_iff (s : Set ℚ) (γ : Ordinal.{0}) :
    TypeLE s γ ↔ ∀ q ∈ s, ∃ δ < γ, TypeLE (s ∩ Set.Iio q) δ := by
  constructor
  · rintro ⟨f, h1, h2⟩ q hq
    exact ⟨f q, h2 q hq, f, h1.mono Set.inter_subset_left, fun p hp => h1 hp.1 hq hp.2⟩
  · intro h
    refine ⟨fun q => sInf {δ | TypeLE (s ∩ Set.Iio q) δ}, ?_, ?_⟩
    · intro p hp q hq hpq
      obtain ⟨δ, -, hδ⟩ := h q hq
      obtain ⟨f, h1, h2⟩ : TypeLE (s ∩ Set.Iio q) (sInf {δ | TypeLE (s ∩ Set.Iio q) δ}) :=
        csInf_mem (s := {δ | TypeLE (s ∩ Set.Iio q) δ}) ⟨δ, hδ⟩
      refine lt_of_le_of_lt (b := f p) ?_ (h2 p ⟨hp, hpq⟩)
      refine csInf_le' ⟨f, h1.mono ?_, ?_⟩
      · exact fun r hr => ⟨hr.1, lt_trans hr.2 hpq⟩
      · exact fun r hr => h1 ⟨hr.1, lt_trans hr.2 hpq⟩ ⟨hp, hpq⟩ hr.2
    · intro q hq
      obtain ⟨δ, h1, h2⟩ := h q hq
      exact lt_of_le_of_lt (csInf_le' h2) h1

/-- A strictly increasing function on a set extends to a monotone one which jumps on the set. -/
lemma jump {s : Set ℚ} {γ : Ordinal.{0}} (h : TypeLE s γ) :
    ∃ a : ℚ → Ordinal.{0}, Monotone a ∧ (∀ p, ∀ q ∈ s, p < q → a p < a q) ∧ ∀ q, a q ≤ γ := by
  obtain ⟨f, h1, h2⟩ := h
  let a : ℚ → Ordinal.{0} := fun q => sInf {o | ∀ p ∈ s, p ≤ q → f p < o}
  have ha : ∀ q, ∀ p ∈ s, p ≤ q → f p < a q := fun q =>
    csInf_mem (s := {o | ∀ p ∈ s, p ≤ q → f p < o}) ⟨γ, fun p hp _ => h2 p hp⟩
  refine ⟨a, fun p q hpq => ?_, fun p q hq hpq => ?_, fun q => ?_⟩
  · exact csInf_le' fun r hr hrp => ha q r hr (hrp.trans hpq)
  · refine lt_of_le_of_lt (b := f q) ?_ (ha q q hq le_rfl)
    exact csInf_le' fun r hr hrp => h1 hr hq (lt_of_le_of_lt hrp hpq)
  · exact csInf_le' fun p hp _ => h2 p hp

lemma union {s t : Set ℚ} {γ δ : Ordinal.{0}} (hs : TypeLE s γ) (ht : TypeLE t δ) :
    TypeLE (s ∪ t) ((δ + 1) * (γ + 1)) := by
  obtain ⟨a, a1, a2, a3⟩ := jump hs
  obtain ⟨b, b1, b2, b3⟩ := jump ht
  have hb : ∀ q, b q < δ + 1 := fun q => Order.lt_add_one_iff.2 (b3 q)
  have hlex : ∀ p q, a p < a q → (δ + 1) * a p + b p < (δ + 1) * a q + b q := by
    intro p q h
    calc (δ + 1) * a p + b p < (δ + 1) * a p + (δ + 1) := by gcongr; exact hb p
      _ = (δ + 1) * (a p + 1) := by rw [mul_add, mul_one]
      _ ≤ (δ + 1) * a q := by gcongr; exact Order.add_one_le_of_lt h
      _ ≤ _ := le_self_add
  refine ⟨fun q => (δ + 1) * a q + b q, ?_, fun q _ => ?_⟩
  · intro p hp q hq hpq
    rcases (a1 hpq.le).lt_or_eq with h | h
    · exact hlex p q h
    · rcases hq with hq | hq
      · exact absurd h (a2 p q hq hpq).ne
      · show (δ + 1) * a p + b p < (δ + 1) * a q + b q
        rw [h]
        gcongr
        exact b2 p q hq hpq
  · calc (δ + 1) * a q + b q < (δ + 1) * a q + (δ + 1) := by gcongr; exact hb q
      _ = (δ + 1) * (a q + 1) := by rw [mul_add, mul_one]
      _ ≤ _ := by gcongr; exact a3 q

lemma two_lt (α : Ordinal.{0}) : 1 < ω ^ (ω ^ α) :=
  one_lt_opow.2 ⟨one_lt_omega0, (opow_pos _ omega0_pos).ne'⟩

lemma add_one_lt (α : Ordinal.{0}) {γ : Ordinal.{0}} (h : γ < ω ^ (ω ^ α)) :
    γ + 1 < ω ^ (ω ^ α) :=
  isPrincipal_add_omega0_opow _ h (two_lt α)

def K (α : Ordinal.{0}) : AddSubgroup Cantor where
  carrier := H α
  zero_mem' := ⟨0, (zero_lt_one).trans (two_lt α), fun _ => 0, by
    constructor
    · intro p hp; exact absurd rfl hp
    · intro p hp; exact absurd rfl hp⟩
  add_mem' := by
    rintro x y ⟨γ, hγ, hx⟩ ⟨δ, hδ, hy⟩
    refine ⟨(δ + 1) * (γ + 1),
      isPrincipal_mul_omega0_opow_opow α (add_one_lt α hδ) (add_one_lt α hγ),
      (union hx hy).mono ?_ le_rfl⟩
    intro q hq
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hq (by simp [h.1, h.2])
  neg_mem' := by
    rintro x ⟨γ, hγ, hx⟩
    exact ⟨γ, hγ, hx.mono (fun q hq h => hq (by simp [h])) le_rfl⟩

lemma countable_Iio {γ : Ordinal.{0}} (h : γ < ω₁) : (Set.Iio γ).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0,
    ← Order.lt_succ_iff, Cardinal.succ_aleph0]
  rwa [← Cardinal.ord_aleph, Cardinal.lt_ord] at h

lemma borel_type (γ : Ordinal.{0}) : γ < ω₁ →
    @MeasurableSet _ (borel Cantor) {x : Cantor | TypeLE {q | x q ≠ 0} γ} := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro hγ
    let _ : MeasurableSpace Cantor := borel Cantor
    have : BorelSpace Cantor := ⟨rfl⟩
    have he : {x : Cantor | TypeLE {q | x q ≠ 0} γ} =
        ⋂ q : ℚ, ({x : Cantor | x q = 0} ∪ ⋃ δ ∈ Set.Iio γ,
          (fun x : Cantor => (fun p => if p < q then x p else 0 : Cantor)) ⁻¹'
            {x : Cantor | TypeLE {q | x q ≠ 0} δ}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_iUnion, Set.mem_preimage,
        Set.mem_Iio, exists_prop]
      rw [typeLE_iff]
      refine forall_congr' fun q => ?_
      have hs : {p | (if p < q then x p else 0) ≠ 0} = {p | x p ≠ 0} ∩ Set.Iio q := by
        ext p
        by_cases hp : p < q <;> simp [hp]
      rw [hs]
      by_cases hq : x q = 0
      · simp [hq]
      · simp [hq]
    rw [he]
    refine MeasurableSet.iInter fun q => MeasurableSet.union ?_ ?_
    · exact (isClosed_eq (continuous_apply q) continuous_const).measurableSet
    · refine MeasurableSet.biUnion (countable_Iio hγ) fun δ hδ => ?_
      have hc : Continuous (fun x : Cantor => (fun p => if p < q then x p else 0 : Cantor)) := by
        refine continuous_pi fun p => ?_
        by_cases hp : p < q
        · simpa [hp] using continuous_apply p
        · simpa [hp] using continuous_const
      exact hc.measurable (ih δ hδ (lt_trans hδ hγ))

lemma tower_lt {α : Ordinal.{0}} (h : α < ω₁) : ω ^ (ω ^ α) < ω₁ := by
  have h1 : ∀ β : Ordinal.{0}, β < ω₁ → ω ^ β < ω₁ := fun β hβ =>
    isPrincipal_opow_omega 1 (omega0_lt_omega_one) hβ
  exact h1 _ (h1 _ h)

lemma K_mono : StrictMonoOn K (Set.Iio ω₁) := by
  intro α hα β hβ hαβ
  have hlt : ω ^ (ω ^ α) < ω ^ (ω ^ β) :=
    (opow_lt_opow_iff_right one_lt_omega0).2 ((opow_lt_opow_iff_right one_lt_omega0).2 hαβ)
  refine lt_of_le_of_ne ?_ ?_
  · rintro x ⟨γ, hγ, hx⟩
    exact ⟨γ, hγ.trans hlt, hx⟩
  · intro he
    set θ := ω ^ (ω ^ α) with hθ
    have : Countable (Set.Iio θ) := (countable_Iio (tower_lt hα)).to_subtype
    obtain ⟨j⟩ := Order.embedding_from_countable_to_dense (Set.Iio θ) ℚ
    classical
    let x : Cantor := fun q => if q ∈ Set.range j then 1 else 0
    have hxs : {q | x q ≠ 0} = Set.range j := by
      ext q
      by_cases hq : q ∈ Set.range j <;> simp only [x, Set.mem_ofPred_eq, hq, if_true, if_false] <;> simp
    have hmem : x ∈ K β := by
      refine ⟨θ, hlt, ?_⟩
      rw [hxs]
      refine ⟨fun q => if h : q ∈ Set.range j then (h.choose : Ordinal) else 0, ?_, ?_⟩
      · intro p hp q hq hpq
        simp only [hp, hq, dif_pos]
        have h1 := hp.choose_spec
        have h2 := hq.choose_spec
        rw [← h1, ← h2] at hpq
        exact j.lt_iff_lt.1 hpq
      · intro q hq
        simp only [hq, dif_pos]
        exact hq.choose.2
    rw [← he] at hmem
    obtain ⟨γ, hγ, hx⟩ := hmem
    rw [hxs] at hx
    obtain ⟨f, h1, h2⟩ := hx
    have key : ∀ o (ho : o < θ), o ≤ f (j ⟨o, ho⟩) := by
      intro o
      induction o using WellFoundedLT.induction with
      | ind o ih =>
        intro ho
        by_contra hlt'
        push Not at hlt'
        have h3 := ih _ hlt' (hlt'.trans ho)
        have h4 := h1 ⟨_, rfl⟩ ⟨_, rfl⟩ (j.lt_iff_lt.2 (show (⟨f (j ⟨o, ho⟩), hlt'.trans ho⟩ :
          Set.Iio θ) < ⟨o, ho⟩ from hlt'))
        exact absurd h4 (not_lt.2 h3)
    exact absurd (h2 _ ⟨⟨γ, hγ⟩, rfl⟩) (not_lt.2 (key γ hγ))

lemma H_borel (α : Ordinal.{0}) (hα : α < ω₁) : @MeasurableSet _ (borel Cantor) (H α) := by
  have he : H α = ⋃ γ ∈ Set.Iio (ω ^ (ω ^ α)), {x : Cantor | TypeLE {q | x q ≠ 0} γ} := by
    ext x; simp [H]
  rw [he]
  let _ : MeasurableSpace Cantor := borel Cantor
  exact MeasurableSet.biUnion (countable_Iio (tower_lt hα)) fun γ hγ =>
    borel_type γ (lt_trans hγ (tower_lt hα))

end OMA.S_mo_429597

open OMA.S_mo_429597 in
theorem OMA.solution : type_of% @OMA.S_mo_429597.main := by
  refine ⟨K, fun α => rfl, H_borel, K_mono, ?_⟩
  intro G _ _ _ _ φ hφ hinj
  constructor
  · intro α hα
    let _ : MeasurableSpace Cantor := borel Cantor
    have : BorelSpace Cantor := ⟨rfl⟩
    have : PolishSpace (ZMod 2) := inferInstance
    have : PolishSpace Cantor := inferInstance
    let _ : MeasurableSpace G := borel G
    have : BorelSpace G := ⟨rfl⟩
    have h1 := MeasurableSet.image_of_continuousOn_injOn (f := fun x : Cantor => φ (Multiplicative.ofAdd x))
      (H_borel α hα) (hφ.comp continuous_ofAdd).continuousOn
      (fun x _ y _ h => Multiplicative.ofAdd.injective (hinj h))
    exact h1
  · intro α hα β hβ hαβ
    have h1 := K_mono hα hβ hαβ
    exact (Subgroup.map_lt_map_iff_of_injective hinj).2 (AddSubgroup.toSubgroup.lt_iff_lt.2 h1)
