import OMAStatements.S_mo_222105

open OMA.S_mo_222105 Cardinal Ordinal

namespace OMA.P222105

lemma pcf_mono {a b : Set Cardinal.{0}} (h : a ⊆ b) (hb : ∀ c ∈ b, c.IsRegular) :
    pcf a ⊆ pcf b := by
  classical
  rintro l ⟨D, hl, F, h1, h2, h3⟩
  have key : ∀ (f : a → Ordinal.{0}) (c : a),
      (if hq : (Set.inclusion h c).1 ∈ a then f ⟨(Set.inclusion h c).1, hq⟩ else 0) = f c := by
    intro f c
    have : (Set.inclusion h c).1 ∈ a := c.2
    rw [dif_pos this]
  refine ⟨D.map (Set.inclusion h), hl, fun i c => if h : c.1 ∈ a then F i ⟨c.1, h⟩ else 0,
    fun i hi c => ?_, fun i j hij hj => ?_, fun g hg => ?_⟩
  · by_cases hc : c.1 ∈ a
    · simp only [hc, dif_pos]
      exact h1 i hi ⟨c.1, hc⟩
    · simp only [hc, dif_neg, not_false_eq_true]
      exact (hb c.1 c.2).ord_pos
  · unfold LtMod
    rw [Ultrafilter.coe_map, Filter.eventually_map]
    filter_upwards [h2 i j hij hj] with c hc
    rw [key, key]
    exact hc
  · obtain ⟨i, hi, h⟩ := h3 (fun c => g (Set.inclusion h c)) fun c => hg _
    refine ⟨i, hi, ?_⟩
    unfold LtMod
    rw [Ultrafilter.coe_map, Filter.eventually_map]
    filter_upwards [h] with c hc
    rw [key]
    exact hc

lemma pcf_restrict {a s : Set Cardinal.{0}} (h : s ⊆ a) (ha : ∀ c ∈ a, c.IsRegular)
    (D : Ultrafilter a) (hD : {c : a | c.1 ∈ s} ∈ D) {l : Cardinal.{0}} (hl : IsCof a D l) :
    l ∈ pcf s := by
  classical
  obtain ⟨hr, F, h1, h2, h3⟩ := hl
  have hlarge : Set.range (Set.inclusion h) ∈ D := by
    convert hD using 1
    exact Set.range_inclusion h
  refine ⟨D.comap (Set.inclusion_injective h) hlarge, hr, fun i c => F i (Set.inclusion h c),
    fun i hi c => h1 i hi _, fun i j hij hj => ?_, fun g hg => ?_⟩
  · unfold LtMod
    rw [Ultrafilter.coe_comap]
    exact (h2 i j hij hj).comap _
  · obtain ⟨i, hi, h'⟩ := h3 (fun c => if h : c.1 ∈ s then g ⟨c.1, h⟩ else 0) fun c => by
      by_cases hc : c.1 ∈ s
      · simp only [hc, dif_pos]
        exact hg ⟨c.1, hc⟩
      · simp only [hc, dif_neg, not_false_eq_true]
        exact (ha c.1 c.2).ord_pos
    refine ⟨i, hi, ?_⟩
    unfold LtMod
    rw [Ultrafilter.coe_comap]
    have := Filter.Eventually.comap h' (Set.inclusion h)
    filter_upwards [this] with c hc
    have hs : (Set.inclusion h c).1 ∈ s := c.2
    rw [dif_pos hs] at hc
    exact hc

lemma pcf_union {a s t : Set Cardinal.{0}} (hs : s ⊆ a) (ht : t ⊆ a) (hst : a ⊆ s ∪ t)
    (ha : ∀ c ∈ a, c.IsRegular) : pcf a ⊆ pcf s ∪ pcf t := by
  rintro l ⟨D, hl⟩
  have : {c : a | c.1 ∈ s} ∪ {c : a | c.1 ∈ t} ∈ D := by
    have huniv : {c : a | c.1 ∈ s} ∪ {c : a | c.1 ∈ t} = Set.univ :=
      Set.eq_univ_of_forall fun c => hst c.2
    rw [huniv]
    exact Filter.univ_mem (f := (D : Filter a))
  rcases Ultrafilter.union_mem_iff.1 this with h | h
  · exact Or.inl (pcf_restrict hs ha D h hl)
  · exact Or.inr (pcf_restrict ht ha D h hl)

lemma cof_not_lt {a : Set Cardinal.{0}} {D : Ultrafilter a} {l l' : Cardinal.{0}}
    (h : IsCof a D l) (h' : IsCof a D l') : ¬ l < l' := by
  intro hlt
  obtain ⟨hr, F, h1, h2, h3⟩ := h
  obtain ⟨hr', G, g1, g2, g3⟩ := h'
  choose e he he' using fun i : Set.Iio l.ord => g3 (F i.1) (h1 i.1 i.2)
  let e' : l.ord.ToType → Ordinal.{0} := fun x => e ((Ordinal.ToType.mk).symm x)
  have hs : iSup e' < l'.ord := by
    refine Ordinal.iSup_lt_of_lt_cof ?_ fun i => he _
    rw [hr'.cof_ord, Cardinal.mk_ord_toType]
    exact hlt
  obtain ⟨i, hi, hGi⟩ := h3 (G (iSup e')) (g1 _ hs)
  have hle : e ⟨i, hi⟩ ≤ iSup e' := by
    have := Ordinal.le_iSup e' (Ordinal.ToType.mk ⟨i, hi⟩)
    simpa [e'] using this
  have h5 : ∀ᶠ c in (D : Filter a), G (e ⟨i, hi⟩) c ≤ G (iSup e') c := by
    rcases hle.eq_or_lt with h | h
    · rw [h]
      exact Filter.Eventually.of_forall fun _ => le_rfl
    · exact (g2 _ _ h hs).mono fun _ h => h.le
  obtain ⟨c, hc1, hc2, hc3⟩ := (hGi.and ((he' ⟨i, hi⟩).and h5)).exists
  exact absurd (hc1.trans (hc2.trans_le hc3)) (lt_irrefl _)

lemma pcf_single {s : Set Cardinal.{0}} (hs : s.Subsingleton) : (pcf s).Countable := by
  refine Set.Subsingleton.countable ?_
  rintro l ⟨D, hD⟩ l' ⟨D', hD'⟩
  have hsub : Subsingleton s := Set.subsingleton_coe s |>.2 hs
  have : D = D' := by
    ext t
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    · have : t = Set.univ := Set.eq_univ_of_forall fun x => by
        obtain ⟨y, hy⟩ := ht
        rwa [Subsingleton.elim x y]
      subst this
      exact iff_of_true (Filter.univ_mem (f := (D : Filter s))) (Filter.univ_mem (f := (D' : Filter s)))
  subst this
  exact le_antisymm (not_lt.1 (cof_not_lt hD' hD)) (not_lt.1 (cof_not_lt hD hD'))

lemma extend {a : Set Cardinal.{0}} (h : Failure a) :
    ∃ a', a ⊆ a' ∧ (∀ c ∈ a', c ∉ a → ∀ d ∈ a, d < c) ∧ (∀ c ∈ a', ∃ d ∈ a', c < d) ∧
      Failure a' ∧ pcf a ⊆ pcf a' ∧ ¬ AlephFixed (sSup a') := by
  obtain ⟨hc, hr, hu⟩ := h
  have hba : BddAbove a := by
    have := hc.to_subtype
    exact bddAbove_of_small
  let k : Cardinal.{0} := max (sSup a) ℵ₀
  have hk0 : ℵ₀ ≤ k := le_max_right _ _
  have hak : ∀ d ∈ a, d ≤ k := fun d hd => (le_csSup hba hd).trans (le_max_left _ _)
  let t : ℕ → Cardinal.{0} := fun n => ℵ_ (k.ord + n + 1)
  have hkt : ∀ n, k < t n := fun n => by
    have h1 : k ≤ ℵ_ k.ord := by simpa using k.ord.card_le_aleph
    refine h1.trans_lt (aleph_lt_aleph.2 ?_)
    exact (le_add_of_nonneg_right zero_le).trans_lt (lt_add_one _)
  have htt : ∀ n, t n < t (n + 1) := fun n => by
    refine aleph_lt_aleph.2 ?_
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact lt_add_one _
  let a' := a ∪ Set.range t
  have hc' : a'.Countable := hc.union (Set.countable_range t)
  have hr' : ∀ c ∈ a', c.IsRegular := by
    rintro c (hc | ⟨n, rfl⟩)
    · exact hr c hc
    · exact isRegular_aleph_add_one _
  have hsub : a ⊆ a' := Set.subset_union_left
  have hmono := pcf_mono hsub hr'
  have hba' : BddAbove a' := by
    have := hc'.to_subtype
    exact bddAbove_of_small
  refine ⟨a', hsub, ?_, ?_, ⟨hc', hr', fun h => hu (h.mono hmono)⟩, hmono, fun hfix => ?_⟩
  · rintro c (hc | ⟨n, rfl⟩) hca d hd
    · exact absurd hc hca
    · exact (hak d hd).trans_lt (hkt n)
  · rintro c (hc | ⟨n, rfl⟩)
    · exact ⟨t 0, Or.inr ⟨0, rfl⟩, (hak c hc).trans_lt (hkt 0)⟩
    · exact ⟨t (n + 1), Or.inr ⟨n + 1, rfl⟩, htt n⟩
  · have hlow : k < sSup a' := (hkt 0).trans_le (le_csSup hba' (Or.inr ⟨0, rfl⟩))
    have hup : sSup a' ≤ ℵ_ (k.ord + ω) := by
      refine csSup_le ⟨t 0, Or.inr ⟨0, rfl⟩⟩ ?_
      rintro c (hc | ⟨n, rfl⟩)
      · refine (hak c hc).trans ?_
        have h1 : k ≤ ℵ_ k.ord := by simpa using k.ord.card_le_aleph
        exact h1.trans (aleph_le_aleph.2 (le_add_of_nonneg_right zero_le))
      · refine aleph_le_aleph.2 ?_
        rw [add_assoc]
        gcongr
        have : ((n : Ordinal.{0}) + 1) = ((n + 1 : ℕ) : Ordinal.{0}) := by push_cast; rfl
        rw [this]
        exact (Ordinal.natCast_lt_omega0 _).le
    unfold AlephFixed at hfix
    rw [← hfix, aleph_le_aleph] at hup
    have h2 := Ordinal.card_le_card hup
    rw [Cardinal.card_ord, Ordinal.card_add, Cardinal.card_ord, Ordinal.card_omega0,
      Cardinal.add_eq_left hk0 hk0] at h2
    exact absurd hlow (not_lt.2 h2)

lemma localize {a : Set Cardinal.{0}} (h : Failure a) :
    ∃ m, Failure {c ∈ a | c < m} ∧ ∀ x < m, x ∈ a →
        (pcf {c ∈ a | c ≤ x}).Countable ∧ ¬ (pcf {c ∈ a | x < c ∧ c < m}).Countable := by
  obtain ⟨hc, hr, hu⟩ := h
  have hba : BddAbove a := by
    have := hc.to_subtype
    exact bddAbove_of_small
  let S : Set Cardinal.{0} := {m | ¬ (pcf {c ∈ a | c < m}).Countable}
  have hS : S.Nonempty := by
    refine ⟨Order.succ (sSup a), ?_⟩
    have : {c ∈ a | c < Order.succ (sSup a)} = a := by
      ext c
      simp only [Set.mem_ofPred_eq, Order.lt_succ_iff, and_iff_left_iff_imp]
      exact fun h => le_csSup hba h
    change ¬ (pcf {c ∈ a | c < Order.succ (sSup a)}).Countable
    rwa [this]
  obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Cardinal.{0})) S hS
  have hrm : ∀ c ∈ {c ∈ a | c < m}, c.IsRegular := fun c hc => hr c hc.1
  refine ⟨m, ⟨hc.mono fun _ h => h.1, hrm, hm⟩, fun x hx hxa => ?_⟩
  have hlt : (pcf {c ∈ a | c < x}).Countable := by
    by_contra hcon
    exact hmin x hcon hx
  have h1 : (pcf {c ∈ a | c ≤ x}).Countable := by
    refine (hlt.union (pcf_single (Set.subsingleton_singleton (a := x)))).mono ?_
    refine pcf_union (fun c h => ⟨h.1, h.2.le⟩) ?_ ?_ fun c hc => hr c hc.1
    · rintro c rfl
      exact ⟨hxa, le_rfl⟩
    · rintro c ⟨hca, hcx⟩
      rcases hcx.eq_or_lt with h | h
      · exact Or.inr h
      · exact Or.inl ⟨hca, h⟩
  refine ⟨h1, fun h2 => hm ((h1.union h2).mono ?_)⟩
  refine pcf_union (fun c h => ⟨h.1, h.2.trans_lt hx⟩) (fun c h => ⟨h.1, h.2.2⟩) ?_ hrm
  rintro c ⟨hca, hcm⟩
  rcases le_or_gt c x with h | h
  · exact Or.inl ⟨hca, h⟩
  · exact Or.inr ⟨hca, h, hcm⟩

end OMA.P222105

theorem OMA.solution : type_of% @OMA.S_mo_222105.main := by
  refine ⟨⟨fun ⟨a, ha⟩ => ?_, fun ⟨a, ha, _⟩ => ⟨a, ha⟩⟩, fun a ha =>
    ⟨OMA.P222105.extend ha, OMA.P222105.localize ha⟩⟩
  obtain ⟨a', _, _, _, h, _, h'⟩ := OMA.P222105.extend ha
  exact ⟨a', h, h'⟩
