import OMAStatements.S_mo_287871
open OMA.S_mo_287871
namespace OMA_Helpers
open Cardinal

theorem inacc_ord {a : Ordinal.{0}} (h : Inacc a) : a.card.IsInaccessible ∧ a = a.card.ord := by
  obtain ⟨c, hc, rfl⟩ := h
  simpa using hc

theorem reg {a : Ordinal.{0}} (h : Inacc a) : (Cardinal.lift.{1} a.card).IsRegular :=
  (inacc_ord h).1.isRegular.lift

theorem pow_lt {a : Ordinal.{0}} (h : Inacc a) {x : Cardinal.{1}}
    (hx : x < Cardinal.lift.{1} a.card) : 2 ^ x < Cardinal.lift.{1} a.card := by
  obtain ⟨y, hy, rfl⟩ := Cardinal.lt_lift_iff.mp hx
  rw [← Cardinal.lift_two_power, Cardinal.lift_lt]
  exact (inacc_ord h).1.isStrongLimit.two_power_lt hy

theorem card_lt {l a : Ordinal.{0}} (hl : Inacc l) (ha : Inacc a) (h : l < a) :
    Cardinal.lift.{1} l.card < Cardinal.lift.{1} a.card := by
  rw [Cardinal.lift_lt, ← Cardinal.ord_lt_ord, ← (inacc_ord hl).2, ← (inacc_ord ha).2]
  exact h

theorem below_card {k l : Ordinal.{0}} (hl : Inacc l) :
    Cardinal.mk {p // Below k l p} ≤ 2 ^ Cardinal.lift.{1} l.card := by
  have h1 : Cardinal.mk {p // Below k l p} ≤ Cardinal.mk (Set (Set.Iio l × Set.Iio l)) := by
    refine Cardinal.mk_le_of_injective
      (f := fun p => {x | p.1 x.1.1 = some x.2.1}) ?_
    intro p q h
    have h' : ∀ a v, a < l → v < l → (p.1 a = some v ↔ q.1 a = some v) := fun a v ha hv =>
      Set.ext_iff.mp h (⟨a, ha⟩, ⟨v, hv⟩)
    refine Subtype.ext (funext fun a => Option.ext fun v => ⟨fun e => ?_, fun e => ?_⟩)
    · exact (h' a v (p.2.2.1 a v e).1 (p.2.2.1 a v e).2).mp e
    · exact (h' a v (q.2.2.1 a v e).1 (q.2.2.1 a v e).2).mpr e
  refine h1.trans ?_
  rw [Cardinal.mk_set, Cardinal.mk_prod, Cardinal.mk_Iio_ordinal]
  simp only [Cardinal.lift_id]
  rw [Cardinal.mul_eq_self (reg hl).aleph0_le]

def none' : PF := fun _ => none

theorem cond_none (k : Ordinal.{0}) : Cond k none' :=
  ⟨by simp [none'], by simp [none', dom], by simp [none', dom], by simp [none', dom]⟩

/-- restriction below l -/
theorem below_glue {k l : Ordinal.{0}} {q : PF} (hq : Cond k q) (hl : l ∈ dom q) :
    Below k l (glue l q none') := by
  have e : ∀ a v, glue l q none' a = some v → a < l ∧ q a = some v := by
    intro a v h
    by_cases ha : a < l <;> simp [glue, ha, none'] at h ⊢
    exact h
  have d : ∀ a, a ∈ dom (glue l q none') → a < l ∧ a ∈ dom q := by
    intro a h
    by_cases ha : a < l <;> simp [dom, glue, ha, none'] at h ⊢
    exact h
  refine ⟨⟨fun a v h => hq.maps a v (e a v h).2, fun a h => hq.inacc a (d a h).2,
    fun a h b v hb hba => hq.closed a (d a h).2 b v (e b v hb).2 hba, fun a h => ?_⟩, ?_, ?_⟩
  · refine (Cardinal.mk_le_mk_of_subset ?_).trans_lt (hq.small a (d a h).2)
    exact fun x hx => ⟨(d x hx.1).2, hx.2⟩
  · exact fun a v h => ⟨(e a v h).1, hq.closed l hl a v (e a v h).2 (e a v h).1⟩
  · refine (Cardinal.mk_le_mk_of_subset ?_).trans_lt (hq.small l hl)
    exact fun x hx => ⟨(d x hx).2, (d x hx).1⟩

theorem cond_glue {k l : Ordinal.{0}} {p q : PF} (hp : Below k l p)
    (hq : Cond k q) : Cond k (glue l p q) := by
  refine ⟨fun a v h => ?_, fun a h => ?_, fun a h b v hb hba => ?_, fun a h => ?_⟩
  · by_cases ha : a < l <;> simp only [glue, ha, if_true, if_false] at h
    · exact hp.1.maps a v h
    · exact hq.maps a v h
  · by_cases ha : a < l <;> simp only [dom, Set.mem_ofPred_eq, glue, ha, if_true, if_false] at h
    · exact hp.1.inacc a h
    · exact hq.inacc a h
  · by_cases ha : a < l <;> simp only [dom, Set.mem_ofPred_eq, glue, ha, if_true, if_false] at h
    · simp only [glue, hba.trans ha, if_true] at hb
      exact hp.1.closed a h b v hb hba
    · by_cases hbl : b < l <;> simp only [glue, hbl, if_true, if_false] at hb
      · exact (hp.2.1 b v hb).2.trans_le (not_lt.mp ha)
      · exact hq.closed a h b v hb hba
  · by_cases ha : a < l <;> simp only [dom, Set.mem_ofPred_eq, glue, ha, if_true, if_false] at h
    · refine (Cardinal.mk_le_mk_of_subset ?_).trans_lt (hp.1.small a h)
      rintro x ⟨hx, hxa⟩
      have : x < l := lt_trans hxa ha
      simp only [dom, Set.mem_ofPred_eq, glue, this, if_true] at hx
      exact ⟨hx, hxa⟩
    · have hai := hq.inacc a h
      have hle : Cardinal.lift.{1} l.card ≤ Cardinal.lift.{1} a.card :=
        Cardinal.lift_le.mpr (Ordinal.card_le_card (not_lt.mp ha))
      refine (Cardinal.mk_le_mk_of_subset (t := dom p ∪ (dom q ∩ Set.Iio a)) ?_).trans_lt
        ((Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt (reg hai).aleph0_le (hp.2.2.trans_le hle) (hq.small a h)))
      rintro x ⟨hx, hxa⟩
      by_cases hxl : x < l <;> simp only [dom, Set.mem_ofPred_eq, glue, hxl, if_true, if_false] at hx
      · exact Or.inl hx
      · exact Or.inr ⟨hx, hxa⟩

theorem glue_le {l : Ordinal.{0}} {p p' t t' : PF} (hp : Le p' p) (ht : Le t' t) :
    Le (glue l p' t') (glue l p t) := by
  intro a v h
  by_cases ha : a < l <;> simp only [glue, ha, if_true, if_false] at h ⊢
  · exact hp a v h
  · exact ht a v h

def A (k l d : Ordinal.{0}) (t : PF) : Prop := Cond k t ∧ (∀ a ∈ dom t, l ≤ a) ∧ t l = some d

def H (k l d : Ordinal.{0}) (D : PF → Ordinal.{0} → Ordinal.{0} → Prop) (t : {t // A k l d t}) :
    Set {p // Below k l p} :=
  {p | ∃ p', Below k l p' ∧ Le p' p.1 ∧ ∃ b < k, D (glue l p' t.1) l b}

theorem H_mono {k l d : Ordinal.{0}} {D} (hD : Name k D) {s t : {t // A k l d t}}
    (h : Le t.1 s.1) : H k l d D s ⊆ H k l d D t := by
  rintro p ⟨p', hp', hle, b, hb, hd⟩
  exact ⟨p', hp', hle, b, hb, hD.mono _ _ (cond_glue hp' s.2.1) (cond_glue hp' t.2.1)
    (glue_le (fun _ _ h => h) h) _ _ hd⟩

def R (k l d : Ordinal.{0}) (D : PF → Ordinal.{0} → Ordinal.{0} → Prop)
    (s t : {t // A k l d t}) : Prop :=
  Le t.1 s.1 ∧ (H k l d D t ⊆ H k l d D s → t = s)

theorem start {k l d : Ordinal.{0}} (hlk : l < k) (hl : Inacc l) (hd : d < k) :
    A k l d (fun a => if a = l then some d else none) := by
  have hm : ∀ a, a ∈ dom (fun a => if a = l then some d else none) → a = l := by
    intro a h
    by_contra hn
    simp [dom, hn] at h
  refine ⟨⟨fun a v h => ?_, fun a h => hm a h ▸ hl, fun a h b v hb hba => ?_, fun a h => ?_⟩,
    fun a h => (hm a h).ge, by simp⟩
  · by_cases ha : a = l <;> simp [ha] at h
    exact ⟨ha ▸ hlk, h ▸ hd⟩
  · have := hm a h
    have := hm b (by simp only [dom, Set.mem_ofPred_eq]; rw [hb]; simp)
    exact absurd hba (by simp [*])
  · have hal := hm a h
    subst hal
    refine (Cardinal.mk_le_mk_of_subset (t := ∅) ?_).trans_lt ?_
    · rintro x ⟨hx, hxa⟩
      exact absurd hxa (by simp [hm x hx])
    · rw [Cardinal.mk_eq_zero]
      exact Cardinal.aleph0_pos.trans_le (reg hl).aleph0_le

theorem chain_ub {k l d : Ordinal.{0}} {D} (hD : Name k D) (hl : Inacc l)
    (c : Set {t // A k l d t}) (hc : IsChain (R k l d D) c) (hne : c.Nonempty) :
    ∃ u, ∀ t ∈ c, R k l d D t u := by
  classical
  have tot : ∀ s ∈ c, ∀ t ∈ c, s = t ∨ R k l d D s t ∨ R k l d D t s := by
    intro s hs t ht
    by_cases h : s = t
    · exact Or.inl h
    · exact Or.inr (hc hs ht h)
  have cmp : ∀ s ∈ c, ∀ t ∈ c, Le t.1 s.1 ∨ Le s.1 t.1 := by
    intro s hs t ht
    rcases tot s hs t ht with rfl | h | h
    · exact Or.inl fun _ _ h => h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have cc : Cardinal.mk c ≤ 2 ^ (2 ^ Cardinal.lift.{1} l.card : Cardinal.{1}) := by
    refine (Cardinal.mk_le_of_injective (f := fun t : c => H k l d D t.1) ?_).trans ?_
    · intro s t h
      rcases tot s.1 s.2 t.1 t.2 with h' | h' | h'
      · exact Subtype.ext h'
      · exact Subtype.ext (h'.2 h.ge).symm
      · exact Subtype.ext (h'.2 h.le)
    · rw [Cardinal.mk_set]
      exact Cardinal.power_le_power_left two_ne_zero (below_card hl)
  let u : PF := fun a => if h : ∃ t ∈ c, t.1 a ≠ none then h.choose.1 a else none
  have u1 : ∀ a v, u a = some v → ∃ t ∈ c, t.1 a = some v := by
    intro a v h
    by_cases he : ∃ t ∈ c, t.1 a ≠ none
    · simp only [u, dif_pos he] at h
      exact ⟨_, he.choose_spec.1, h⟩
    · have hu : u a = none := dif_neg he
      rw [hu] at h
      cases h
  have u2 : ∀ t ∈ c, Le u t.1 := by
    intro t ht a v h
    have he : ∃ t ∈ c, t.1 a ≠ none := ⟨t, ht, by simp [h]⟩
    simp only [u, dif_pos he]
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp he.choose_spec.2
    rcases cmp t ht _ he.choose_spec.1 with h' | h'
    · exact h' a v h
    · rw [hw, ← h, h' a w hw]
  have ud : ∀ a ∈ dom u, ∃ t ∈ c, a ∈ dom t.1 := by
    intro a h
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨t, ht, e⟩ := u1 a v hv
    exact ⟨t, ht, by simp [dom, e]⟩
  have lem : ∀ s t : PF, Le t s → dom s ⊆ dom t := by
    intro s t h a ha
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ha
    simp [dom, h a v hv]
  have uA : A k l d u := by
    refine ⟨⟨fun a v h => ?_, fun a h => ?_, fun a h b v hb hba => ?_, fun a h => ?_⟩,
      fun a h => ?_, ?_⟩
    · obtain ⟨t, _, e⟩ := u1 a v h
      exact t.2.1.maps a v e
    · obtain ⟨t, _, e⟩ := ud a h
      exact t.2.1.inacc a e
    · obtain ⟨t, ht, e⟩ := ud a h
      obtain ⟨s, hs, e'⟩ := u1 b v hb
      rcases cmp s hs t ht with h' | h'
      · exact t.2.1.closed a e b v (h' b v e') hba
      · exact s.2.1.closed a (lem _ _ h' e) b v e' hba
    · obtain ⟨t, ht, e⟩ := ud a h
      have hai := t.2.1.inacc a e
      have hla := t.2.2.1 a e
      rcases hla.eq_or_lt with rfl | hla
      · refine (Cardinal.mk_le_mk_of_subset (t := ∅) ?_).trans_lt ?_
        · rintro x ⟨hx, hxa⟩
          obtain ⟨s, _, e'⟩ := ud x hx
          exact absurd hxa (not_lt.mpr (s.2.2.1 x e'))
        · rw [Cardinal.mk_eq_zero]
          exact Cardinal.aleph0_pos.trans_le (reg hl).aleph0_le
      · refine (Cardinal.mk_le_mk_of_subset
          (t := ⋃ s : c, (dom s.1.1 ∩ Set.Iio a)) ?_).trans_lt ?_
        · rintro x ⟨hx, hxa⟩
          obtain ⟨s, hs, e'⟩ := ud x hx
          exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, e', hxa⟩
        · refine (Cardinal.card_iUnion_lt_iff_forall_of_isRegular (reg hai)
            (cc.trans_lt (pow_lt hai (pow_lt hai (card_lt hl hai hla))))).mpr fun s => ?_
          rcases cmp s.1 s.2 t ht with h' | h'
          · refine (Cardinal.mk_le_mk_of_subset ?_).trans_lt (t.2.1.small a e)
            exact Set.inter_subset_inter_left _ (lem _ _ h')
          · exact s.1.2.1.small a (lem _ _ h' e)
    · obtain ⟨t, _, e⟩ := ud a h
      exact t.2.2.1 a e
    · obtain ⟨t, ht⟩ := hne
      exact u2 t ht l d t.2.2.2
  refine ⟨⟨u, uA⟩, fun t ht => ⟨u2 t ht, fun h => ?_⟩⟩
  have hle : Le t.1 u := by
    intro a v h'
    obtain ⟨s, hs, e⟩ := u1 a v h'
    rcases tot t ht s hs with rfl | r | r
    · exact e
    · have := r.2 ((H_mono (t := ⟨u, uA⟩) hD (u2 s hs)).trans h)
      exact this ▸ e
    · exact r.1 a v e
  exact Subtype.ext (funext fun a => Option.ext fun v => ⟨hle a v, u2 t ht a v⟩)

theorem fusion {k l d : Ordinal.{0}} {D} (hD : Name k D) (hlk : l < k) (hl : Inacc l)
    (hd : d < k) : ∃ t : {t // A k l d t}, ∀ p, p ∈ H k l d D t := by
  obtain ⟨t, ht⟩ := exists_maximal_of_chains_bounded (r := R k l d D) (fun c hc => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⟨_, start hlk hl hd⟩, by simp⟩
    · exact chain_ub hD hl c hc hne) (by
    intro a b c hab hbc
    refine ⟨fun x v h => hbc.1 x v (hab.1 x v h), fun h => ?_⟩
    have h1 := hab.2 ((H_mono hD hbc.1).trans h)
    subst h1
    exact hbc.2 h)
  refine ⟨t, fun p => ?_⟩
  obtain ⟨q, hq, hle, b, hb, hDb⟩ := hD.dense _ (cond_glue p.2 t.2.1) l hlk
  have hql : q l = some d := hle l d (by simp [glue, t.2.2.2])
  have hld : l ∈ dom q := by simp [dom, hql]
  have hn : Below k l none' := by
    refine ⟨cond_none k, by simp [none'], ?_⟩
    have : dom none' = ∅ := by ext; simp [dom, none']
    rw [this, Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le (reg hl).aleph0_le
  have hA : A k l d (glue l none' q) := by
    refine ⟨cond_glue hn hq, fun a ha => ?_, by simp [glue, hql]⟩
    by_contra h
    simp only [dom, Set.mem_ofPred_eq, glue, not_le.mp h, if_true, none'] at ha
    exact ha rfl
  have hext : Le (glue l none' q) t.1 := by
    intro a v h
    have hla : ¬ a < l := not_lt.mpr (t.2.2.1 a (by simp [dom, h]))
    simp only [glue, hla, if_false]
    exact hle a v (by simp [glue, hla, h])
  have hmem : p ∈ H k l d D ⟨_, hA⟩ := by
    refine ⟨glue l q none', below_glue hq hld, fun a v h => ?_, b, hb, ?_⟩
    · have hla : a < l := (p.2.2.1 a v h).1
      simp only [glue, hla, if_true]
      exact hle a v (by simp [glue, hla, h])
    · have : glue l (glue l q none') (glue l none' q) = q := by
        funext a
        by_cases ha : a < l <;> simp [glue, ha]
      rw [this]
      exact hDb
  by_contra hnp
  have hr : R k l d D t ⟨_, hA⟩ := ⟨hext, fun h => absurd (h hmem) hnp⟩
  exact hnp ((H_mono hD (ht _ hr).1) hmem)

theorem point {k l d : Ordinal.{0}} {D} (hk : Inacc k) (hD : Name k D) (hlk : l < k)
    (hl : Inacc l) (hd : d < k) : ∃ h < k, ∃ t, A k l d t ∧ ∀ p, Below k l p →
      ∃ p', Below k l p' ∧ Le p' p ∧ ∃ b ≤ h, D (glue l p' t) l b := by
  obtain ⟨t, ht⟩ := fusion hD hlk hl hd
  choose p' hp' hle b hb hDb using ht
  refine ⟨⨆ p, b p, ?_, t.1, t.2, fun p hp => ⟨p' ⟨p, hp⟩, hp' _, hle _, b ⟨p, hp⟩, ?_, hDb _⟩⟩
  · refine Ordinal.lift_iSup_lt_of_lt_cof ?_ hb
    have e : (Ordinal.lift.{1} k).cof = Cardinal.lift.{1} k.card := by
      conv_lhs => rw [(inacc_ord hk).2, Cardinal.lift_ord]
      exact (reg hk).cof_ord
    rw [e, Cardinal.lift_id'.{0, 1}]
    exact (below_card hl).trans_lt (pow_lt hk (card_lt hl hk hlk))
  · exact le_ciSup (f := b) ⟨k, by rintro _ ⟨x, rfl⟩; exact (hb x).le⟩ _

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_287871.main := by
  intro k hk D hD g0 hg
  classical
  have key : ∀ l, ∃ h < k, l < k → Inacc l → ∃ t, A k l (g0 l) t ∧ ∀ p, Below k l p →
      ∃ p', Below k l p' ∧ Le p' p ∧ ∃ b ≤ h, D (glue l p' t) l b := by
    intro l
    by_cases h : l < k ∧ Inacc l
    · obtain ⟨b, hb, H⟩ := point hk hD h.1 h.2 (hg l h.1)
      exact ⟨b, hb, fun _ _ => H⟩
    · refine ⟨0, ?_, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      rw [(inacc_ord hk).2, Cardinal.lt_ord]
      simpa using (inacc_ord hk).1.pos
  choose h hh H using key
  refine ⟨h, fun a _ => hh a, fun l hlk hl => ?_⟩
  obtain ⟨t, ht, Ht⟩ := H l hlk hl
  refine ⟨t, ht.1, ht.2.1, ⟨g0 l, le_rfl, ht.2.2⟩, fun p hp => ⟨cond_glue hp ht.1, ?_, ?_, ?_⟩⟩
  · intro a v e
    simp [glue, (hp.2.1 a v e).1, e]
  · intro a v e
    have : ¬ a < l := not_lt.mpr (ht.2.1 a (by simp [dom, e]))
    simp [glue, this, e]
  · intro q hq hle
    have hql : l ∈ dom q := by simp [dom, hle l (g0 l) (by simp [glue, ht.2.2])]
    obtain ⟨p', hp', hpq, b, hb, hDb⟩ := Ht _ (below_glue hq hql)
    refine ⟨glue l p' q, cond_glue hp' hq, ?_, b, hb, ?_⟩
    · intro a v e
      by_cases ha : a < l <;> simp only [glue, ha, if_true, if_false]
      · exact hpq a v (by simp [glue, ha, e])
      · exact e
    · refine hD.mono _ _ (cond_glue hp' ht.1) (cond_glue hp' hq)
        (glue_le (fun _ _ h => h) fun a v e => ?_) _ _ hDb
      have : ¬ a < l := not_lt.mpr (ht.2.1 a (by simp [dom, e]))
      exact hle a v (by simp [glue, this, e])
