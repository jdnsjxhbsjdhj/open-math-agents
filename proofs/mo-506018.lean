import OMAStatements.S_mo_506018
import Mathlib

namespace OMA_Helpers
open Cardinal Order OMA.S_mo_506018
universe u v

section
variable {P : Type v} [Preorder P] {k : Cardinal.{u}}

lemma build (hcl : ClosedBelow k P) (p : P) (R : Ordinal.{u} → P → Prop)
    (hR : ∀ a < k.ord, ∀ q ≤ p, ∃ r ≤ q, R a r) :
    ∃ f : Ordinal.{u} → P, (∀ a < k.ord, f a ≤ p ∧ R a (f a)) ∧
      ∀ a b, a < b → b < k.ord → f b ≤ f a := by
  classical
  let F : ∀ a : Ordinal.{u}, (∀ b, b < a → P) → P := fun a g =>
    if h : ∃ r, r ≤ p ∧ (∀ b (hb : b < a), r ≤ g b hb) ∧ R a r then h.choose else p
  let f : Ordinal.{u} → P := WellFoundedLT.fix F
  have hf : ∀ a, (∃ r, r ≤ p ∧ (∀ b < a, r ≤ f b) ∧ R a r) →
      f a ≤ p ∧ (∀ b < a, f a ≤ f b) ∧ R a (f a) := by
    intro a h
    have e : f a = h.choose := by
      have : f a = F a (fun b _ => f b) := WellFoundedLT.fix_eq F a
      rw [this]
      exact dif_pos h
    rw [e]
    exact h.choose_spec
  have key : ∀ a, a < k.ord → f a ≤ p ∧ (∀ b < a, f a ≤ f b) ∧ R a (f a) := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha
      apply hf
      obtain ⟨q, hq⟩ := hcl a ha f (fun x y hxy hy => (ih y hy (hy.trans ha)).2.1 x hxy)
      by_cases h0 : ∃ b, b < a
      · obtain ⟨b, hb⟩ := h0
        have hqp : q ≤ p := (hq b hb).trans (ih b hb (hb.trans ha)).1
        obtain ⟨r, hr, hr'⟩ := hR a ha q hqp
        exact ⟨r, hr.trans hqp, fun b hb => hr.trans (hq b hb), hr'⟩
      · obtain ⟨r, hr, hr'⟩ := hR a ha p le_rfl
        exact ⟨r, hr, fun b hb => (h0 ⟨b, hb⟩).elim, hr'⟩
  exact ⟨f, fun a ha => ⟨(key a ha).1, (key a ha).2.2⟩, fun a b hab hb => (key b hb).2.1 a hab⟩

lemma decide_lt (hcl : ClosedBelow k P) {p : P} {c : Ordinal.{u}} (hc : c < k.ord)
    (R : Ordinal.{u} → P → Prop) (mono : ∀ a q r, r ≤ q → R a q → R a r)
    (dense : ∀ a < c, ∀ q ≤ p, ∃ r ≤ q, R a r) : ∃ r ≤ p, ∀ a < c, R a r := by
  by_cases h0 : ∃ b, b < c
  · obtain ⟨b, hb⟩ := h0
    obtain ⟨f, hf, hd⟩ := build hcl p (fun a r => a < c → R a r) (by
      intro a _ q hq
      by_cases hac : a < c
      · obtain ⟨r, hr, h⟩ := dense a hac q hq
        exact ⟨r, hr, fun _ => h⟩
      · exact ⟨q, le_rfl, fun h => (hac h).elim⟩)
    obtain ⟨q, hq⟩ := hcl c hc f (fun x y hxy hy => hd x y hxy (hy.trans hc))
    exact ⟨q, (hq b hb).trans (hf b (hb.trans hc)).1, fun a ha =>
      mono a _ _ (hq a ha) ((hf a (ha.trans hc)).2 ha)⟩
  · exact ⟨p, le_rfl, fun a ha => (h0 ⟨a, ha⟩).elim⟩

lemma bdd {m : Cardinal.{u}} (hm : m.IsRegular) {c : Ordinal.{u}} (hc : c < m.ord)
    (y : Ordinal.{u} → Ordinal.{u}) (hy : ∀ i < c, y i < m.ord) :
    ∃ b < m.ord, ∀ i < c, y i < b := by
  refine ⟨⨆ x : c.ToType, y (Ordinal.ToType.toOrd x).1 + 1, ?_, ?_⟩
  · apply Ordinal.iSup_add_one_lt_of_lt_cof
    · rw [hm.cof_ord, mk_toType]
      exact Cardinal.lt_ord.1 hc
    · intro x
      exact hy _ (Ordinal.ToType.toOrd x).2
  · intro i hi
    have := Ordinal.le_iSup (fun x : c.ToType => y (Ordinal.ToType.toOrd x).1 + 1)
      (Ordinal.ToType.mk ⟨i, hi⟩)
    simp only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] at this
    exact (lt_add_one _).trans_le this

lemma forcesReg (hcl : ClosedBelow k P) {m : Cardinal.{u}} (hm : m.IsRegular) (hmk : m ≤ k)
    (p : P) : ForcesReg p m.ord := by
  refine ⟨by rw [← Cardinal.ord_aleph0]; exact Cardinal.ord_le_ord.2 hm.aleph0_le, ?_⟩
  intro c hc q hq F hF
  obtain ⟨r, hr, h⟩ := decide_lt hcl (hc.trans_le (Cardinal.ord_le_ord.2 hmk))
    (fun i r => ∃ y < m.ord, F.rel r i y)
    (fun a q r hrq ⟨y, hy, h⟩ => ⟨y, hy, F.mono _ _ _ _ hrq h⟩) (p := q)
    (fun a ha q' hq' => hF.2 a ha q' hq')
  choose! y hy using h
  obtain ⟨b, hb, hb'⟩ := bdd hm hc y (fun i hi => (hy i hi).1)
  refine ⟨r, hr, b, hb, fun i hi s hs z hz => ?_⟩
  rw [hF.1 s (hs.trans hr) i z (y i) hz (F.mono _ _ _ _ hs (hy i hi).2)]
  exact hb' i hi

lemma forcesStrongLimit (hcl : ClosedBelow k P) (hk : k.IsInaccessible) (p : P) :
    ForcesStrongLimit p k.ord := by
  intro c hc X q hq
  have hcc : c.card < k := Cardinal.lt_ord.1 hc
  set μ : Cardinal.{u} := 2 ^ ((2 : Cardinal.{u}) ^ c.card) with hμ
  have hμk : μ < k := hk.isStrongPrelimit (hk.isStrongPrelimit hcc)
  have hμk' : μ.ord < k.ord := Cardinal.ord_lt_ord.2 hμk
  let D : Ordinal.{u} → Ordinal.{u} → P → Prop := fun i a r => X.rel r i a ∨ ∀ s ≤ r, ¬ X.rel s i a
  have Dm : ∀ i a q r, r ≤ q → D i a q → D i a r := by
    rintro i a q r hrq (h | h)
    · exact Or.inl (X.mono _ _ _ _ hrq h)
    · exact Or.inr fun s hs => h s (hs.trans hrq)
  have Dd : ∀ i a q, ∃ r ≤ q, D i a r := by
    intro i a q
    by_cases h : ∃ s ≤ q, X.rel s i a
    · obtain ⟨s, hs, h⟩ := h
      exact ⟨s, hs, Or.inl h⟩
    · exact ⟨q, le_rfl, Or.inr fun s hs h' => h ⟨s, hs, h'⟩⟩
  obtain ⟨r, hr, h⟩ := decide_lt hcl hμk' (fun i r => ∀ a < c, D i a r)
    (fun i q r hrq h a ha => Dm _ _ _ _ hrq (h a ha)) (p := q)
    (fun i _ q' _ => decide_lt hcl hc (D i) (Dm i) (fun a _ q'' _ => Dd i a q''))
  let g : μ.ord.ToType → Set c.ToType := fun i =>
    {a | X.rel r (Ordinal.ToType.toOrd i).1 (Ordinal.ToType.toOrd a).1}
  have hg : ¬ Function.Injective g := by
    intro hinj
    have := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_set, mk_toType, mk_toType, Cardinal.card_ord] at this
    exact absurd (Cardinal.cantor _) (not_lt.2 this)
  have main : ∃ i j, i < j ∧ j < μ.ord ∧ ∀ a < c, X.rel r i a ↔ X.rel r j a := by
    simp only [Function.Injective, not_forall] at hg
    obtain ⟨i, j, hij, hne⟩ := hg
    have h1 : ∀ a < c, X.rel r (Ordinal.ToType.toOrd i).1 a ↔ X.rel r (Ordinal.ToType.toOrd j).1 a := by
      intro a ha
      have := Set.ext_iff.1 hij (Ordinal.ToType.mk ⟨a, ha⟩)
      simpa [g, Ordinal.ToType.toOrd] using this
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨_, _, Subtype.coe_lt_coe.2 (Ordinal.ToType.mk.symm.lt_iff_lt.2 hl),
        (Ordinal.ToType.toOrd j).2, h1⟩
    · exact ⟨_, _, Subtype.coe_lt_coe.2 (Ordinal.ToType.mk.symm.lt_iff_lt.2 hl),
        (Ordinal.ToType.toOrd i).2, fun a ha => (h1 a ha).symm⟩
  obtain ⟨i, j, hij, hj, he⟩ := main
  refine ⟨r, hr, i, j, hij, hj.trans hμk', fun a ha s hs => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rcases h i (hij.trans hj) a ha with h' | h'
    · exact ⟨s, le_rfl, X.mono _ _ _ _ hs ((he a ha).1 h')⟩
    · exact (h' s hs hx).elim
  · rcases h j hj a ha with h' | h'
    · exact ⟨s, le_rfl, X.mono _ _ _ _ hs ((he a ha).2 h')⟩
    · exact (h' s hs hx).elim

lemma club_closure (hk : k.IsRegular) (hk' : ℵ₀ < k) (β : Ordinal.{u} → Ordinal.{u})
    (hβ : ∀ a < k.ord, β a < k.ord) : Club {d | ∀ a < d, β a < d} k.ord := by
  have hlim : IsSuccLimit k.ord := Cardinal.isSuccLimit_ord hk.aleph0_le
  constructor
  · intro a ha
    have : ∀ z, ∃ b, z < k.ord → b < k.ord ∧ ∀ x < z, β x < b := by
      intro z
      by_cases hz : z < k.ord
      · obtain ⟨b, hb, h⟩ := bdd hk hz β (fun i hi => hβ i (hi.trans hz))
        exact ⟨b, fun _ => ⟨hb, h⟩⟩
      · exact ⟨0, fun h => (hz h).elim⟩
    choose g hg using this
    refine ⟨Ordinal.nfp g (a + 1), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨n, hn⟩ := Ordinal.lt_nfp_iff.1 hx
      have hlt : g^[n] (a + 1) < k.ord := (Ordinal.iterate_le_nfp g (a + 1) n).trans_lt
        (nfp_lt_ord_of_isRegular hk hk'.ne' (fun i hi => (hg i hi).1) (hlim.add_one_lt ha))
      refine ((hg _ hlt).2 x hn).trans_le ?_
      rw [← Function.iterate_succ_apply' g n]
      exact Ordinal.iterate_le_nfp g (a + 1) (n + 1)
    · exact (lt_add_one a).trans_le (Ordinal.le_nfp g (a + 1))
    · exact nfp_lt_ord_of_isRegular hk hk'.ne' (fun i hi => (hg i hi).1) (hlim.add_one_lt ha)
  · intro d _ _ h a ha
    obtain ⟨b, hb, hab, hbd⟩ := h a ha
    exact (hb a hab).trans hbd

lemma stat_forces (hk : k.IsRegular) (hk' : ℵ₀ < k) (hcl : ClosedBelow k P) {S : Set Ordinal.{u}}
    (hS : Stat S k.ord) (p : P) : ForcesStat p S k.ord := by
  intro q _ C hC
  obtain ⟨f, hf, hd⟩ := build hcl q (fun a r => ∃ b, C.rel r b ∧ a < b ∧ b < k.ord)
    (fun a ha q' hq' => hC.1 a ha q' hq')
  have : ∀ a, ∃ b, a < k.ord → C.rel (f a) b ∧ a < b ∧ b < k.ord := by
    intro a
    by_cases ha : a < k.ord
    · obtain ⟨b, hb⟩ := (hf a ha).2
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose β hβ using this
  have hD := club_closure hk hk' β (fun a ha => (hβ a ha).2.2)
  have hD' : Club ({d | ∀ a < d, β a < d} ∩ {d | d ≠ 0}) k.ord := by
    constructor
    · intro a ha
      obtain ⟨b, hb, h1, h2⟩ := hD.1 a ha
      exact ⟨b, ⟨hb, (bot_le.trans_lt h1).ne'⟩, h1, h2⟩
    · intro d hd h0 h
      refine ⟨hD.2 d hd h0 fun a ha => ?_, h0⟩
      obtain ⟨b, hb, h1⟩ := h a ha
      exact ⟨b, hb.1, h1⟩
  obtain ⟨d, hdS, hdk, hdD, hd0⟩ := hS _ hD'
  obtain ⟨r, hr⟩ := hcl d hdk f (fun x y hxy hy => hd x y hxy (hy.trans hdk))
  have hpos : 0 < d := pos_iff_ne_zero.2 hd0
  have hrq : r ≤ q := (hr 0 hpos).trans (hf 0 (hpos.trans hdk)).1
  obtain ⟨s, hs, h⟩ := hC.2 d hdk hd0 r hrq (fun a ha t ht =>
    ⟨t, le_rfl, β a, C.mono _ _ _ (ht.trans (hr a ha)) (hβ a (ha.trans hdk)).1,
      (hβ a (ha.trans hdk)).2.1, hdD a ha⟩) r le_rfl
  exact ⟨s, hs.trans hrq, d, hdS, hdk, h⟩

lemma check_club {C : Set Ordinal.{u}} {o : Ordinal.{u}} (hC : Club C o) (p : P) :
    ForcesClub p (⟨fun _ a => a ∈ C, fun _ _ _ _ h => h⟩ : SetName.{u} P) o := by
  constructor
  · intro a ha q _
    obtain ⟨b, hb⟩ := hC.1 a ha
    exact ⟨q, le_rfl, b, hb⟩
  · intro d hd h0 q _ h r _
    refine ⟨r, le_rfl, hC.2 d hd h0 fun a ha => ?_⟩
    obtain ⟨_, _, h⟩ := h a ha q le_rfl
    exact h

lemma reg_of_forces {p : P} {d : Ordinal.{u}} (h : ForcesReg p d) :
    ∃ m : Cardinal.{u}, m.IsRegular ∧ m.ord = d := by
  have key : d.cof.ord = d := by
    by_contra hne
    have hlt := lt_of_le_of_ne (Ordinal.ord_cof_le d) hne
    obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := d) rfl
    obtain ⟨r, _, b, hb, H⟩ := h.2 _ hlt p le_rfl
      ⟨fun _ i y => ∃ hi : i < d.cof.ord, (f ⟨i, hi⟩).1 = y, fun _ _ _ _ _ h => h⟩
      ⟨by rintro q _ i y z ⟨hi, rfl⟩ ⟨_, rfl⟩; rfl,
        fun i hi q _ => ⟨q, le_rfl, _, (f ⟨i, hi⟩).2, hi, rfl⟩⟩
    have h1 := hf.iSup_add_one_eq
    have h2 : (⨆ i, (f i).1 + 1) ≤ b := Ordinal.iSup_le fun i =>
      Order.add_one_le_of_lt (H i.1 i.2 r le_rfl _ ⟨i.2, rfl⟩)
    rw [h1] at h2
    exact absurd hb (not_lt.2 h2)
  refine ⟨d.cof, ⟨?_, (Ordinal.cof_ord_cof d).ge⟩, key⟩
  rw [← Cardinal.ord_le_ord, key, Cardinal.ord_aleph0]
  exact h.1

lemma strong_of_forces {p : P} (h : ForcesStrongLimit p k.ord) : IsStrongPrelimit k := by
  by_contra hn
  obtain ⟨x, hx, hkx⟩ := Cardinal.not_isStrongPrelimit_iff.1 hn
  have : #k.ord.ToType ≤ #(Set x.ord.ToType) := by
    rw [Cardinal.mk_set, mk_toType, mk_toType, Cardinal.card_ord, Cardinal.card_ord]
    exact hkx
  obtain ⟨e⟩ := this
  obtain ⟨r, _, i, j, hij, hj, H⟩ := h x.ord (Cardinal.ord_lt_ord.2 hx)
    ⟨fun _ i a => ∃ (hi : i < k.ord) (ha : a < x.ord),
      Ordinal.ToType.mk ⟨a, ha⟩ ∈ e (Ordinal.ToType.mk ⟨i, hi⟩), fun _ _ _ _ _ h => h⟩ p le_rfl
  have : e (Ordinal.ToType.mk ⟨i, hij.trans hj⟩) = e (Ordinal.ToType.mk ⟨j, hj⟩) := by
    ext a
    obtain ⟨⟨a, ha⟩, rfl⟩ := Ordinal.ToType.mk.surjective a
    constructor
    · intro h
      obtain ⟨_, _, _, _, h⟩ := (H a ha r le_rfl).1 ⟨_, ha, h⟩
      exact h
    · intro h
      obtain ⟨_, _, _, _, h⟩ := (H a ha r le_rfl).2 ⟨_, ha, h⟩
      exact h
  have := Ordinal.ToType.mk.injective (e.injective this)
  exact hij.ne (congrArg Subtype.val this)

lemma part1 [Nonempty P] (hk : k.IsRegular) (hk' : ℵ₀ < k) (hcl : ClosedBelow k P)
    (S : Set Ordinal.{u}) : Stat S k.ord ↔ ∀ p : P, ForcesStat p S k.ord := by
  refine ⟨fun hS p => stat_forces hk hk' hcl hS p, fun h C hC => ?_⟩
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨r, _, d, hd⟩ := h p p le_rfl _ (check_club hC p)
  exact ⟨d, hd⟩

lemma part2 [Nonempty P] (hk : k.IsRegular) (hk' : ℵ₀ < k) (hcl : ClosedBelow k P) :
    Mahlo k ↔ ∀ p : P, ForcesMahlo p k.ord := by
  constructor
  · rintro ⟨hi, hS⟩ p
    refine ⟨by rw [← Cardinal.ord_aleph0]; exact Cardinal.ord_lt_ord.2 hk',
      forcesReg hcl hk le_rfl p, forcesStrongLimit hcl hi p, fun q hq C hC => ?_⟩
    obtain ⟨r, hr, d, ⟨m, hm, rfl⟩, hd, h⟩ := stat_forces hk hk' hcl hS p q hq C hC
    exact ⟨r, hr, _, hd, h, forcesReg hcl hm (Cardinal.ord_le_ord.1 hd.le) r⟩
  · intro h
    obtain ⟨p⟩ := ‹Nonempty P›
    obtain ⟨_, _, h3, h4⟩ := h p
    refine ⟨⟨hk', hk.le_cof_ord, strong_of_forces h3⟩, fun C hC => ?_⟩
    obtain ⟨r, _, d, hd, hdC, hr⟩ := h4 p le_rfl _ (check_club hC p)
    exact ⟨d, reg_of_forces hr, hd, hdC⟩

end

section
variable {k l : Cardinal.{u}}

lemma coll_le {q p : Coll k l} : q ≤ p ↔ ∀ i y, p.fn i = some y → q.fn i = some y := Iff.rfl

lemma coll_closed (hk : k.IsRegular) : ClosedBelow k (Coll k l) := by
  classical
  intro d hd f hf
  have comp : ∀ a < d, ∀ b < d, ∀ i y z, (f a).fn i = some y → (f b).fn i = some z → y = z := by
    intro a ha b hb i y z hy hz
    rcases lt_trichotomy a b with h | rfl | h
    · have := coll_le.1 (hf a b h hb) i y hy
      rw [hz] at this; exact (Option.some.inj this).symm
    · rw [hz] at hy; exact (Option.some.inj hy).symm
    · have := coll_le.1 (hf b a h ha) i z hz
      rw [hy] at this; exact Option.some.inj this
  refine ⟨⟨fun i => if h : ∃ y, ∃ a < d, (f a).fn i = some y then some h.choose else none, ?_⟩, ?_⟩
  · have hU : #(⋃ a : d.ToType, {i | (f (Ordinal.ToType.toOrd a).1).fn i ≠ none}) < k := by
      rw [Cardinal.card_iUnion_lt_iff_forall_of_isRegular hk
        (by rw [mk_toType]; exact Cardinal.lt_ord.1 hd)]
      exact fun a => (f _).small
    refine (Cardinal.mk_le_mk_of_subset ?_).trans_lt hU
    intro i hi
    by_cases h : ∃ y, ∃ a < d, (f a).fn i = some y
    · obtain ⟨y, a, ha, h⟩ := h
      refine Set.mem_iUnion.2 ⟨Ordinal.ToType.mk ⟨a, ha⟩, ?_⟩
      simp [Ordinal.ToType.toOrd, h]
    · exact (hi (dif_neg h)).elim
  · intro a ha
    rw [coll_le]
    intro i y hy
    have h : ∃ y, ∃ a < d, (f a).fn i = some y := ⟨y, a, ha, hy⟩
    show (if h : ∃ y, ∃ a < d, (f a).fn i = some y then some h.choose else none) = some y
    rw [dif_pos h]
    obtain ⟨b, hb, hb'⟩ := h.choose_spec
    rw [comp a ha b hb i _ _ hy hb']

lemma coll_ext (hk : k.IsRegular) (p : Coll k l) (i : k.ord.ToType) (y : l.ord.ToType)
    (hi : p.fn i = none) : ∃ q ≤ p, q.fn i = some y := by
  classical
  refine ⟨⟨Function.update p.fn i (some y), ?_⟩, ?_, by simp⟩
  · have : #(insert i {j | p.fn j ≠ none} : Set k.ord.ToType) < k :=
      (Cardinal.mk_insert_le).trans_lt
        (Cardinal.add_lt_of_lt hk.aleph0_le p.small (Cardinal.one_lt_aleph0.trans_le hk.aleph0_le))
    refine (Cardinal.mk_le_mk_of_subset ?_).trans_lt this
    intro j hj
    by_cases h : j = i
    · exact Or.inl h
    · right
      have hj' : Function.update p.fn i (some y) j ≠ none := hj
      rwa [Function.update_of_ne h] at hj'
  · rw [coll_le]
    intro j z hz
    have h : j ≠ i := by rintro rfl; rw [hi] at hz; cases hz
    show Function.update p.fn i (some y) j = some z
    rw [Function.update_of_ne h, hz]

end
end OMA_Helpers

open Cardinal Order OMA.S_mo_506018 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_506018.main := by
  intro k hk hk'
  refine ⟨fun P _ _ hcl => ⟨part1 hk hk' hcl, part2 hk hk' hcl⟩, fun l => ?_⟩
  haveI : Nonempty (Coll k l) := ⟨⟨fun _ => none, by simpa using hk.pos⟩⟩
  refine ⟨coll_closed hk, part2 hk hk' (coll_closed hk), fun hkl => ⟨fun i p => ?_, fun y p => ?_⟩⟩
  · cases h : p.fn i with
    | some y => exact ⟨p, le_rfl, y, h⟩
    | none =>
      have : Nonempty l.ord.ToType := by
        rw [← Cardinal.mk_ne_zero_iff, mk_toType, Cardinal.card_ord]
        exact (hk.pos.trans_le hkl).ne'
      obtain ⟨y⟩ := this
      obtain ⟨q, hq, h'⟩ := coll_ext hk p i y h
      exact ⟨q, hq, y, h'⟩
  · have : ∃ i, p.fn i = none := by
      by_contra hn
      push Not at hn
      have h1 := p.small
      rw [Cardinal.mk_congr (Equiv.subtypeUnivEquiv hn), mk_toType, Cardinal.card_ord] at h1
      exact h1.false
    obtain ⟨i, hi⟩ := this
    obtain ⟨q, hq, h'⟩ := coll_ext hk p i y hi
    exact ⟨q, hq, i, h'⟩
