import OMAStatements.S_mo_469516
import Mathlib

open Cardinal OMA.S_mo_469516

namespace OMA_Helpers
universe u

section
variable {A : Type u} [LinearOrder A] {k : Cardinal.{u}} {U : Ultrafilter (Set A)}

lemma nrm (h : NormalFine k U) (R : Set A → A → Prop)
    (hR : ∀ᶠ t in (U : Filter (Set A)), ∃ a ∈ t, R t a) :
    ∃ a, ∀ᶠ t in (U : Filter (Set A)), R t a := by
  classical
  obtain ⟨t0, a0, -, -⟩ := hR.exists
  obtain ⟨a, ha⟩ := h.normal (fun t => if h : ∃ a ∈ t, R t a then h.choose else a0) (by
    filter_upwards [hR] with t ht
    rw [dif_pos ht]
    exact ht.choose_spec.1)
  refine ⟨a, ?_⟩
  filter_upwards [hR, ha] with t ht hat
  rw [dif_pos ht] at hat
  rw [← hat]
  exact ht.choose_spec.2

lemma nrmAll (h : NormalFine k U) (P : Set A → A → Prop)
    (hP : ∀ a, ∀ᶠ t in (U : Filter (Set A)), P t a) :
    ∀ᶠ t in (U : Filter (Set A)), ∀ a ∈ t, P t a := by
  by_contra hc
  rw [← Ultrafilter.eventually_not] at hc
  obtain ⟨a, ha⟩ := nrm h (fun t a => ¬ P t a) (by
    filter_upwards [hc] with t ht
    push Not at ht
    exact ht)
  obtain ⟨t, h1, h2⟩ := (ha.and (hP a)).exists
  exact h1 h2

lemma ctb (h : NormalFine k U) (hk : ℵ₀ < k) (P : ℕ → Set A → Prop)
    (hP : ∀ n, ∀ᶠ t in (U : Filter (Set A)), P n t) :
    ∀ᶠ t in (U : Filter (Set A)), ∀ n, P n t := by
  filter_upwards [h.complete (ULift.{u} ℕ) (fun n => P n.down) (by simpa using hk)
    (fun n => hP n.down)] with t ht n
  exact ht ⟨n⟩

lemma cover (h : NormalFine k U) (s : Set A) (hs : #s < k) :
    ∀ᶠ t in (U : Filter (Set A)), s ⊆ t := by
  filter_upwards [h.complete s (fun a t => a.1 ∈ t) hs (fun a => h.fine a.1)] with t ht a ha
  exact ht ⟨a, ha⟩

lemma noLast (h : NormalFine k U) (hm : ∀ a : A, ∃ b, a < b) :
    ∀ᶠ t in (U : Filter (Set A)), ∀ a ∈ t, ∃ b ∈ t, a < b := by
  apply nrmAll h
  intro a
  obtain ⟨b, hb⟩ := hm a
  filter_upwards [h.fine b] with t ht
  exact ⟨b, ht, hb⟩

lemma cofSeq {C : Set A} {x : A} (hC : Lim C x) (hx : CofOmega x) :
    ∃ c : ℕ → A, (∀ n, c n ∈ C ∧ c n < x) ∧ ∀ a < x, ∃ n, a < c n := by
  obtain ⟨e, he, hc⟩ := hx
  choose c h1 h2 h3 using fun n => hC.2 (e n) (he n)
  exact ⟨c, fun n => ⟨h1 n, h3 n⟩, fun a ha =>
    (hc a ha).imp fun n hn => hn.trans_lt (h2 n)⟩

lemma omegaClosed (h : NormalFine k U) (hk : ℵ₀ < k) :
    ∀ᶠ t in (U : Filter (Set A)), ∀ x, Lim t x → CofOmega x → x ∈ t := by
  classical
  by_contra hc
  rw [← Ultrafilter.eventually_not] at hc
  have hc' : ∀ᶠ t in (U : Filter (Set A)), ∃ x, x ∉ t ∧ ∃ c : ℕ → A,
      (∀ n, c n ∈ t ∧ c n < x) ∧ ∀ a < x, ∃ n, a < c n := by
    filter_upwards [hc] with t ht
    push Not at ht
    obtain ⟨x, h1, h2, h3⟩ := ht
    exact ⟨x, h3, cofSeq h1 h2⟩
  obtain ⟨t0, x0, -⟩ := hc'.exists
  let g : Set A → A := fun t => if h : ∃ x, x ∉ t ∧ ∃ c : ℕ → A,
      (∀ n, c n ∈ t ∧ c n < x) ∧ ∀ a < x, ∃ n, a < c n then h.choose else x0
  have hg : ∀ᶠ t in (U : Filter (Set A)), g t ∉ t ∧ ∃ c : ℕ → A,
      (∀ n, c n ∈ t ∧ c n < g t) ∧ ∀ a < g t, ∃ n, a < c n := by
    filter_upwards [hc'] with t ht
    simp only [g, dif_pos ht]
    exact ht.choose_spec
  let q : Set A → ℕ → A := fun t => if h : ∃ c : ℕ → A,
      (∀ n, c n ∈ t ∧ c n < g t) ∧ ∀ a < g t, ∃ n, a < c n then h.choose else fun _ => x0
  have hq : ∀ᶠ t in (U : Filter (Set A)),
      (∀ n, q t n ∈ t ∧ q t n < g t) ∧ ∀ a < g t, ∃ n, a < q t n := by
    filter_upwards [hg] with t ht
    simp only [q, dif_pos ht.2]
    exact ht.2.choose_spec
  have hn : ∀ n, ∃ a, ∀ᶠ t in (U : Filter (Set A)), q t n = a := by
    intro n
    apply nrm h (fun t a => q t n = a)
    filter_upwards [hq] with t ht
    exact ⟨_, (ht.1 n).1, rfl⟩
  choose e he using hn
  have hall := (ctb h hk _ he).and (hq.and hg)
  obtain ⟨s, hs1, hs2, -⟩ := hall.exists
  obtain ⟨t, ⟨ht1, ht2, ht3⟩, hst⟩ := (hall.and (h.fine (g s))).exists
  have : g s = g t := by
    rcases lt_trichotomy (g s) (g t) with hl | hl | hl
    · obtain ⟨n, hn⟩ := ht2.2 _ hl
      have := (hs2.1 n).2
      rw [hs1 n] at this
      rw [ht1 n] at hn
      exact absurd this hn.asymm
    · exact hl
    · obtain ⟨n, hn⟩ := hs2.2 _ hl
      have := (ht2.1 n).2
      rw [ht1 n] at this
      rw [hs1 n] at hn
      exact absurd this hn.asymm
  exact ht3.1 (this ▸ hst)

lemma clubClosure {t : Set A} {d : A} (hd : IsLUB t d) (hl : ∀ a ∈ t, ∃ b ∈ t, a < b) :
    Club (Set.Iio d) (closureIn t) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨⟨b, hb, hxb⟩, -⟩
    obtain ⟨c, hc, hbc⟩ := hl b hb
    exact (hxb.trans_lt hbc).trans_le (hd.1 hc)
  · intro a ha
    obtain ⟨b, hb, hab⟩ := (lt_isLUB_iff hd).1 ha
    exact ⟨b, ⟨⟨b, hb, le_rfl⟩, .inl hb⟩, hab⟩
  · intro e he hL
    obtain ⟨b, hb, hab⟩ := (lt_isLUB_iff hd).1 he
    refine ⟨⟨b, hb, hab.le⟩, .inr ⟨hL.1, fun a ha => ?_⟩⟩
    obtain ⟨c, hc, hac, hce⟩ := hL.2 a ha
    rcases hc.2 with h | h
    · exact ⟨c, h, hac, hce⟩
    · obtain ⟨b, hb, h1, h2⟩ := h.2 a hac
      exact ⟨b, hb, h1, h2.trans hce⟩

lemma limLim {C : Set A} {x : A} (h : Lim {y | y ∈ C ∨ Lim C y} x) : Lim C x := by
  refine ⟨h.1, fun a ha => ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := h.2 a ha
  rcases hc with h | h
  · exact ⟨c, h, h1, h2⟩
  · obtain ⟨b, hb, h3, h4⟩ := h.2 a h1
    exact ⟨b, hb, h3, h4.trans h2⟩

lemma statFwd (h : NormalFine k U) (hk : ℵ₀ < k) (hm : ∀ a : A, ∃ b, a < b)
    (hsup : ∀ e : ℕ → A, ∃ d, IsLUB (Set.range e) d)
    (S : Set A) (hS : ∀ x ∈ S, CofOmega x) (hst : Stat Set.univ Set.univ S)
    (Nn : Set (Set A)) :
    ∀ᶠ t in (U : Filter (Set A)), ∀ d, IsLUB t d → Stat Nn (Set.Iio d) S := by
  classical
  by_contra hc
  rw [← Ultrafilter.eventually_not] at hc
  have hc' : ∀ᶠ t in (U : Filter (Set A)), ∃ C, ∃ d, IsLUB t d ∧ Club (Set.Iio d) C ∧
      ∀ x ∈ S, x ∉ C := by
    filter_upwards [hc] with t ht
    simp only [Stat] at ht
    push Not at ht
    obtain ⟨d, hd, C, -, h1, h2⟩ := ht
    exact ⟨C, d, hd, h1, h2⟩
  let G : Set A → Set A := fun t => if h : ∃ C, ∃ d, IsLUB t d ∧ Club (Set.Iio d) C ∧
      ∀ x ∈ S, x ∉ C then h.choose else ∅
  have hG : ∀ᶠ t in (U : Filter (Set A)), ∃ d, IsLUB t d ∧ Club (Set.Iio d) (G t) ∧
      ∀ x ∈ S, x ∉ G t := by
    filter_upwards [hc'] with t ht
    simp only [G, dif_pos ht]
    exact ht.choose_spec
  have hnl := noLast h hm
  have key : ∀ x, (∀ᶠ t in (U : Filter (Set A)), Lim (G t) x) →
      ∀ᶠ t in (U : Filter (Set A)), x ∈ G t := by
    intro x hx
    filter_upwards [hx, hG, hnl, h.fine x] with t h1 ⟨d, h2, h3, _⟩ h4 h5
    obtain ⟨b, hb, hxb⟩ := h4 x h5
    exact h3.2.2 x (hxb.trans_le (h2.1 hb)) h1
  have step : ∀ x : A, ∃ y, ∀ᶠ t in (U : Filter (Set A)), ∃ c ∈ G t, x < c ∧ c < y := by
    intro x
    apply nrm h (fun t y => ∃ c ∈ G t, x < c ∧ c < y)
    filter_upwards [hG, hnl, h.fine x] with t ⟨d, h2, h3, _⟩ h4 h5
    obtain ⟨b, hb, hxb⟩ := h4 x h5
    obtain ⟨c, hc, hxc⟩ := h3.2.1 x (hxb.trans_le (h2.1 hb))
    obtain ⟨b', hb', hcb⟩ := (lt_isLUB_iff h2).1 (h3.1 hc)
    exact ⟨b', hb', c, hc, hxc, hcb⟩
  choose nx hnx using step
  let C : Set A := {x | ∀ᶠ t in (U : Filter (Set A)), x ∈ G t}
  obtain ⟨x, hxS, hxC⟩ := hst {y | y ∈ C ∨ Lim C y} trivial ⟨fun _ _ => trivial, by
    intro a _
    let e : ℕ → A := fun n => nx^[n] a
    have he : ∀ n, e (n+1) = nx (e n) := fun n => Function.iterate_succ_apply' nx n a
    have hinc : ∀ n, e n < e (n+1) := by
      intro n
      obtain ⟨t, c, _, h1, h2⟩ := (hnx (e n)).exists
      rw [he]
      exact h1.trans h2
    obtain ⟨x, hx⟩ := hsup e
    have hlt : ∀ n, e n < x := fun n => (hinc n).trans_le (hx.1 ⟨n+1, rfl⟩)
    refine ⟨x, .inl (key x ?_), hlt 0⟩
    filter_upwards [ctb h hk _ (fun n => hnx (e n))] with t ht
    refine ⟨⟨a, hlt 0⟩, fun b hb => ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_isLUB_iff hx).1 hb
    obtain ⟨c, hc, h1, h2⟩ := ht n
    rw [← he] at h2
    exact ⟨c, hc, hn.trans h1, h2.trans (hlt _)⟩, fun d _ hd => .inr (limLim hd)⟩
  have hxC' : ∀ᶠ t in (U : Filter (Set A)), x ∈ G t := by
    rcases hxC with h1 | h1
    · exact h1
    · apply key
      obtain ⟨c, hc1, hc2⟩ := cofSeq h1 (hS x hxS)
      filter_upwards [ctb h hk _ (fun n => (hc1 n).1)] with t ht
      refine ⟨h1.1, fun a ha => ?_⟩
      obtain ⟨n, hn⟩ := hc2 a ha
      exact ⟨c n, ht n, hn, (hc1 n).2⟩
  obtain ⟨t, h1, d, _, _, h2⟩ := (hxC'.and hG).exists
  exact h2 x hxS h1

lemma solov (h : NormalFine k U) (hk : ℵ₀ < k) (hm : ∀ a : A, ∃ b, a < b)
    (hsup : ∀ s : Set A, #s < k → ∃ d, IsLUB s d)
    (S : A → Set A) (hS : ∀ a, ∀ x ∈ S a, CofOmega x)
    (hdis : ∀ a b x, x ∈ S a → x ∈ S b → a = b)
    (hst : ∀ a, Stat Set.univ Set.univ (S a))
    (Nn : Set (Set A)) (hN : ∀ᶠ t in (U : Filter (Set A)), t ∈ Nn)
    (hcl : ∀ t ∈ Nn, closureIn t ∈ Nn) :
    ∀ᶠ t in (U : Filter (Set A)), t ∈ Solovay k Nn S := by
  have h1 := nrmAll h (fun t a => ∀ d, IsLUB t d → Stat Nn (Set.Iio d) (S a))
    (fun a => statFwd h hk hm
      (fun e => hsup _ ((Set.countable_range e).le_aleph0.trans_lt hk))
      (S a) (hS a) (hst a) Nn)
  have h2 := nrmAll h (fun t y => ∀ b, y ∈ S b → b ∈ t) (fun y => by
    by_cases hy : ∃ b, y ∈ S b
    · obtain ⟨b, hb⟩ := hy
      filter_upwards [h.fine b] with t ht c hc
      exact hdis b c y hb hc ▸ ht
    · exact Filter.Eventually.of_forall fun t b hb => (hy ⟨b, hb⟩).elim)
  filter_upwards [h1, h2, hN, h.small, noLast h hm, omegaClosed h hk] with t h1 h2 h3 h4 h5 h6
  obtain ⟨d, hd⟩ := hsup t h4
  refine ⟨h3, h4, h5, d, hd, Set.ext fun a => ⟨fun ha => h1 a ha d hd, fun ha => ?_⟩⟩
  obtain ⟨x, hxS, hx⟩ := ha _ (hcl t h3) (clubClosure hd h5)
  exact h2 x (hx.2.elim id fun hL => h6 x hL (hS a x hxS)) a hxS

lemma posLt [WellFoundedLT A] {x : Set A} {a a' : A} (ha : a ∈ x) (haa : a < a') :
    Ordinal.type (fun b c : {b // b ∈ x ∧ b < a} => b < c) <
    Ordinal.type (fun b c : {b // b ∈ x ∧ b < a'} => b < c) := by
  refine PrincipalSeg.ordinal_type_lt
    ⟨⟨⟨fun b => ⟨b.1, b.2.1, b.2.2.trans haa⟩, fun b c hbc => ?_⟩, Iff.rfl⟩, ⟨a, ha, haa⟩, ?_⟩
  · exact Subtype.ext (congrArg (fun z => z.1) hbc)
  · intro b
    constructor
    · rintro ⟨c, rfl⟩
      exact c.2.2
    · intro hb
      exact ⟨⟨b.1, b.2.1, hb⟩, rfl⟩

lemma posInj [WellFoundedLT A] {x t s : Set A} (ht : t ⊆ x) (hs : s ⊆ x)
    (h : pos x t ⊆ pos x s) : t ⊆ s := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := h ⟨a, ha, rfl⟩
  rcases lt_trichotomy a b with hl | hl | hl
  · exact absurd hab (posLt (ht ha) hl).ne'
  · exact hl ▸ hb
  · exact absurd hab (posLt (hs hb) hl).ne

end

lemma bdd {l : Cardinal.{u}} (hl : l.IsRegular) (s : Set (L l)) (hs : #s < l) :
    ∃ d, ∀ b ∈ s, b < d := by
  by_contra hc
  push Not at hc
  have h1 : IsCofinal s := fun a => hc a
  have h2 := Order.cof_le h1
  rw [Ordinal.cof_toType, hl.cof_ord] at h2
  exact absurd hs h2.not_gt

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_469516.main := by
  intro k l hk hl hk0 hkl U Nn h hN
  have hm : ∀ a : L l, ∃ b, a < b := fun a => by
    obtain ⟨d, hd⟩ := bdd hl {a} (by simpa using (one_lt_aleph0.trans hk0).trans hkl)
    exact ⟨d, hd a rfl⟩
  have hsup : ∀ s : Set (L l), #s < k → ∃ d, IsLUB s d := fun s hs => by
    obtain ⟨d, hd⟩ := bdd hl s (hs.trans hkl)
    have hne : (upperBounds s).Nonempty := ⟨d, fun b hb => (hd b hb).le⟩
    exact ⟨wellFounded_lt.min _ hne, wellFounded_lt.min_mem _ hne,
      fun b hb => not_lt.1 (wellFounded_lt.not_lt_min _ hb)⟩
  refine ⟨fun s hs => ?_, fun x s hs hx => ?_, ?_⟩
  · obtain ⟨t, h1, h2, h3⟩ := (hN.and (h.small.and (cover h s hs))).exists
    exact ⟨t, h1, h2, h3⟩
  · obtain ⟨t, h1, h2, h3⟩ := (hN.and (h.small.and (cover h s hs))).exists
    refine ⟨t, h1, h2, hx.1, fun a ha => ?_⟩
    obtain ⟨b, hb, h4⟩ := hx.2 a ha
    exact ⟨b, h3 hb, h4⟩
  intro S hcl hS hdis hst
  have hX := solov h hk0 hm hsup S hS hdis hst Nn hN hcl
  have huniq : ∀ t ∈ Solovay k Nn S, ∀ s ∈ Solovay k Nn S, ∀ d, IsLUB t d → IsLUB s d →
      t = s := by
    rintro t ⟨-, -, -, d1, h1, h2⟩ s ⟨-, -, -, d2, h3, h4⟩ d h5 h6
    rw [h2, h4, h1.unique h5, h3.unique h6]
  refine ⟨hX, huniq, ?_, ?_⟩
  · intro t ht
    obtain ⟨y, hy, hty⟩ := (hX.and (cover h t ht)).exists
    obtain ⟨dy, hdy, -⟩ := hy.2.2.2
    let D : Set (L l) := {d | ∃ x ∈ Solovay k Nn S, t ⊆ x ∧ IsLUB x d}
    have hD : D.Nonempty := ⟨dy, y, hy, hty, hdy⟩
    obtain ⟨x, hx, htx, hxd⟩ := wellFounded_lt.min_mem D hD
    refine ⟨x, ⟨hx, htx, fun z hz htz d e hd he => ?_⟩, ?_⟩
    · rw [hd.unique hxd]
      exact not_lt.1 (wellFounded_lt.not_lt_min D (x := e) ⟨z, hz, htz, he⟩)
    · rintro z ⟨hz, htz, hmin⟩
      obtain ⟨e, he, -⟩ := hz.2.2.2
      have h1 := hmin x hx htx _ _ he hxd
      have h2 := not_lt.1 (wellFounded_lt.not_lt_min D (x := e) ⟨z, hz, htz, he⟩)
      exact huniq z hz x hx e he (le_antisymm h1 h2 ▸ hxd)
  · rintro t s x ⟨hx, htx, -⟩ ⟨-, hsx, -⟩
    refine ⟨?_, fun he => (posInj htx hsx he.subset).antisymm (posInj hsx htx he.symm.subset)⟩
    rintro o ⟨a, -, rfl⟩
    rw [Cardinal.lt_ord, Ordinal.card_type]
    exact (Cardinal.mk_le_mk_of_subset (s := {b | b ∈ x ∧ b < a}) (t := x)
      fun b hb => hb.1).trans_lt hx.2.1
