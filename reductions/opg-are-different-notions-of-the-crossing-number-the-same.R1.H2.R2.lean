import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R1
import Mathlib

/-!
# An induced matching of crossing edges suffices

Replace each edge by a path of length four. A good drawing lifts to this
graph without increasing either count. On the first subdivision cut
before all crossing points. On the second, choose the cut so only the
half touching a first-round midpoint can be active. Consequently all
edges whose interiors meet other edges form an induced matching.
Both endpoints of each active edge are private subdivision vertices.

Conversely, suppressing the subdivision vertices cannot increase either
count. If the arcs to be joined meet before their common endpoint, use
the first contact along one of them and trim the two tails. In both
directions we charge each crossing to a crossing at the very same point.

Choose a drawing with the fewest crossings under the optimal pair budget.
A counterexample gives a drawing of the twice subdivided graph which
admits no strict improvement in the crossing count under its pair budget.
It suffices to rule this out in two cases, according to whether one member
of a repeated pair meets no third edge. Neither improvement is assumed
to preserve the matching, the vertex positions or the set of pairs.

Credit: @winsid96
-/

namespace OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2

open Set OMA.S_opg_are_different_notions_of_the_crossing_number_the_same

/-- A repeated pair with a member meeting no third edge. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (J : SimpleGraph (V ⊕ G.edgeSet)),
    (∀ i, i ∈ J.edgeSet ↔ ∃ d : G.Dart,
      s(Sum.inl d.fst, Sum.inr (⟨d.edge,d.edge_mem⟩ : G.edgeSet)) = i) →
    ∀ K : SimpleGraph ((V ⊕ G.edgeSet) ⊕ J.edgeSet),
    (∀ i, i ∈ K.edgeSet ↔ ∃ d : J.Dart,
      s(Sum.inl d.fst, Sum.inr (⟨d.edge,d.edge_mem⟩ : J.edgeSet)) = i) →
    ∀ F : Drawing K, F.Good →
    (∀ a b, (a,b) ∈ F.crossingPairs → ∃ (i : G.edgeSet) (e : J.edgeSet),
      a = s(Sum.inl (Sum.inr i),Sum.inr e)) →
    (∀ a b c d, (a,b) ∈ F.crossingPairs → (c,d) ∈ F.crossingPairs → a ≠ c →
      ∀ x ∈ a, ∀ y ∈ c, x ≠ y ∧ ¬K.Adj x y) →
    F.crossingPairs.ncard < F.crossings.ncard →
    (∃ a b, (a,b) ∈ F.crossingPairs ∧
      (∀ c, (a,c) ∈ F.crossingPairs → c = b) ∧
      ∃ z w : P, z ≠ w ∧ (a,b,z) ∈ F.crossings ∧ (a,b,w) ∈ F.crossings) →
    ∃ E : Drawing K, E.Good ∧ E.crossingPairs.ncard ≤ F.crossingPairs.ncard ∧
      E.crossings.ncard < F.crossings.ncard

/-- Every member of a repeated pair also meets a third edge. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (J : SimpleGraph (V ⊕ G.edgeSet)),
    (∀ i, i ∈ J.edgeSet ↔ ∃ d : G.Dart,
      s(Sum.inl d.fst, Sum.inr (⟨d.edge,d.edge_mem⟩ : G.edgeSet)) = i) →
    ∀ K : SimpleGraph ((V ⊕ G.edgeSet) ⊕ J.edgeSet),
    (∀ i, i ∈ K.edgeSet ↔ ∃ d : J.Dart,
      s(Sum.inl d.fst, Sum.inr (⟨d.edge,d.edge_mem⟩ : J.edgeSet)) = i) →
    ∀ F : Drawing K, F.Good →
    (∀ a b, (a,b) ∈ F.crossingPairs → ∃ (i : G.edgeSet) (e : J.edgeSet),
      a = s(Sum.inl (Sum.inr i),Sum.inr e)) →
    (∀ a b c d, (a,b) ∈ F.crossingPairs → (c,d) ∈ F.crossingPairs → a ≠ c →
      ∀ x ∈ a, ∀ y ∈ c, x ≠ y ∧ ¬K.Adj x y) →
    F.crossingPairs.ncard < F.crossings.ncard →
    (¬ ∃ a b, (a,b) ∈ F.crossingPairs ∧
      (∀ c, (a,c) ∈ F.crossingPairs → c = b) ∧
      ∃ z w : P, z ≠ w ∧ (a,b,z) ∈ F.crossings ∧ (a,b,w) ∈ F.crossings) →
    ∃ E : Drawing K, E.Good ∧ E.crossingPairs.ncard ≤ F.crossingPairs.ncard ∧
      E.crossings.ncard < F.crossings.ncard

lemma initial {x y : P} (f : Path x y) (hf : Function.Injective f)
    (t : unitInterval) (ht : 0 < t) :
    ∃ g : Path x (f t), Function.Injective g ∧ range g = f '' Icc 0 t := by
  refine ⟨(f.subpath 0 t).cast f.source.symm rfl, ?_, ?_⟩
  · intro u v huv
    change f (Icc.convexComb 0 t u) = f (Icc.convexComb 0 t v) at huv
    have hh := congrArg (fun r : unitInterval => (r : ℝ)) (hf huv)
    simp only [Icc.convexComb, show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, zero_add] at hh
    exact Subtype.ext (mul_right_cancel₀ (show (t : ℝ) ≠ 0 from ne_of_gt ht) hh)
  · exact f.range_subpath_of_le 0 t ht.le

lemma reverse_inj {x y : P} (f : Path x y) (hf : Function.Injective f) :
    Function.Injective f.symm :=
  fun _ _ h => unitInterval.symm_inj.mp (hf h)

lemma injective_join {x y z : P} (f : Path x y) (g : Path y z)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ w ∈ range f, w ∈ range g → w = y) :
    Function.Injective (f.trans g) := by
  have he : ∀ u v : unitInterval, f u = g v → v = 0 := by
    intro u v huv
    apply hg
    exact (h _ ⟨u, huv⟩ ⟨v, rfl⟩).trans g.source.symm
  intro u v huv
  rw [Path.trans_apply, Path.trans_apply] at huv
  split_ifs at huv with hu hv hv
  · have hh := congrArg Subtype.val (hf huv)
    apply Subtype.ext
    dsimp at hh
    linarith
  · have hh := congrArg Subtype.val (he _ _ huv)
    simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl] at hh
    linarith
  · have hh := congrArg Subtype.val (he _ _ huv.symm)
    simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl] at hh
    linarith
  · have hh := congrArg Subtype.val (hg huv)
    apply Subtype.ext
    dsimp at hh
    linarith

/-- Truncate the first arc where it first meets the second. -/
lemma splice {x y z : P} (f : Path x z) (g : Path y z)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hx : x ∉ range g) (hy : y ∉ range f) :
    ∃ p : Path x y, Function.Injective p ∧ range p ⊆ range f ∪ range g := by
  have hcl : IsClosed (f ⁻¹' range g) :=
    (isCompact_range g.continuous).isClosed.preimage f.continuous
  have hne : (f ⁻¹' range g).Nonempty := ⟨1, 1, g.target.trans f.target.symm⟩
  obtain ⟨t, ht, hmin⟩ := hcl.isCompact.exists_isLeast hne
  obtain ⟨s, hst⟩ := ht
  have ht0 : 0 < t := lt_of_le_of_ne unitInterval.nonneg' (by
    intro he
    subst t
    exact hx ⟨s, hst.trans f.source⟩)
  have hs0 : 0 < s := lt_of_le_of_ne unitInterval.nonneg' (by
    intro he
    subst s
    exact hy ⟨t, hst.symm.trans g.source⟩)
  obtain ⟨a, ha, ha'⟩ := initial f hf t ht0
  obtain ⟨b, hb, hb'⟩ := initial g hg s hs0
  let B := b.symm.cast hst.symm rfl
  have hB : range B = g '' Icc 0 s := b.symm_range.trans hb'
  refine ⟨a.trans B, injective_join a B ha (reverse_inj b hb) ?_, ?_⟩
  · intro w hw hw'
    rw [ha'] at hw
    rw [hB] at hw'
    obtain ⟨u, hu, rfl⟩ := hw
    have htu : t ≤ u := hmin (image_subset_range _ _ hw')
    rw [le_antisymm hu.2 htu]
  · rw [Path.trans_range, ha', hB]
    exact union_subset_union (image_subset_range _ _) (image_subset_range _ _)

lemma interior_ne {a b : P} {p : Path a b} (h : Function.Injective p)
    {t : unitInterval} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    p t ≠ a ∧ p t ≠ b := by
  constructor
  · intro he
    have ht0 : t = 0 := h (he.trans p.source.symm)
    exact ht.1.ne (congrArg Subtype.val ht0).symm
  · intro he
    have ht1 : t = 1 := h (he.trans p.target.symm)
    exact ht.2.ne (congrArg Subtype.val ht1)

lemma arc_parts {V : Type} {G : SimpleGraph V} (D : Drawing G) (d : G.Dart)
    (w : P) (hw : w ∈ range (D.arc d)) :
    w = D.pos d.fst ∨ w = D.pos d.snd ∨ w ∈ D.inner d.edge := by
  obtain ⟨t, rfl⟩ := hw
  rcases (unitInterval.nonneg' (t := t)).eq_or_lt with h | h
  · exact Or.inl (by rw [← h, Path.source])
  rcases (unitInterval.le_one' (t := t)).eq_or_lt with he | he
  · exact Or.inr (Or.inl (by rw [he, Path.target]))
  right; right
  exact mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨rfl, t, ⟨h, he⟩, rfl⟩⟩

lemma not_pos {V : Type} {G : SimpleGraph V} (D : Drawing G)
    {e : Sym2 V} {w : P} (hw : w ∈ D.inner e) : w ∉ range D.pos := by
  obtain ⟨d, hd⟩ := mem_iUnion.mp hw
  obtain ⟨_, t, ht, rfl⟩ := mem_iUnion.mp hd
  exact D.arc_avoids d t ht

/-- It suffices to choose a suitable path separately for each dart.
Orient by a fixed enumeration to make the two paths agree up to reversal. -/
lemma realize {V : Type} [Fintype V] (G : SimpleGraph V)
    (u : V → P) (hu : Function.Injective u) (A : Sym2 V → Set P)
    (h : ∀ d : G.Dart, ∃ p : Path (u d.fst) (u d.snd), Function.Injective p ∧
      ∀ w ∈ range p, w ≠ u d.fst → w ≠ u d.snd → w ∈ A d.edge ∧ w ∉ range u) :
    ∃ D : Drawing G, D.pos = u ∧ ∀ e, D.inner e ⊆ A e := by
  classical
  choose p hp hA using h
  let i := Fintype.equivFin V
  let q := fun (d : G.Dart) =>
    if i d.fst < i d.snd then p d else (p d.symm).symm
  have hq : ∀ d, Function.Injective (q d) := by
    intro d
    by_cases hl : i d.fst < i d.snd
    · rw [show q d = p d from if_pos hl]
      exact hp d
    · rw [show q d = (p d.symm).symm from if_neg hl]
      exact reverse_inj _ (hp d.symm)
  have hs : ∀ d, q d.symm = (q d).symm := by
    intro d
    have hne := i.injective.ne d.fst_ne_snd
    rcases lt_or_gt_of_ne hne with hl | hl
    · simp [q, hl, not_lt.mpr hl.le]
      rfl
    · simp [q, hl, not_lt.mpr hl.le]
      exact (p d.symm).symm_symm.symm
  have hmem : ∀ d (t : unitInterval), (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
      q d t ∈ A d.edge ∧ q d t ∉ range u := by
    intro d t ht
    obtain ⟨hf, he⟩ := interior_ne (hq d) ht
    by_cases hl : i d.fst < i d.snd
    · refine hA d _ ?_ hf he
      exact ⟨t, by rw [show q d = p d from if_pos hl]⟩
    · rw [← d.edge_symm]
      refine hA d.symm (q d t) ?_ he hf
      refine ⟨unitInterval.symm t, ?_⟩
      rw [show q d = (p d.symm).symm from if_neg hl]
      rfl
  let D : Drawing G := ⟨u, hu, q, hq, hs, fun d t ht => (hmem d t ht).2⟩
  refine ⟨D, rfl, ?_⟩
  intro e w hw
  obtain ⟨d, hd⟩ := mem_iUnion.mp hw
  obtain ⟨rfl, t, ht, rfl⟩ := mem_iUnion.mp hd
  exact (hmem d t ht).1

/-- A relation with witnesses on the right and unique preimages gives a
size bound without picking any global map on nonedges. -/
lemma charge {α β : Type} {A : Set α} {B : Set β} (hb : B.Finite) (R : α → β → Prop)
    (h : ∀ a ∈ A, ∃ b ∈ B, R a b)
    (hi : ∀ a a' b, R a b → R a' b → a = a') : A.Finite ∧ A.ncard ≤ B.ncard := by
  classical
  rcases A.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · simp [he]
  choose f hf hr using h
  let F (x : α) : β := if hx : x ∈ A then f x hx else f a ha
  have hm : MapsTo F A B := by
    intro x hx
    simpa [F, hx] using hf x hx
  have hinj : InjOn F A := by
    intro x hx y hy he
    apply hi x y (F x)
    · simpa only [F, dif_pos hx] using hr x hx
    · rw [he]
      simpa only [F, dif_pos hy] using hr y hy
  exact ⟨hb.of_injOn hm hinj, ncard_le_ncard_of_injOn F (fun _ hx => hm hx) hinj hb⟩

/-- To compare both statistics it is enough to charge each crossing to
one at the same point, with unambiguous ownership of each charged edge. -/
lemma compare_drawings {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
    (D : Drawing G) (E : Drawing J) (hE : E.Good) (R : Sym2 V → Sym2 W → Prop)
    (hu : ∀ e e' f, R e f → R e' f → e = e')
    (hc : ∀ a b z, (a,b,z) ∈ D.crossings →
      ∃ i j, (i,j,z) ∈ E.crossings ∧ R a i ∧ R b j) :
    D.Good ∧ D.crossings.ncard ≤ E.crossings.ncard ∧
      D.crossingPairs.ncard ≤ E.crossingPairs.ncard := by
  have ht := charge (A := D.crossings) hE
    (fun t u => R t.1 u.1 ∧ R t.2.1 u.2.1 ∧ t.2.2 = u.2.2)
    (by
      rintro ⟨a,b,z⟩ hab
      obtain ⟨i,j,hh,hai,hbj⟩ := hc a b z hab
      exact ⟨(i,j,z),hh,hai,hbj,rfl⟩)
    (by
      rintro ⟨a,b,z⟩ ⟨a',b',z'⟩ ⟨i,j,w⟩ ⟨ha,hb,hz⟩ ⟨ha',hb',hz'⟩
      exact Prod.ext (hu _ _ _ ha ha') (Prod.ext (hu _ _ _ hb hb') (hz.trans hz'.symm)))
  refine ⟨ht.1, ht.2, ?_⟩
  have hp : E.crossingPairs.Finite := by
    have hfin : E.crossings.Finite := hE
    apply (hfin.image (fun t => (t.1,t.2.1))).subset
    rintro ⟨i,j⟩ ⟨hi,hj,hne,z,hz⟩
    exact ⟨(i,j,z),⟨hi,hj,hne,hz⟩,rfl⟩
  refine (charge (A := D.crossingPairs) hp (fun t u => R t.1 u.1 ∧ R t.2 u.2) ?_ ?_).2
  · rintro ⟨a,b⟩ ⟨ha,hb,hne,z,hz⟩
    obtain ⟨i,j,⟨hi,hj,hij,hz'⟩,hai,hbj⟩ := hc a b z ⟨ha,hb,hne,hz⟩
    exact ⟨(i,j),⟨hi,hj,hij,z,hz'⟩,hai,hbj⟩
  · rintro ⟨a,b⟩ ⟨a',b'⟩ ⟨i,j⟩ ⟨ha,hb⟩ ⟨ha',hb'⟩
    exact Prod.ext (hu _ _ _ ha ha') (hu _ _ _ hb hb')

/-- Suppress the distinct private vertices of a one-subdivision.
Even if the two halves of an edge cross each other repeatedly, truncating
at a first intersection adds no new point to their combined trace. -/
lemma suppress {V W : Type} [Fintype V] {G : SimpleGraph V} {J : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f) (m : G.Dart → W)
    (hs : ∀ d, m d.symm = m d) (hdis : ∀ v d, f v ≠ m d)
    (hm : ∀ d d', m d = m d' → d.edge = d'.edge)
    (ha : ∀ d, J.Adj (f d.fst) (m d)) (E : Drawing J) (hE : E.Good) :
    ∃ D : Drawing G, D.Good ∧ D.crossings.ncard ≤ E.crossings.ncard ∧
      D.crossingPairs.ncard ≤ E.crossingPairs.ncard := by
  let u : V → P := E.pos ∘ f
  have hu : Function.Injective u := E.pos_inj.comp hf
  let L := fun d : G.Dart => (⟨(f d.fst, m d), ha d⟩ : J.Dart)
  let A := fun e : Sym2 V => {w | ∃ d : G.Dart, d.edge = e ∧
    (w = E.pos (m d) ∨ w ∈ E.inner (L d).edge)}
  have hpart : ∀ d : G.Dart, ∀ w ∈ range (E.arc (L d)), w ≠ u d.fst →
      w ∈ A d.edge ∧ w ∉ range u := by
    intro d w hw hne
    rcases arc_parts E _ _ hw with h | h | h
    · exact (hne h).elim
    · refine ⟨⟨d,rfl,Or.inl h⟩, ?_⟩
      rintro ⟨v,hv⟩
      exact hdis v d (E.pos_inj (hv.trans h))
    · refine ⟨⟨d,rfl,Or.inr h⟩, ?_⟩
      rintro ⟨v,hv⟩
      exact not_pos E h ⟨f v,hv⟩
  have havoid : ∀ d : G.Dart, u d.snd ∉ range (E.arc (L d)) := by
    intro d h
    exact (hpart d _ h (hu.ne d.snd_ne_fst)).2 ⟨d.snd,rfl⟩
  have paths : ∀ d : G.Dart, ∃ p : Path (u d.fst) (u d.snd), Function.Injective p ∧
      ∀ w ∈ range p, w ≠ u d.fst → w ≠ u d.snd → w ∈ A d.edge ∧ w ∉ range u := by
    intro d
    let g : Path (u d.snd) (E.pos (m d)) :=
      (E.arc (L d.symm)).cast rfl (congrArg E.pos (hs d).symm)
    obtain ⟨p, hp, hr⟩ := splice (E.arc (L d)) g (E.arc_inj _) (E.arc_inj (L d.symm))
      (havoid d.symm) (havoid d)
    refine ⟨p,hp,?_⟩
    intro w hw hx hy
    rcases hr hw with hw' | hw'
    · exact hpart d w hw' hx
    · simpa only [SimpleGraph.Dart.edge_symm] using hpart d.symm w hw' hy
  obtain ⟨D, _, hD⟩ := realize G u hu A paths
  let R := fun (e : Sym2 V) (i : Sym2 W) => ∃ d : G.Dart, d.edge = e ∧ (L d).edge = i
  have huniq : ∀ a b i, R a i → R b i → a = b := by
    rintro _ _ _ ⟨d,rfl,rfl⟩ ⟨d',rfl,he⟩
    rcases Sym2.eq_iff.mp he with h | h
    · exact hm d d' h.2.symm
    · exact (hdis _ _ h.1).elim
  refine ⟨D, compare_drawings D E hE R huniq ?_⟩
  rintro a b z ⟨_,_,hne,hza,hzb⟩
  obtain ⟨d, rfl, hd⟩ := hD a hza
  obtain ⟨r, rfl, hr⟩ := hD b hzb
  have hrd : R d.edge (L d).edge := ⟨d,rfl,rfl⟩
  have hrr : R r.edge (L r).edge := ⟨r,rfl,rfl⟩
  have hdif : (L d).edge ≠ (L r).edge := fun he => hne (huniq _ _ _ (he ▸ hrd) hrr)
  refine ⟨(L d).edge, (L r).edge, ⟨(L d).edge_mem, (L r).edge_mem, hdif, ?_⟩, hrd, hrr⟩
  rcases hd with hd | hd <;> rcases hr with hr | hr
  · exact (hne (hm d r (E.pos_inj (hd.symm.trans hr)))).elim
  · exact (not_pos E hr ⟨m d,hd.symm⟩).elim
  · exact (not_pos E hd ⟨m r,hr.symm⟩).elim
  · exact ⟨hd,hr⟩

lemma early {x y : P} (f : Path x y) (C : Set P) (hc : C.Finite) (hx : x ∉ C) :
    ∃ t : unitInterval, 0 < t ∧ t < 1 ∧ ∀ u ≤ t, f u ∉ C := by
  have hcl : IsClosed (insert 1 (f ⁻¹' C)) :=
    isClosed_singleton.union (hc.isClosed.preimage f.continuous)
  obtain ⟨s, hs, hmin⟩ := hcl.isCompact.exists_isLeast (insert_nonempty _ _)
  have hs0 : (0 : unitInterval) < s := lt_of_le_of_ne unitInterval.nonneg' (by
    intro he
    subst s
    rcases hs with h | h
    · exact zero_ne_one h
    · exact hx (by simpa using h))
  obtain ⟨t, ht, hts⟩ := exists_between hs0
  exact ⟨t,ht,hts.trans_le unitInterval.le_one', fun u hu h =>
    (hu.trans_lt hts).not_ge (hmin (mem_insert_of_mem _ h))⟩

/-- Cut before every point of C. The two open halves have disjoint labels,
and the label is constant on C. -/
lemma split_one {V : Type} {G : SimpleGraph V} (D : Drawing G)
    (C : Set P) (hc : C.Finite) (hn : ∀ v, D.pos v ∉ C) (e : G.edgeSet)
    (d : G.Dart) (he : d.edge = e.val) :
    ∃ (w : P) (tag : P → V), w ∈ D.inner e.val ∧ w ∉ C ∧
      (∀ y ∈ C, tag y = d.snd) ∧
      ∀ d : G.Dart, d.edge = e.val → ∃ p : Path (D.pos d.fst) w,
        Function.Injective p ∧ ∀ y ∈ range p, y ≠ D.pos d.fst → y ≠ w →
          y ∈ D.inner e.val ∧ tag y = d.fst := by
  classical
  let f := D.arc d
  obtain ⟨t, ht, ht1, hC⟩ := early f C hc (hn d.fst)
  obtain ⟨a, ha, har⟩ := initial f (D.arc_inj d) t ht
  let tag := fun w : P => if w ∈ range a then d.fst else d.snd
  have htag : ∀ w ∈ C, tag w = d.snd := by
    intro w hw
    apply if_neg
    rw [har]
    rintro ⟨r,hr,rfl⟩
    exact hC r hr.2 hw
  have him : ∀ r : unitInterval, 0 < r → r < 1 → f r ∈ D.inner e.val := by
    intro r hr hr'
    exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨he,r,⟨hr,hr'⟩,rfl⟩⟩
  refine ⟨f t,tag,him t ht ht1,hC t le_rfl,htag,?_⟩
  intro r hr
  rcases (SimpleGraph.dart_edge_eq_iff r d).mp (hr.trans he.symm) with rfl | rfl
  · refine ⟨a,ha,?_⟩
    intro y hy hx _
    refine ⟨?_, if_pos hy⟩
    rw [har] at hy
    obtain ⟨s,hs,rfl⟩ := hy
    exact him s (lt_of_le_of_ne hs.1 (fun h => hx (by rw [← h, Path.source])))
      (hs.2.trans_lt ht1)
  · have hp : 0 < unitInterval.symm t := by
      rw [unitInterval.lt_symm_comm]
      simpa using ht1
    obtain ⟨b, hb, hbr⟩ := initial f.symm (reverse_inj f (D.arc_inj d)) _ hp
    have heq : f t = f.symm (unitInterval.symm t) := by
      simp [Path.symm_apply]
    refine ⟨b.cast rfl heq,hb,?_⟩
    intro y hy hx hcut
    change y ∈ range b at hy
    rw [hbr] at hy
    obtain ⟨s,hs,rfl⟩ := hy
    have hts : t ≤ unitInterval.symm s := unitInterval.le_symm_comm.mp hs.2
    have hs1 : unitInterval.symm s < 1 := lt_of_le_of_ne unitInterval.le_one' (by
      intro h
      apply hx
      change f (unitInterval.symm s) = D.pos d.snd
      rw [h, Path.target])
    refine ⟨him _ (ht.trans_le hts) hs1, ?_⟩
    apply if_neg
    rw [har]
    rintro ⟨u,hu,heu⟩
    have hu' : u = unitInterval.symm s := D.arc_inj d heu
    have he' := le_antisymm hts (hu' ▸ hu.2 : unitInterval.symm s ≤ t)
    exact hcut (congrArg f he'.symm)

/-- Split every edge according to a prescribed orientation. Only the
half touching the chosen terminal endpoint can participate in a crossing. -/
lemma cut_all {V : Type} [Fintype V] {G : SimpleGraph V}
    (J : SimpleGraph (V ⊕ G.edgeSet))
    (hj : ∀ i, i ∈ J.edgeSet ↔ ∃ d : G.Dart,
      s(Sum.inl d.fst, Sum.inr (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) = i)
    (o : G.edgeSet → G.Dart) (ho : ∀ e, (o e).edge = e.val)
    (D : Drawing G) (hD : D.Good) :
    ∃ E : Drawing J, E.Good ∧ E.crossings.ncard ≤ D.crossings.ncard ∧
      E.crossingPairs.ncard ≤ D.crossingPairs.ncard ∧
      ∀ a b, (a,b) ∈ E.crossingPairs →
        ∃ i j : G.edgeSet, (i.val,j.val) ∈ D.crossingPairs ∧
          a = s(Sum.inl (o i).snd,Sum.inr i) ∧ b = s(Sum.inl (o j).snd,Sum.inr j) := by
  classical
  let C := (fun t => t.2.2) '' D.crossings
  have hc : C.Finite := (show D.crossings.Finite from hD).image _
  have hn : ∀ v, D.pos v ∉ C := by
    rintro v ⟨⟨a,b,z⟩,⟨_,_,_,ha,_⟩,he⟩
    exact not_pos D ha ⟨v,he.symm⟩
  have hit : ∀ i j : G.edgeSet, i ≠ j → ∀ w ∈ D.inner i.val, w ∈ D.inner j.val → w ∈ C := by
    intro i j hne w hi hj'
    exact ⟨(i.val,j.val,w),⟨i.property,j.property,fun he => hne (Subtype.ext he),hi,hj'⟩,rfl⟩
  choose m tag hm hmc htag hpath using fun e => split_one D C hc hn e (o e) (ho e)
  let u : V ⊕ G.edgeSet → P := Sum.elim D.pos m
  have hu : Function.Injective u := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (D.pos_inj he)
    · exact (not_pos D (hm j) ⟨i,he⟩).elim
    · exact (not_pos D (hm i) ⟨j,he.symm⟩).elim
    · apply congrArg Sum.inr
      by_contra h
      change m i = m j at he
      exact hmc i (hit i j h _ (hm i) (he.symm ▸ hm j))
  let A := fun a : Sym2 (V ⊕ G.edgeSet) => {w : P | ∃ i : G.edgeSet,
    w ∈ D.inner i.val ∧ a = s(Sum.inl (tag i w), Sum.inr i)}
  have pieces : ∀ d : G.Dart, ∀ i : G.edgeSet, d.edge = i.val →
      ∃ p : Path (D.pos d.fst) (m i), Function.Injective p ∧ ∀ w ∈ range p,
        w ≠ D.pos d.fst → w ≠ m i →
          w ∈ A s(Sum.inl d.fst,Sum.inr i) ∧ w ∉ range u := by
    intro d i hi
    obtain ⟨p,hp,ha⟩ := hpath i d hi
    refine ⟨p,hp,?_⟩
    intro w hw hx hy
    obtain ⟨hi',ht⟩ := ha w hw hx hy
    refine ⟨⟨i,hi',by rw [ht]⟩,?_⟩
    rintro ⟨v|j,hv⟩
    · exact not_pos D hi' ⟨v,hv⟩
    · change m j = w at hv
      by_cases h : j = i
      · exact hy (h ▸ hv.symm)
      · exact hmc j (hit j i h _ (hm j) (hv.symm ▸ hi'))
  have paths : ∀ r : J.Dart, ∃ p : Path (u r.fst) (u r.snd), Function.Injective p ∧
      ∀ w ∈ range p, w ≠ u r.fst → w ≠ u r.snd → w ∈ A r.edge ∧ w ∉ range u := by
    intro r
    obtain ⟨d, he⟩ := (hj _).mp r.edge_mem
    let i : G.edgeSet := ⟨d.edge,d.edge_mem⟩
    obtain ⟨p,hp,ha⟩ := pieces d i rfl
    rw [← he]
    rcases Sym2.eq_iff.mp he.symm with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1,h2]
      exact ⟨p,hp,ha⟩
    · rw [h1,h2]
      exact ⟨p.symm,reverse_inj _ hp,fun w hw hx hy =>
        ha w (Set.Subset.trans (Set.Subset.refl (range p.symm)) p.symm_range.subset hw) hy hx⟩
  obtain ⟨E, _, hE⟩ := realize J u hu A paths
  let R := fun a (b : Sym2 V) => ∃ i : G.edgeSet, i.val = b ∧
      a = (s(Sum.inl (o i).snd,Sum.inr i) : Sym2 (V ⊕ G.edgeSet))
  have unique : ∀ a b i, R a i → R b i → a = b := by
    rintro a b i ⟨j,hj',rfl⟩ ⟨k,hk,rfl⟩
    rw [show j = k from Subtype.ext (hj'.trans hk.symm)]
  have step : ∀ a b z, (a,b,z) ∈ E.crossings → ∃ i j : G.edgeSet,
      (i.val,j.val,z) ∈ D.crossings ∧ a = s(Sum.inl (o i).snd,Sum.inr i) ∧
        b = s(Sum.inl (o j).snd,Sum.inr j) := by
    rintro a b z ⟨_,_,hne,ha,hb⟩
    change a ≠ b at hne
    change z ∈ E.inner a at ha
    change z ∈ E.inner b at hb
    obtain ⟨i,hi,rfl⟩ := hE a ha
    obtain ⟨j,hj',rfl⟩ := hE b hb
    have hij : i ≠ j := fun h => hne (by rw [h])
    have hw := hit i j hij z hi hj'
    exact ⟨i,j,⟨i.property,j.property,fun h => hij (Subtype.ext h),hi,hj'⟩,
      by rw [htag i z hw],by rw [htag j z hw]⟩
  have cmp := compare_drawings E D hD R unique (by
    intro a b z hz
    obtain ⟨i,j,hh,ha,hb⟩ := step a b z hz
    exact ⟨_,_,hh,⟨i,rfl,ha⟩,⟨j,rfl,hb⟩⟩)
  refine ⟨E,cmp.1,cmp.2.1,cmp.2.2,?_⟩
  rintro a b ⟨ha,hb,hne,z,hz⟩
  obtain ⟨i,j,⟨hi,hj',hij,hz'⟩,h1,h2⟩ := step a b z ⟨ha,hb,hne,hz⟩
  exact ⟨i,j,⟨hi,hj',hij,z,hz'⟩,h1,h2⟩

lemma incidence (V : Type) (G : SimpleGraph V) :
    ∃ J : SimpleGraph (V ⊕ G.edgeSet),
      ∀ i, i ∈ J.edgeSet ↔ ∃ d : G.Dart,
        s(Sum.inl d.fst, Sum.inr (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) = i := by
  let A : Set (Sym2 (V ⊕ G.edgeSet)) := {i | ∃ d : G.Dart,
    s(Sum.inl d.fst, Sum.inr (⟨d.edge,d.edge_mem⟩ : G.edgeSet)) = i}
  refine ⟨SimpleGraph.fromEdgeSet A, ?_⟩
  intro i
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  refine ⟨fun h => h.1, ?_⟩
  rintro ⟨d,rfl⟩
  exact ⟨⟨d,rfl⟩,by simp⟩

lemma collapse {V : Type} [Fintype V] {G : SimpleGraph V}
    {J : SimpleGraph (V ⊕ G.edgeSet)}
    (hj : ∀ i, i ∈ J.edgeSet ↔ ∃ d : G.Dart,
      s(Sum.inl d.fst, Sum.inr (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) = i)
    (E : Drawing J) (hE : E.Good) :
    ∃ D : Drawing G, D.Good ∧ D.crossings.ncard ≤ E.crossings.ncard ∧
      D.crossingPairs.ncard ≤ E.crossingPairs.ncard := by
  refine suppress Sum.inl Sum.inl_injective (fun d => Sum.inr ⟨d.edge,d.edge_mem⟩)
    (fun d => congrArg Sum.inr (Subtype.ext d.edge_symm)) (fun _ _ h => by cases h)
    (fun d d' h => congrArg Subtype.val (Sum.inr.inj h)) ?_ E hE
  intro d
  exact (hj _).mpr ⟨d,rfl⟩

lemma orient (V : Type) (G : SimpleGraph V) :
    ∃ o : G.edgeSet → G.Dart, ∀ e, (o e).edge = e.val := by
  have h : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e.val := by
    rintro ⟨a,ha⟩
    induction a using Sym2.ind with
    | _ i j => exact ⟨⟨(i,j),ha⟩,rfl⟩
  exact Classical.axiomOfChoice h

lemma orient_right {V : Type} {G : SimpleGraph V} {J : SimpleGraph (V ⊕ G.edgeSet)}
    (hj : ∀ i, i ∈ J.edgeSet ↔ ∃ d : G.Dart,
      s(Sum.inl d.fst, Sum.inr (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) = i) :
    ∃ o : J.edgeSet → J.Dart, (∀ e, (o e).edge = e.val) ∧
      ∀ (e : J.edgeSet) (a : V) (b : G.edgeSet), e.val = s(Sum.inl a,Sum.inr b) →
        (o e).snd = Sum.inr b := by
  have h : ∀ e : J.edgeSet, ∃ d : J.Dart, d.edge = e.val ∧
      ∀ (a : V) (b : G.edgeSet), e.val = s(Sum.inl a,Sum.inr b) → d.snd = Sum.inr b := by
    intro e
    obtain ⟨d,he⟩ := (hj _).mp e.property
    let i : G.edgeSet := ⟨d.edge,d.edge_mem⟩
    have ha : J.Adj (Sum.inl d.fst) (Sum.inr i) := (hj _).mpr ⟨d,rfl⟩
    refine ⟨⟨(Sum.inl d.fst,Sum.inr i),ha⟩,he,?_⟩
    intro a b he'
    rcases Sym2.eq_iff.mp (he.trans he') with h' | h'
    · exact h'.2
    · cases h'.1
  choose o ho hdir using h
  exact ⟨o,ho,hdir⟩

/-- The active edges form an induced matching between private vertices. -/
lemma separate {V : Type} {G : SimpleGraph V}
    {J : SimpleGraph (V ⊕ G.edgeSet)}
    {K : SimpleGraph ((V ⊕ G.edgeSet) ⊕ J.edgeSet)}
    (hk : ∀ i, i ∈ K.edgeSet ↔ ∃ d : J.Dart,
      s(Sum.inl d.fst, Sum.inr (⟨d.edge, d.edge_mem⟩ : J.edgeSet)) = i)
    {o : G.edgeSet → V} {a a' : Sym2 ((V ⊕ G.edgeSet) ⊕ J.edgeSet)}
    (ha : ∃ (i : G.edgeSet) (e : J.edgeSet), e.val = s(Sum.inl (o i),Sum.inr i) ∧
      a = s(Sum.inl (Sum.inr i),Sum.inr e))
    (hb : ∃ (j : G.edgeSet) (f : J.edgeSet), f.val = s(Sum.inl (o j),Sum.inr j) ∧
      a' = s(Sum.inl (Sum.inr j),Sum.inr f))
    (hne : a ≠ a') :
    ∀ x ∈ a, ∀ y ∈ a', x ≠ y ∧ ¬K.Adj x y := by
  obtain ⟨i,e,he,rfl⟩ := ha
  obtain ⟨j,f,hf,rfl⟩ := hb
  have hij : i ≠ j := by
    rintro rfl
    exact hne (by rw [show e = f from Subtype.ext (he.trans hf.symm)])
  have hef : e ≠ f := by
    rintro rfl
    rcases Sym2.eq_iff.mp (he.symm.trans hf) with h | h
    · exact hij (Sum.inr.inj h.2)
    · cases h.1
  have side : ∀ {i j : G.edgeSet} {e : J.edgeSet}, i ≠ j →
      e.val = s(Sum.inl (o j),Sum.inr j) →
      ¬ K.Adj (Sum.inl (Sum.inr i)) (Sum.inr e) := by
    intro u v g huv hg had
    obtain ⟨d,hd⟩ := (hk _).mp ((K.mem_edgeSet).mpr had)
    rcases Sym2.eq_iff.mp hd with h | h
    · have h1 := Sum.inl.inj h.1
      have h2 : d.edge = g.val := congrArg Subtype.val (Sum.inr.inj h.2)
      rcases Sym2.eq_iff.mp (h2.trans hg) with heq | heq
      · cases h1.symm.trans heq.1
      · exact huv (Sum.inr.inj (h1.symm.trans heq.1))
    · cases h.1
  intro x hx y hy
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
  · refine ⟨fun h => hij (Sum.inr.inj (Sum.inl.inj h)), fun h => ?_⟩
    obtain ⟨d,hd⟩ := (hk _).mp ((K.mem_edgeSet).mpr h)
    rcases Sym2.eq_iff.mp hd with heq | heq <;> cases heq.2
  · exact ⟨by simp, side hij hf⟩
  · exact ⟨by simp, fun h => side hij.symm he h.symm⟩
  · refine ⟨fun h => hef (Sum.inr.inj h), fun h => ?_⟩
    obtain ⟨d,hd⟩ := (hk _).mp ((K.mem_edgeSet).mpr h)
    rcases Sym2.eq_iff.mp hd with heq | heq <;> cases heq.1

lemma least_bad {V : Type} {G : SimpleGraph V}
    (hpos : 0 < pcr G) (hfail : ¬ cr G ≤ pcr G) :
    ∃ D : Drawing G, D.Good ∧
      ∀ E : Drawing G, E.Good → E.crossingPairs.ncard ≤ D.crossingPairs.ncard →
        D.crossings.ncard ≤ E.crossings.ncard ∧
        D.crossingPairs.ncard < D.crossings.ncard := by
  have hn : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossingPairs.ncard / 2}.Nonempty := by
    by_contra h
    rw [pcr, Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hpos
    omega
  obtain ⟨A, hA, he⟩ := Nat.sInf_mem hn
  change pcr G = A.crossingPairs.ncard / 2 at he
  let S := {n | ∃ E : Drawing G, E.Good ∧ E.crossingPairs.ncard / 2 ≤ pcr G ∧
    n = E.crossings.ncard}
  have hs : S.Nonempty := ⟨_, A,hA,he.ge,rfl⟩
  obtain ⟨D,hD,hp,hmin⟩ := Nat.sInf_mem hs
  refine ⟨D,hD,?_⟩
  intro E hE hle
  have hcr : cr G ≤ D.crossings.ncard / 2 := Nat.sInf_le ⟨D,hD,rfl⟩
  refine ⟨?_,by omega⟩
  rw [← hmin]
  exact Nat.sInf_le (s := S) ⟨E,hE,by omega,rfl⟩

theorem main : H1 → H2 → OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1.H2 := by
  classical
  intro h1 h2 V _ G hp
  by_contra hfail
  obtain ⟨D,hD,hmin⟩ := least_bad hp hfail
  obtain ⟨J,hj⟩ := incidence V G
  obtain ⟨K,hk⟩ := incidence _ J
  obtain ⟨o,ho⟩ := orient V G
  obtain ⟨E,hE,hec,hep,hfirst⟩ := cut_all J hj o ho D hD
  obtain ⟨r,hr,hdir⟩ := orient_right hj
  obtain ⟨F,hF,hfc,hfp,hsecond⟩ := cut_all K hk r hr E hE
  have key : ∀ a b, (a,b) ∈ F.crossingPairs →
      ∃ (i : G.edgeSet) (e : J.edgeSet), e.val = s(Sum.inl (o i).snd,Sum.inr i) ∧
        a = s(Sum.inl (Sum.inr i),Sum.inr e) := by
    intro a b hab
    obtain ⟨e,f,hef,ha,_⟩ := hsecond a b hab
    obtain ⟨i,j,_,hi,_⟩ := hfirst _ _ hef
    exact ⟨i,e,hi,by rw [ha,hdir e _ _ hi]⟩
  have hint : ∀ a b, (a,b) ∈ F.crossingPairs → ∃ (i : G.edgeSet) (e : J.edgeSet),
      a = s(Sum.inl (Sum.inr i),Sum.inr e) := by
    intro a b hab
    obtain ⟨i,e,_,h⟩ := key a b hab
    exact ⟨i,e,h⟩
  have hmatch : ∀ a b c d, (a,b) ∈ F.crossingPairs → (c,d) ∈ F.crossingPairs → a ≠ c →
      ∀ x ∈ a, ∀ y ∈ c, x ≠ y ∧ ¬K.Adj x y :=
    fun a b c d hab hcd => separate hk (o := fun i => (o i).snd) (key a b hab) (key c d hcd)
  have minimal : ∀ T : Drawing K, T.Good → T.crossingPairs.ncard ≤ F.crossingPairs.ncard →
      F.crossings.ncard ≤ T.crossings.ncard ∧ F.crossingPairs.ncard < F.crossings.ncard := by
    intro T hT ht
    obtain ⟨B,hB,hbc,hbp⟩ := collapse hk T hT
    obtain ⟨A,hA,hac,hap⟩ := collapse hj B hB
    obtain ⟨hh,hs⟩ := hmin A hA (by omega)
    have hff : D.crossings.ncard ≤ F.crossings.ncard := by
      obtain ⟨B',hB',hbc',hbp'⟩ := collapse hk F hF
      obtain ⟨A',hA',hac',hap'⟩ := collapse hj B' hB'
      exact ((hmin A' hA' (by omega)).1.trans hac').trans hbc'
    omega
  have excess := (minimal F hF le_rfl).2
  have improve : ∃ T : Drawing K, T.Good ∧ T.crossingPairs.ncard ≤ F.crossingPairs.ncard ∧
      T.crossings.ncard < F.crossings.ncard := by
    by_cases h : ∃ a b, (a,b) ∈ F.crossingPairs ∧
      (∀ c, (a,c) ∈ F.crossingPairs → c = b) ∧
      ∃ z w : P, z ≠ w ∧ (a,b,z) ∈ F.crossings ∧ (a,b,w) ∈ F.crossings
    · exact h1 V G J hj K hk F hF hint hmatch excess h
    · exact h2 V G J hj K hk F hF hint hmatch excess h
  obtain ⟨T,hT,ht,lt⟩ := improve
  exact lt.not_ge (minimal T hT ht).1

end OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2
