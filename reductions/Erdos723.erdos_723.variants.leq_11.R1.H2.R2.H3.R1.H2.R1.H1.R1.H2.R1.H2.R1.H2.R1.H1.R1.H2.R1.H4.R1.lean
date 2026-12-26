import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases

/-!
Symmetry-quotiented classification of the forced pivot-free 6-blocks at (2, 7)
and (3, 6) under Exclude 2 {2}. Because ¬HasSix F b forbids B = {pt 0 4, pt 1 5}
from appearing in any 6-block, each of (2, 7) and (3, 6) has 4 completions.
The involutive automorphism moveA swaps (1, 2) ↔ (5, 6), preserves pattern 2 ↔
moveChords (pattern 2) and B, and swaps (2, 7) ↔ (3, 6), normalizing the 16
ordered pairs (i, j) to the 10 pairs with i ≤ j across 4 hypotheses H1..H4.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1

open Finset
open scoped BigOperators
open scoped Classical

private abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
private abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
private def pt (i j : Fin 8) (h : i < j := by decide) : P := .inl (.inl ⟨(i,j),h⟩)
private def S : Finset P := ((univ : Finset Q).filter (fun e =>
    (0x3da1087 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
private def star (a : Fin 8) : Finset P := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
private def C : Finset (Finset P) :=
  S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
private abbrev Row := Fin 8 ⊕ ↥C
private abbrev Block := Finset Row
private def row : Row → Finset P := Sum.elim star Subtype.val
private def B : Finset P := {pt 0 4, pt 1 5}

private def Cover (F : Finset Block) : Prop :=
  F.card = 95 ∧
  (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
  (∀ l m, l ≠ m → Disjoint (row l) (row m) → ∃! t, t ∈ F ∧ l ∈ t ∧ m ∈ t) ∧
  (F.filter (fun t => t.card = 6)).card = 12 ∧
  (F.filter (fun t => t.card = 7)).card = 32 ∧
  (F.filter (fun t => t.card = 8)).card = 51

private def HasSix (F : Finset Block) (r : ↥C) : Prop :=
  ∃ t ∈ F, t.card = 6 ∧ Sum.inr r ∈ t

private def Chords (t : Block) : Finset (Finset P) := (t.filter (fun r => r.isRight)).image row

private def At (F : Finset Block) (a d : Fin 8) (cs : Finset (Finset P)) : Prop :=
  ∃ t ∈ F, Sum.inl a ∈ t ∧ Sum.inl d ∈ t ∧ Chords t = cs

private def moveA : Equiv.Perm (Fin 8) :=
  (((Equiv.swap 0 4).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)

private def moveP : Equiv.Perm P :=
  (((((Equiv.swap (pt 0 5) (pt 1 4)).trans (Equiv.swap (pt 0 6) (pt 2 4))).trans
    (Equiv.swap (pt 0 7) (pt 3 4))).trans (Equiv.swap (pt 1 3) (pt 5 7))).trans
    (Equiv.swap (pt 1 6) (pt 2 5))).trans (Equiv.swap (pt 2 3) (pt 6 7))

private def moveChords (cs : Finset (Finset P)) : Finset (Finset P) :=
  cs.image (fun c => c.map moveP.toEmbedding)

private def pattern (i : Fin 3) : Finset (Finset P) :=
  if i = 0 then
    {{pt 0 4, pt 3 7}, {pt 0 5, pt 6 7}, {pt 0 6, pt 5 7}, {pt 0 7, pt 3 4}}
  else if i = 1 then
    {{pt 0 4, pt 5 7}, {pt 0 5, pt 6 7}, {pt 0 6, pt 3 7}, {pt 0 7, pt 3 4}}
  else
    {{pt 0 4, pt 6 7}, {pt 0 5, pt 3 7}, {pt 0 6, pt 5 7}, {pt 0 7, pt 3 4}}

private def q27 (k : Fin 4) : Finset (Finset P) :=
  if k = 0 then
    {{pt 0 4, pt 1 3}, {pt 0 5, pt 1 4}, {pt 0 6, pt 1 5}, {pt 1 6, pt 3 4}}
  else if k = 1 then
    {{pt 0 4, pt 1 3}, {pt 0 5, pt 1 6}, {pt 0 6, pt 1 4}, {pt 1 5, pt 3 4}}
  else if k = 2 then
    {{pt 0 4, pt 1 6}, {pt 0 5, pt 1 3}, {pt 0 6, pt 1 4}, {pt 1 5, pt 3 4}}
  else
    {{pt 0 4, pt 1 6}, {pt 0 5, pt 1 4}, {pt 0 6, pt 1 3}, {pt 1 5, pt 3 4}}

private lemma row_subset (r : Row) : row r ⊆ S := by
  cases r with
  | inl a => exact filter_subset _ _
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).1

private lemma row_card (r : Row) : (row r).card = 2 + if r.isLeft then 2 else 0 := by
  cases r with
  | inl a =>
    change (star a).card = 4
    revert a
    decide +kernel
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).2

private lemma unique_row_disjoint {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    (t : Set Row).PairwiseDisjoint row := by
  intro l hl m hm hne
  refine disjoint_left.mpr fun s hs hms => hne ?_
  obtain ⟨r, _, hu⟩ := h.2.1 t ht s (row_subset l hs)
  exact (hu l ⟨hl, hs⟩).trans (hu m ⟨hm, hms⟩).symm

private lemma row_union {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.biUnion row = S := by
  ext s
  constructor
  · intro hs
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp hs
    exact row_subset l hl
  · intro hs
    obtain ⟨l, hl, _⟩ := h.2.1 t ht s hs
    exact mem_biUnion.mpr ⟨l, hl.1, hl.2⟩

private lemma block_weight {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.card + (t.filter (fun r => r.isLeft)).card = 8 := by
  have size := card_biUnion (unique_row_disjoint h ht)
  rw [row_union h ht, show S.card = 16 by decide +kernel] at size
  simp only [row_card, sum_add_distrib, sum_const, smul_eq_mul] at size
  rw [← sum_filter, sum_const, smul_eq_mul] at size
  omega

private lemma all_sizes {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.card = 6 ∨ t.card = 7 ∨ t.card = 8 := by
  let g := F.filter fun t => t.card = 6 ∨ t.card = 7 ∨ t.card = 8
  have hg : g = ((F.filter (fun t => t.card = 6)) ∪ (F.filter (fun t => t.card = 7))) ∪
      (F.filter (fun t => t.card = 8)) := by ext; simp [g]; tauto
  have d1 : Disjoint (F.filter (fun t => t.card = 6)) (F.filter (fun t => t.card = 7)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    simp only [mem_filter] at hu hv
    omega
  have d2 : Disjoint ((F.filter (fun t => t.card = 6)) ∪ (F.filter (fun t => t.card = 7)))
      (F.filter (fun t => t.card = 8)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    rw [mem_union] at hu
    rcases hu with hu | hu <;> simp only [mem_filter] at hu hv <;> omega
  have hcard : g.card = F.card := by
    rw [hg, card_union_of_disjoint d2, card_union_of_disjoint d1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2, h.1]
  have eq : g = F := eq_of_subset_of_card_le (filter_subset _ _) hcard.ge
  exact (mem_filter.mp (show t ∈ g by rwa [eq])).2

private lemma forced_six {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F)
    {a d : Fin 8} (hne : a ≠ d) (ha : Sum.inl a ∈ t) (hd : Sum.inl d ∈ t) : t.card = 6 := by
  have pair : ({Sum.inl a, Sum.inl d} : Block) ⊆ t.filter (fun r => r.isLeft) := by
    simp [insert_subset_iff, ha, hd]
  have hc := card_le_card pair
  rw [card_pair (Sum.inl_injective.ne hne)] at hc
  rcases all_sizes h ht with hs | hs | hs <;> have hw := block_weight h ht <;> omega

private lemma chord_mem {t : Block} {c : Finset P} : c ∈ Chords t ↔
    ∃ r : ↥C, Sum.inr r ∈ t ∧ r.val = c := by
  rw [Chords, mem_image]
  constructor
  · rintro ⟨r, hr, hc⟩
    cases r with
    | inl a => simp at hr
    | inr q => exact ⟨q, (mem_filter.mp hr).1, hc⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Sum.inr r, mem_filter.mpr ⟨hr, rfl⟩, rfl⟩

private lemma moveP_involutive : Function.Involutive moveP := by
  change ∀ p : P, moveP (moveP p) = p
  decide +kernel

private lemma moveP_emb_involutive (s : Finset P) :
    (s.map moveP.toEmbedding).map moveP.toEmbedding = s := by
  ext p
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    rwa [moveP_involutive]
  · intro hp
    exact ⟨moveP p, ⟨p, hp, rfl⟩, moveP_involutive p⟩

private lemma move_S : S.map moveP.toEmbedding = S := by decide +kernel
private lemma move_star : ∀ a, (star a).map moveP.toEmbedding = star (moveA a) := by
  decide +kernel
private lemma move_B : B.map moveP.toEmbedding = B := by decide +kernel

private lemma mem_C (s : Finset P) : s ∈ C ↔
    s ⊆ S ∧ s.card = 2 ∧ ∀ a, ¬s ⊆ star a := by
  constructor
  · intro hs
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hp
    exact ⟨hsub, hcard, fun a ha => hn (mem_biUnion.mpr ⟨a, mem_univ _, mem_powersetCard.mpr ⟨ha, hcard⟩⟩)⟩
  · rintro ⟨hsub, hcard, hn⟩
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩
    intro hs
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hs
    exact hn a (mem_powersetCard.mp ha).1

private def movedChord (c : ↥C) : ↥C := ⟨c.val.map moveP.toEmbedding, by
  obtain ⟨hc, h2, hn⟩ := (mem_C _).mp c.property
  apply (mem_C _).mpr
  refine ⟨?_, by simpa using h2, ?_⟩
  · rw [← move_S]
    exact map_subset_map.mpr hc
  · intro a ha
    obtain ⟨i, rfl⟩ := moveA.surjective a
    rw [← move_star i] at ha
    exact hn i (map_subset_map.mp ha)⟩

private def moveChord : Equiv.Perm ↥C where
  toFun := movedChord
  invFun := movedChord
  left_inv c := Subtype.ext (moveP_emb_involutive c.val)
  right_inv c := Subtype.ext (moveP_emb_involutive c.val)

private def moveRow : Equiv.Perm Row := Equiv.sumCongr moveA moveChord
private def moveBlock : Block ↪ Block := (Finset.mapEmbedding moveRow.toEmbedding).toEmbedding
private def moveFamily (F : Finset Block) : Finset Block := F.map moveBlock

private lemma move_row (r : Row) : row (moveRow r) = (row r).map moveP.toEmbedding := by
  cases r with
  | inl a => exact (move_star a).symm
  | inr c => rfl

private lemma p_move_mem (p : P) (s : Finset P) :
    moveP p ∈ s.map moveP.toEmbedding ↔ p ∈ s := mem_map' moveP.toEmbedding

private lemma r_move_mem (r : Row) (t : Block) : moveRow r ∈ moveBlock t ↔ r ∈ t :=
  mem_map' moveRow.toEmbedding

private lemma t_move_mem (t : Block) (F : Finset Block) : moveBlock t ∈ moveFamily F ↔ t ∈ F :=
  mem_map' moveBlock

private lemma moveBlock_surj : Function.Surjective moveBlock := by
  intro t
  refine ⟨t.map moveRow.symm.toEmbedding, ?_⟩
  change (t.map moveRow.symm.toEmbedding).map moveRow.toEmbedding = t
  rw [map_map]
  have : moveRow.symm.toEmbedding.trans moveRow.toEmbedding = Function.Embedding.refl Row := by
    ext r
    exact moveRow.apply_symm_apply r
  rw [this, map_refl]

private lemma move_size (t : Block) : (moveBlock t).card = t.card := card_map _

private lemma move_cover {F : Finset Block} (h : Cover F) : Cover (moveFamily F) := by
  obtain ⟨h95, hu, hi, he, h6, h7, h8⟩ := h
  have count (k : ℕ) : ((moveFamily F).filter (fun t => t.card = k)).card =
      (F.filter (fun t => t.card = k)).card := by
    rw [moveFamily, filter_map]
    simp only [card_map, Function.comp_apply, move_size]
  refine ⟨(card_map _).trans h95, ?_, ?_, ?_, (count 6).trans h6, (count 7).trans h7, (count 8).trans h8⟩
  · intro t htf p hp
    obtain ⟨u, huf, rfl⟩ := mem_map.mp htf
    obtain ⟨q, rfl⟩ := moveP.surjective p
    rw [← move_S, p_move_mem] at hp
    obtain ⟨r, ⟨hrt, hrq⟩, huniq⟩ := hu u huf q hp
    refine ⟨moveRow r, ⟨(r_move_mem _ _).mpr hrt, ?_⟩, ?_⟩
    · rwa [move_row, p_move_mem]
    · intro l hl
      obtain ⟨m, rfl⟩ := moveRow.surjective l
      rw [r_move_mem] at hl
      rw [move_row, p_move_mem] at hl
      exact congrArg moveRow (huniq m hl)
  · intro t htf u huf hne
    obtain ⟨t', ht', rfl⟩ := mem_map.mp htf
    obtain ⟨u', hu', rfl⟩ := mem_map.mp huf
    change ((t'.map moveRow.toEmbedding) ∩ (u'.map moveRow.toEmbedding)).card ≤ 1
    rw [← map_inter, card_map]
    exact hi t' ht' u' hu' (fun eq => hne (congrArg moveBlock eq))
  · intro l m hne hd
    obtain ⟨l', rfl⟩ := moveRow.surjective l
    obtain ⟨m', rfl⟩ := moveRow.surjective m
    rw [move_row, move_row, disjoint_map] at hd
    obtain ⟨t, ⟨htf, htl, htm⟩, huniq⟩ := he l' m' (fun eq => hne (congrArg moveRow eq)) hd
    refine ⟨moveBlock t, ⟨(t_move_mem _ _).mpr htf, (r_move_mem _ _).mpr htl,
      (r_move_mem _ _).mpr htm⟩, ?_⟩
    intro u hu
    obtain ⟨v, rfl⟩ := moveBlock_surj u
    rw [t_move_mem] at hu
    rw [r_move_mem, r_move_mem] at hu
    exact congrArg moveBlock (huniq v hu)

private lemma move_chords (t : Block) : Chords (moveBlock t) = moveChords (Chords t) := by
  ext c
  rw [chord_mem, moveChords, mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨r', rfl⟩ := moveChord.surjective r
    exact ⟨r'.val, chord_mem.mpr ⟨r', (r_move_mem (Sum.inr r') t).mp hr, rfl⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨r, hr, rfl⟩ := chord_mem.mp hd
    exact ⟨moveChord r, (r_move_mem (Sum.inr r) t).mpr hr, rfl⟩

private lemma moveChords_involutive (cs : Finset (Finset P)) : moveChords (moveChords cs) = cs := by
  simp [moveChords, image_image, Function.comp_def, moveP_emb_involutive]

private lemma move_at {F : Finset Block} {a d : Fin 8} {cs : Finset (Finset P)}
    (h : At F a d cs) : At (moveFamily F) (moveA a) (moveA d) (moveChords cs) := by
  obtain ⟨t, ht, ha, hd, heq⟩ := h
  exact ⟨moveBlock t, (t_move_mem _ _).mpr ht, (r_move_mem (Sum.inl a) _).mpr ha,
    (r_move_mem (Sum.inl d) _).mpr hd, (move_chords t).trans (congrArg moveChords heq)⟩

private lemma at_comm {F : Finset Block} {a d : Fin 8} {cs : Finset (Finset P)}
    (h : At F a d cs) : At F d a cs := by
  obtain ⟨t, ht, ha, hd, heq⟩ := h
  exact ⟨t, ht, hd, ha, heq⟩

private lemma move_hasSix {F : Finset Block} {b : ↥C} :
    HasSix (moveFamily F) (moveChord b) ↔ HasSix F b := by
  constructor
  · rintro ⟨t, htf, ht6, htb⟩
    obtain ⟨u, rfl⟩ := moveBlock_surj t
    exact ⟨u, (t_move_mem _ _).mp htf, (move_size u).symm.trans ht6, (r_move_mem (Sum.inr b) u).mp htb⟩
  · rintro ⟨t, htf, ht6, htb⟩
    exact ⟨moveBlock t, (t_move_mem _ _).mpr htf, (move_size t).trans ht6, (r_move_mem (Sum.inr b) t).mpr htb⟩

private lemma move_pivot {b : ↥C} (hb : b.val = B) : (moveChord b).val = B := by
  change b.val.map moveP.toEmbedding = B
  rw [hb, move_B]

private def candidates_noB (a d : Fin 8) : Finset (Finset (Finset P)) :=
  let used := star a ∪ star d
  (((C.filter fun c => Disjoint c used).erase B).powersetCard 4).filter
    (fun cs => cs.biUnion id = S \ used)

private lemma table_27 : candidates_noB 2 7 = {q27 0, q27 1, q27 2, q27 3} := by
  decide +kernel

private lemma table_36 : candidates_noB 3 6 =
    {moveChords (q27 0), moveChords (q27 1), moveChords (q27 2), moveChords (q27 3)} := by
  decide +kernel

private lemma classify_pair {F : Finset Block} (h : Cover F) {b : ↥C} (hb : b.val = B)
    (hno : ¬HasSix F b) (a d : Fin 8) (hne : a ≠ d) (hdisj : Disjoint (star a) (star d))
    (f : Fin 4 → Finset (Finset P))
    (hlist : candidates_noB a d = {f 0, f 1, f 2, f 3}) : ∃ k : Fin 4, At F a d (f k) := by
  obtain ⟨u, ⟨hu, hua, hud⟩, _⟩ := h.2.2.2.1 (Sum.inl a) (Sum.inl d) (Sum.inl_injective.ne hne) hdisj
  have hu6 := forced_six h hu hne hua hud
  have hnotB : ∀ r : ↥C, Sum.inr r ∈ u → r.val ≠ B := by
    intro r hru hrval
    have hreq : r = b := Subtype.ext (hrval.trans hb.symm)
    subst hreq
    exact hno ⟨u, hu, hu6, hru⟩
  have hleft : u.filter (fun r => r.isLeft) = {Sum.inl a, Sum.inl d} := by
    apply (eq_of_subset_of_card_le (s := ({Sum.inl a, Sum.inl d} : Block)) ?_ ?_).symm
    · simp [insert_subset_iff, hua, hud]
    · rw [card_pair (Sum.inl_injective.ne hne)]
      have hw := block_weight h hu
      omega
  have hright : (u.filter (fun r => r.isRight)).card = 4 := by
    have hsplit := card_filter_add_card_filter_not (s := u) (fun r : Row => r.isLeft = true)
    have heq : u.filter (fun r => ¬r.isLeft = true) = u.filter (fun r => r.isRight) := by
      ext r; cases r <;> simp
    rw [hleft, heq, card_pair (Sum.inl_injective.ne hne), hu6] at hsplit
    omega
  have hcc : (Chords u).card = 4 := by
    rw [Chords, card_image_of_injOn, hright]
    intro r hr s hs heq
    cases r with
    | inl i => simp at hr
    | inr r =>
      cases s with
      | inl i => simp at hs
      | inr s => exact congrArg Sum.inr (Subtype.ext heq)
  have hsep {c : Finset P} (hc : c ∈ Chords u) : Disjoint c (star a ∪ star d) := by
    obtain ⟨r, hr, rfl⟩ := chord_mem.mp hc
    apply disjoint_left.mpr
    intro x hxr hx
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp (unique_row_disjoint h hu hr hua (by simp)) hxr hx
    · exact disjoint_left.mp (unique_row_disjoint h hu hr hud (by simp)) hxr hx
  have hmem : Chords u ∈ candidates_noB a d := by
    apply mem_filter.mpr
    constructor
    · apply mem_powersetCard.mpr
      refine ⟨?_, hcc⟩
      intro c hc
      obtain ⟨r, hr, rfl⟩ := chord_mem.mp hc
      exact mem_erase.mpr ⟨hnotB r hr, mem_filter.mpr ⟨r.property, hsep hc⟩⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
        obtain ⟨r, _, rfl⟩ := chord_mem.mp hc
        exact mem_sdiff.mpr ⟨row_subset (Sum.inr r) hxc, disjoint_left.mp (hsep hc) hxc⟩
      · intro hx
        obtain ⟨hs, hnot⟩ := mem_sdiff.mp hx
        obtain ⟨r, ⟨hr, hxr⟩, _⟩ := h.2.1 u hu x hs
        cases r with
        | inl i =>
          have hl : (Sum.inl i : Row) ∈ u.filter (fun r => r.isLeft) := mem_filter.mpr ⟨hr, rfl⟩
          rw [hleft, mem_insert, mem_singleton] at hl
          rcases hl with heq | heq
          · cases heq; exact (hnot (mem_union_left _ hxr)).elim
          · cases heq; exact (hnot (mem_union_right _ hxr)).elim
        | inr c =>
          exact mem_biUnion.mpr ⟨c.val, chord_mem.mpr ⟨c, hr, rfl⟩, hxr⟩
  rw [hlist, mem_insert, mem_insert, mem_insert, mem_singleton] at hmem
  rcases hmem with h0 | h1 | h2 | h3
  · exact ⟨0, u, hu, hua, hud, h0⟩
  · exact ⟨1, u, hu, hua, hud, h1⟩
  · exact ⟨2, u, hu, hua, hud, h2⟩
  · exact ⟨3, u, hu, hua, hud, h3⟩

private def ExcludeSym (i : Fin 4) (js : Finset (Fin 4)) : Prop :=
  ¬ ∃ b : ↥C, b.val = B ∧ ∃ F : Finset Block, Cover F ∧ (¬HasSix F b) ∧
    At F 1 2 (pattern 2) ∧ At F 5 6 (moveChords (pattern 2)) ∧
    At F 2 7 (q27 i) ∧ ∃ j ∈ js, At F 3 6 (moveChords (q27 j))

/-- Normalized (2, 7)-(3, 6) completions with i = 0 and j ∈ {0, 1, 2, 3}. -/
def H1 : Prop := ExcludeSym 0 {0, 1, 2, 3}

/-- Normalized (2, 7)-(3, 6) completions with i = 1 and j ∈ {1, 2, 3}. -/
def H2 : Prop := ExcludeSym 1 {1, 2, 3}

/-- Normalized (2, 7)-(3, 6) completions with i = 2 and j ∈ {2, 3}. -/
def H3 : Prop := ExcludeSym 2 {2, 3}

/-- Normalized (2, 7)-(3, 6) completions with i = 3 and j = 3. -/
def H4 : Prop := ExcludeSym 3 {3}

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h0 h1 h2 h3
  rintro ⟨b, hb, F, hcov, hno, hat12, r, hr, hat56⟩
  have hr2 : r = 2 := mem_singleton.mp hr
  subst hr2
  obtain ⟨i, hi⟩ := classify_pair hcov hb hno 2 7 (by decide) (by decide +kernel) q27 table_27
  obtain ⟨j, hj⟩ := classify_pair hcov hb hno 3 6 (by decide) (by decide +kernel)
    (fun k => moveChords (q27 k)) table_36
  have close {G : Finset Block} {c : ↥C} (hc : c.val = B) (hg : Cover G) (hh : ¬HasSix G c)
      (h12 : At G 1 2 (pattern 2)) (h56 : At G 5 6 (moveChords (pattern 2)))
      {i j : Fin 4} (hij : i ≤ j) (h27 : At G 2 7 (q27 i)) (h36 : At G 3 6 (moveChords (q27 j))) : False := by
    fin_cases i
    · exact h0 ⟨c, hc, G, hg, hh, h12, h56, h27, j, by fin_cases j <;> decide, h36⟩
    · fin_cases j
      · exact (by decide : ¬ (1 : Fin 4) ≤ 0) hij
      · exact h1 ⟨c, hc, G, hg, hh, h12, h56, h27, 1, by decide, h36⟩
      · exact h1 ⟨c, hc, G, hg, hh, h12, h56, h27, 2, by decide, h36⟩
      · exact h1 ⟨c, hc, G, hg, hh, h12, h56, h27, 3, by decide, h36⟩
    · fin_cases j
      · exact (by decide : ¬ (2 : Fin 4) ≤ 0) hij
      · exact (by decide : ¬ (2 : Fin 4) ≤ 1) hij
      · exact h2 ⟨c, hc, G, hg, hh, h12, h56, h27, 2, by decide, h36⟩
      · exact h2 ⟨c, hc, G, hg, hh, h12, h56, h27, 3, by decide, h36⟩
    · fin_cases j
      · exact (by decide : ¬ (3 : Fin 4) ≤ 0) hij
      · exact (by decide : ¬ (3 : Fin 4) ≤ 1) hij
      · exact (by decide : ¬ (3 : Fin 4) ≤ 2) hij
      · exact h3 ⟨c, hc, G, hg, hh, h12, h56, h27, 3, by decide, h36⟩
  rcases le_total i j with hij | hji
  · exact close hb hcov hno hat12 hat56 hij hi hj
  · have hat12' : At (moveFamily F) 1 2 (pattern 2) := by
      have hm := move_at hat56
      change At (moveFamily F) 1 2 (moveChords (moveChords (pattern 2))) at hm
      rwa [moveChords_involutive] at hm
    have hat56' : At (moveFamily F) 5 6 (moveChords (pattern 2)) := move_at hat12
    have h27' : At (moveFamily F) 2 7 (q27 j) := by
      have hm := at_comm (move_at hj)
      change At (moveFamily F) 2 7 (moveChords (moveChords (q27 j))) at hm
      rwa [moveChords_involutive] at hm
    have h36' : At (moveFamily F) 3 6 (moveChords (q27 i)) := at_comm (move_at hi)
    exact close (move_pivot hb) (move_cover hcov) (hno ∘ move_hasSix.mp) hat12' hat56' hji h27' h36'

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
