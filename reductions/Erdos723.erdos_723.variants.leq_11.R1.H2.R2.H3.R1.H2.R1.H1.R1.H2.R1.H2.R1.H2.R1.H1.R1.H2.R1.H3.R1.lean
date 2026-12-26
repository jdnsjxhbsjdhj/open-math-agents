import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases

/-!
Split Exclude 1 {1, 2} by the (5, 6) pattern j ∈ {1, 2} and the forced
pivot-free 6-block on star pair (2, 7). Because ¬HasSix F b forbids B = {pt 0 4, pt 1 5}
from appearing in the (2, 7) block, 2 of its 6 candidate partitions are excluded,
leaving 4 pivot-free completions q27 0..3 grouped into 4 balanced cases H1..H4.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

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

private def candidates27_noB : Finset (Finset (Finset P)) :=
  let used := star 2 ∪ star 7
  (((C.filter fun c => Disjoint c used).erase B).powersetCard 4).filter
    (fun cs => cs.biUnion id = S \ used)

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

private lemma table_27 : candidates27_noB = {q27 0, q27 1, q27 2, q27 3} := by
  decide +kernel

private lemma classify_27 {F : Finset Block} (h : Cover F) {b : ↥C} (hb : b.val = B)
    (hno : ¬HasSix F b) : ∃ k : Fin 4, At F 2 7 (q27 k) := by
  obtain ⟨u, ⟨hu, hu2, hu7⟩, _⟩ := h.2.2.2.1 (Sum.inl (2 : Fin 8)) (Sum.inl (7 : Fin 8))
    (by decide) (by decide +kernel)
  have hu6 := forced_six h hu (by decide : (2 : Fin 8) ≠ 7) hu2 hu7
  have hnotB : ∀ r : ↥C, Sum.inr r ∈ u → r.val ≠ B := by
    intro r hru hrval
    have hreq : r = b := Subtype.ext (hrval.trans hb.symm)
    subst hreq
    exact hno ⟨u, hu, hu6, hru⟩
  have hleft : u.filter (fun r => r.isLeft) = {Sum.inl 2, Sum.inl 7} := by
    apply (eq_of_subset_of_card_le (s := ({Sum.inl 2, Sum.inl 7} : Block)) ?_ ?_).symm
    · simp [insert_subset_iff, hu2, hu7]
    · rw [card_pair (by decide : (Sum.inl (2 : Fin 8) : Row) ≠ Sum.inl 7)]
      have hw := block_weight h hu
      omega
  have hright : (u.filter (fun r => r.isRight)).card = 4 := by
    have hsplit := card_filter_add_card_filter_not (s := u) (fun r : Row => r.isLeft = true)
    have heq : u.filter (fun r => ¬r.isLeft = true) = u.filter (fun r => r.isRight) := by
      ext r; cases r <;> simp
    rw [hleft, heq, card_pair (by decide : (Sum.inl (2 : Fin 8) : Row) ≠ Sum.inl 7), hu6] at hsplit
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
  have hsep {c : Finset P} (hc : c ∈ Chords u) : Disjoint c (star 2 ∪ star 7) := by
    obtain ⟨r, hr, rfl⟩ := chord_mem.mp hc
    apply disjoint_left.mpr
    intro x hxr hx
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp (unique_row_disjoint h hu hr hu2 (by simp)) hxr hx
    · exact disjoint_left.mp (unique_row_disjoint h hu hr hu7 (by simp)) hxr hx
  have hmem : Chords u ∈ candidates27_noB := by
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
  rw [table_27, mem_insert, mem_insert, mem_insert, mem_singleton] at hmem
  rcases hmem with h0 | h1 | h2 | h3
  · exact ⟨0, u, hu, hu2, hu7, h0⟩
  · exact ⟨1, u, hu, hu2, hu7, h1⟩
  · exact ⟨2, u, hu, hu2, hu7, h2⟩
  · exact ⟨3, u, hu, hu2, hu7, h3⟩

private def ExcludeBranch (j : Fin 3) (ks : Finset (Fin 4)) : Prop :=
  ¬ ∃ b : ↥C, b.val = B ∧ ∃ F : Finset Block, Cover F ∧ (¬HasSix F b) ∧
    At F 1 2 (pattern 1) ∧ At F 5 6 (moveChords (pattern j)) ∧
    ∃ k ∈ ks, At F 2 7 (q27 k)

/-- Pattern (1, 1) with pivot-free (2, 7) completion in {0, 1}. -/
def H1 : Prop := ExcludeBranch 1 {0, 1}

/-- Pattern (1, 1) with pivot-free (2, 7) completion in {2, 3}. -/
def H2 : Prop := ExcludeBranch 1 {2, 3}

/-- Pattern (1, 2) with pivot-free (2, 7) completion in {0, 1}. -/
def H3 : Prop := ExcludeBranch 2 {0, 1}

/-- Pattern (1, 2) with pivot-free (2, 7) completion in {2, 3}. -/
def H4 : Prop := ExcludeBranch 2 {2, 3}

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  rintro ⟨b, hb, F, hcov, hno, hat12, j, hj, hat56⟩
  obtain ⟨k, hat27⟩ := classify_27 hcov hb hno
  rw [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl
  · fin_cases k
    · exact h1 ⟨b, hb, F, hcov, hno, hat12, hat56, 0, by decide, hat27⟩
    · exact h1 ⟨b, hb, F, hcov, hno, hat12, hat56, 1, by decide, hat27⟩
    · exact h2 ⟨b, hb, F, hcov, hno, hat12, hat56, 2, by decide, hat27⟩
    · exact h2 ⟨b, hb, F, hcov, hno, hat12, hat56, 3, by decide, hat27⟩
  · fin_cases k
    · exact h3 ⟨b, hb, F, hcov, hno, hat12, hat56, 0, by decide, hat27⟩
    · exact h3 ⟨b, hb, F, hcov, hno, hat12, hat56, 1, by decide, hat27⟩
    · exact h4 ⟨b, hb, F, hcov, hno, hat12, hat56, 2, by decide, hat27⟩
    · exact h4 ⟨b, hb, F, hcov, hno, hat12, hat56, 3, by decide, hat27⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
