import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Colex

/-!
Keep just the exterior points incident with a four-coordinate row. For any two
further rows s,t, their remaining incident points have to form a simultaneous
local completion by partitions into pairs. Different choices of s,t need not
agree on these completions. H1 is the general projection lemma. H2 is a
finite obstruction on the pinned rows, without a matrix or point labels.
-/
-- Credit: @Rexarrior
-- Agent: OpenResearch | Codex
-- Model: gpt-6.3-astra
-- Earlier analysis of the normalized rows and pins: Kimi K3.1 Pro (OpenCode).
-- Coordinate chart and extraction adapted from @denstu473, PR #174369.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/174369
-- Uses saturated_col from @catyeo18, PR #68017.
open Finset
open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1 (saturated_col)

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ (V D : Finset (Finset (Fin 16))) (P : Finset (Fin 111))
    (K : Fin 111 → Finset (Finset (Fin 16))),
  (∀ p ∈ P, K p ⊆ V ∧ ∀ i : Fin 16, ∃ v ∈ K p, i ∈ v) →
  (∀ v w : Finset (Fin 16), v ≠ w →
    (v ∈ V → w ∈ V → Disjoint v w → ∃! p, p ∈ P ∧ v ∈ K p ∧ w ∈ K p) ∧
    (∀ p ∈ P, v ∈ K p → w ∈ K p → Disjoint v w)) →
  let X := (P.filter fun p => ∃ v ∈ K p, v ∈ D).image K
  ∀ s ∈ V, ∀ t ∈ V, ∃ Y : Finset (Finset (Finset (Fin 16))),
    (∀ B ∈ Y, Disjoint B D ∧ (s ∈ B ∨ t ∈ B)) ∧
    (∀ B ∈ X ∪ Y, B ⊆ V ∧ ∀ i : Fin 16, ∃ v ∈ B, i ∈ v) ∧
    ∀ v w : Finset (Fin 16), v ≠ w →
      (∀ B ∈ X ∪ Y, v ∈ B → w ∈ B → Disjoint v w) ∧
      (∀ B ∈ X ∪ Y, ∀ C ∈ X ∪ Y, v ∈ B → w ∈ B → v ∈ C → w ∈ C → B = C) ∧
      (v ∈ V → w ∈ V → Disjoint v w → (v ∈ D ∨ v = s ∨ v = t) →
        ∃ B ∈ X ∪ Y, v ∈ B ∧ w ∈ B)

def H2 : Prop :=
  let labels : List (Fin 8 × Fin 8) :=
    [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),
     (3,4),(3,7),(4,6),(5,7),(6,7)]
  let atCoord (i : Fin 16) : Finset (Fin 8) := {labels[i.val]!.1, labels[i.val]!.2}
  let star (a : Fin 8) := univ.filter fun i => a ∈ atCoord i
  let edge (e : Fin 16 × Fin 16) : Finset (Fin 16) := {e.1,e.2}
  let D := univ.image star
  let V := D ∪ ((univ.filter fun e : Fin 16 × Fin 16 =>
    e.1 < e.2 ∧ Disjoint (atCoord e.1) (atCoord e.2)).image edge)
  let shape (hs : Finset (Fin 8)) (ms : Finset (Fin 16 × Fin 16)) :=
    hs.image star ∪ ms.image edge
  ¬ ∃ X : Finset (Finset (Finset (Fin 16))),
    shape {2,4,7} {(1,5),(2,7)} ∈ X ∧
    shape {3,5,6} {(0,4),(3,6)} ∈ X ∧
    shape {0,1} {(8,13),(9,12),(10,14),(11,15)} ∈ X ∧
    (∀ B ∈ X, ∃ v ∈ B, v ∈ D) ∧
    ∀ s ∈ V, ∀ t ∈ V, ∃ Y : Finset (Finset (Finset (Fin 16))),
      (∀ B ∈ Y, Disjoint B D ∧ (s ∈ B ∨ t ∈ B)) ∧
      (∀ B ∈ X ∪ Y, B ⊆ V ∧ ∀ i : Fin 16, ∃ v ∈ B, i ∈ v) ∧
      ∀ v w : Finset (Fin 16), v ≠ w →
        (∀ B ∈ X ∪ Y, v ∈ B → w ∈ B → Disjoint v w) ∧
        (∀ B ∈ X ∪ Y, ∀ C ∈ X ∪ Y, v ∈ B → w ∈ B → v ∈ C → w ∈ C → B = C) ∧
        (v ∈ V → w ∈ V → Disjoint v w → (v ∈ D ∨ v = s ∨ v = t) →
          ∃ B ∈ X ∪ Y, v ∈ B ∧ w ∈ B)

section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro project forbid
  dsimp only [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1]
  rintro ⟨M, S, c, r, t1, t2, q, hS, hrows, _, _, hinside, _, hLL, hPP, _, _, _,
    hrinj, hrlt, hc, hr, ht1S, ht1A, ht1B, ht2S, ht2A, ht2B, hqS, hqA, hqB⟩
  let labels : List ((Fin 8) × (Fin 8)) :=
    [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),
     (3,4),(3,7),(4,6),(5,7),(6,7)]

  let atCoord (i : (Fin 16)) : Finset (Fin 8) := {labels[i.val]!.1, labels[i.val]!.2}
  let star (a : (Fin 8)) : (Finset (Fin 16)) := univ.filter fun i => a ∈ atCoord i
  let edge (e : (Fin 16) × (Fin 16)) : (Finset (Fin 16)) := {e.1, e.2}
  let D := univ.image star
  let rows := D ∪ ((univ.filter fun e : Fin 16 × Fin 16 =>
    e.1 < e.2 ∧ Disjoint (atCoord e.1) (atCoord e.2)).image edge)
  let shape (hs : Finset (Fin 8)) (ms : Finset ((Fin 16) × (Fin 16))) : (Finset (Finset (Fin 16))) :=
    hs.image star ∪ ms.image edge

  let Cover (P : Finset (Fin 111)) (K : (Fin 111) → (Finset (Finset (Fin 16)))) : Prop :=
    P.card = 95 ∧
    (∀ p ∈ P, K p ⊆ rows ∧ ∀ i : (Fin 16), ∃ v ∈ K p, i ∈ v) ∧
    ∀ v w : (Finset (Fin 16)), v ≠ w →
      (v ∈ rows → w ∈ rows → Disjoint v w → ∃! p, p ∈ P ∧ v ∈ K p ∧ w ∈ K p) ∧
      (∀ p ∈ P, v ∈ K p → w ∈ K p → Disjoint v w)

  let heavyAt (M : (Fin 8 ⊕ Fin 72) → (Fin 111) → Bool) (p : (Fin 111)) : Finset (Fin 8) :=
    univ.filter fun a => M (.inl a) p = true
  let medAt (M : (Fin 8 ⊕ Fin 72) → (Fin 111) → Bool) (p : (Fin 111)) : Finset (Fin 72) :=
    univ.filter fun b => M (.inr b) p = true

  have star_size (a : (Fin 8)) : (star a).card = 4 := by
    have check : ∀ a : (Fin 8), (star a).card = 4 := by decide
    exact check a

  have distinct_stars : Function.Injective star := by
    intro a b h
    have check : ∀ a b : (Fin 8), star a = star b → a = b := by decide
    exact check a b h

  have distinct_edges {e f : (Fin 16) × (Fin 16)} (he : e.1 < e.2) (hf : f.1 < f.2)
      (h : edge e = edge f) : e = f := by
    have ha : e.1 ∈ edge f := h ▸ (by simp [edge])
    have hb : e.2 ∈ edge f := h ▸ (by simp [edge])
    simp only [edge, mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact False.elim (ne_of_lt he (ha.trans hb.symm))
    · exact Prod.ext ha hb
    · exact False.elim (lt_asymm he (ha.symm ▸ hb.symm ▸ hf))
    · exact False.elim (ne_of_lt he (ha.trans hb.symm))

  let P := univ \ S
  let K (p : Fin 111) := shape (heavyAt M p) ((medAt M p).image r)
  have hc' (i : Fin 16) : heavyAt M (c i).val = atCoord i := hc i
  have h : Cover P K := by
    let foot : (Fin 8 ⊕ Fin 72) → (Finset (Fin 16)) := fun l => univ.filter fun i => M l (c i).val = true
    have foot_spec (l : (Fin 8 ⊕ Fin 72)) (i : (Fin 16)) : i ∈ foot l ↔ M l (c i).val = true := by
      simp [foot]
    have heavy_foot (a : (Fin 8)) : foot (.inl a) = star a := by
      ext i
      have hh : a ∈ atCoord i ↔ M (.inl a) (c i).val = true := by
        rw [← hc' i]
        simp [heavyAt]
      simpa [star, foot_spec] using hh.symm
    have med_foot (b : (Fin 72)) : foot (.inr b) = edge (r b) := by
      ext i
      simpa [edge, foot_spec] using hr b i
    have hv (l : (Fin 8 ⊕ Fin 72)) : foot l ∈ rows := by
      cases l with
      | inl a =>
          rw [heavy_foot]
          exact mem_union_left _ (mem_image_of_mem star (mem_univ a))
      | inr b =>
          rw [med_foot]
          refine mem_union_right _ (mem_image_of_mem edge (mem_filter.mpr ⟨mem_univ _, hrlt b, ?_⟩))
          rw [disjoint_left]
          intro a ha hb
          have hne : (c (r b).1).val ≠ (c (r b).2).val :=
            fun eq => (ne_of_lt (hrlt b)) (c.injective (Subtype.ext eq))
          rw [← hc'] at ha hb
          have heq := (hPP _ _ hne (.inl a) (.inr b)
            (mem_filter.mp ha).2 (mem_filter.mp hb).2 ((hr b _).mpr (Or.inl rfl))
            ((hr b _).mpr (Or.inr rfl)))
          cases heq
    let f : (Fin 8 ⊕ Fin 72) → ↥rows := fun l => ⟨foot l, hv l⟩
    have hf : Function.Injective f := by
      intro l m h
      have heq : foot l = foot m := congrArg Subtype.val h
      cases l with
      | inl a =>
        cases m with
        | inl b =>
          rw [heavy_foot, heavy_foot] at heq
          exact congrArg Sum.inl (distinct_stars heq)
        | inr b =>
          rw [heavy_foot, med_foot] at heq
          have hh := congrArg Finset.card heq
          rw [star_size] at hh
          change 4 = ({(r b).1, (r b).2} : (Finset (Fin 16))).card at hh
          rw [card_pair (ne_of_lt (hrlt b))] at hh
          omega
      | inr a =>
        cases m with
        | inl b =>
          rw [med_foot, heavy_foot] at heq
          have hh := congrArg Finset.card heq
          rw [star_size] at hh
          change ({(r a).1, (r a).2} : (Finset (Fin 16))).card = 4 at hh
          rw [card_pair (ne_of_lt (hrlt a))] at hh
          omega
        | inr b =>
          rw [med_foot, med_foot] at heq
          exact congrArg Sum.inr (hrinj (distinct_edges (hrlt a) (hrlt b) heq))
    have hs : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by rw [Fintype.card_coe]; decide⟩).2
    have mem_foot (p : (Fin 111)) (v : (Finset (Fin 16))) :
        v ∈ shape (heavyAt M p) ((medAt M p).image r) ↔
        ∃ l : (Fin 8 ⊕ Fin 72), M l p = true ∧ foot l = v := by
      dsimp only [shape]
      simp only [mem_union, mem_image, heavyAt, medAt, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨e, ⟨b, hb, rfl⟩, rfl⟩)
        · exact ⟨.inl a, ha, heavy_foot a⟩
        · exact ⟨.inr b, hb, med_foot b⟩
      · rintro ⟨a | b, h, rfl⟩
        · exact Or.inl ⟨a, h, (heavy_foot a).symm⟩
        · exact Or.inr ⟨r b, ⟨b, h, rfl⟩, (med_foot b).symm⟩
    have local_mem (l : (Fin 8 ⊕ Fin 72)) (p : (Fin 111)) :
        foot l ∈ shape (heavyAt M p) ((medAt M p).image r) ↔ M l p = true := by
      constructor
      · intro h
        obtain ⟨m, hm, eq⟩ := (mem_foot p _).mp h
        exact hf (Subtype.ext eq) ▸ hm
      · exact fun h => (mem_foot p _).mpr ⟨l, h, rfl⟩
    have deg (i : (Fin 16)) : (univ.filter fun l : (Fin 8 ⊕ Fin 72) => M l (c i).val = true).card = 11 := by
      have h := hinside (c i).val (c i).property
      have eq : (univ.filter fun l : (Fin 8 ⊕ Fin 72) => M l (c i).val = true) =
          (heavyAt M (c i).val).disjSum (medAt M (c i).val) := by
        ext l
        cases l <;> simp [heavyAt, medAt]
      rw [eq, card_disjSum, h.1, h.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [card_sdiff_of_subset (subset_univ S), hS, card_univ, Fintype.card_fin]
    · intro p hp
      refine ⟨?_, ?_⟩
      · intro v h
        obtain ⟨l, _, rfl⟩ := (mem_foot p v).mp h
        exact hv l
      · intro i
        have hne : (c i).val ≠ p := fun eq => (mem_sdiff.mp hp).2 (eq ▸ (c i).property)
        obtain ⟨l, ⟨hl, hm⟩, _⟩ := saturated_col M hrows hPP (c i).val (deg i) p hne
        exact ⟨foot l, (local_mem l p).mpr hm, (foot_spec l i).mpr hl⟩
    · intro v w hne
      constructor
      · intro hv' hw' hdis
        obtain ⟨l, hl⟩ := hs ⟨v, hv'⟩
        obtain ⟨m, hm⟩ := hs ⟨w, hw'⟩
        have hl' : foot l = v := congrArg Subtype.val hl
        have hm' : foot m = w := congrArg Subtype.val hm
        subst v
        subst w
        obtain ⟨p, ⟨hp, hmp⟩, uniq⟩ := hLL l m (fun e => hne (congrArg foot e))
        have hout : p ∉ S := by
          intro hin
          let i := c.symm ⟨p, hin⟩
          have hi : (c i).val = p := congrArg Subtype.val (c.apply_symm_apply ⟨p, hin⟩)
          exact disjoint_left.mp hdis ((foot_spec l i).mpr (hi.symm ▸ hp))
            ((foot_spec m i).mpr (hi.symm ▸ hmp))
        refine ⟨p, ⟨mem_sdiff.mpr ⟨mem_univ _, hout⟩, (local_mem l p).mpr hp,
          (local_mem m p).mpr hmp⟩, ?_⟩
        intro q hq
        exact uniq q ⟨(local_mem l q).mp hq.2.1, (local_mem m q).mp hq.2.2⟩
      · intro p hp h1 h2
        obtain ⟨l, hl, rfl⟩ := (mem_foot p v).mp h1
        obtain ⟨m, hm, rfl⟩ := (mem_foot p w).mp h2
        rw [disjoint_left]
        intro i hil him
        have hne' : p ≠ (c i).val := fun e => (mem_sdiff.mp hp).2 (e.symm ▸ (c i).property)
        exact hne (congrArg foot (hPP _ _ hne' l m hl ((foot_spec l i).mp hil)
          hm ((foot_spec m i).mp him)))

  let X := (P.filter fun p => ∃ v ∈ K p, v ∈ D).image K
  have pinned {p : Fin 111} {hs : Finset (Fin 8)} {ms : Finset (Fin 16 × Fin 16)}
      (hp : p ∉ S) (ha : heavyAt M p = hs) (hb : (medAt M p).image r = ms)
      (hn : hs.Nonempty) : shape hs ms ∈ X := by
    obtain ⟨a,ha'⟩ := hn
    have e : K p = shape hs ms := by dsimp only [K]; rw [ha,hb]
    refine mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hp⟩,
      star a, ?_, mem_image_of_mem star (mem_univ _)⟩, e⟩
    rw [e]
    exact mem_union_left _ (mem_image_of_mem star ha')
  apply forbid
  refine ⟨X, pinned ht1S ht1A ht1B (by simp), pinned ht2S ht2A ht2B (by simp),
    pinned hqS hqA hqB (by simp), ?_, project rows D P K h.2.1 h.2.2⟩
  intro B hB
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hB
  exact (mem_filter.mp hp).2

end
end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2
