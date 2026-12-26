import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Symmetry-quotiented 3-hypothesis reduction of
`Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
(`0xfc02187`, `(p2031, {p2031, p2301, p2310})` leaf).

Extracts the forced size-6 block `t_{0,1}` (stars 0 and 1, matching rows 2 and 3 by a
derangement `π : Fin 4 → Fin 4`) and quotients the 9 derangements in each of the 3
column-matching branches by its exact non-transposing stabilizer:
- `H1`: `(p2031, p2031)` quotiented by `g7 = swap 2 3 * swap 6 7 * swap 0 1 * swap 4 5` (9 → 8).
- `H2`: `(p2031, p2301)` quotiented by `g7` (9 → 8).
- `H3`: `(p2031, p2310)` quotiented by `g6 = swap 6 7 * swap 0 1 * swap 4 5` (9 → 7).
-/

open Finset

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

private abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
private abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51

private def pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i, j), h⟩)

private def S : Finset P :=
  ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val * (15 - e.1.1.val) / 2 + e.1.2.val - e.1.1.val - 1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))

private def star (a : Fin 8) : Finset P :=
  S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)

private def C : Finset (Finset P) :=
  S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)

private def row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star Subtype.val

private def gridPt (r c : Fin 4) : P :=
  pt ⟨r.val, by omega⟩ ⟨c.val + 4, by omega⟩ (by simp [Fin.lt_def]; omega)

private def HasRowMatch (F : Finset (Finset (Fin 8 ⊕ ↥C))) (π : Fin 4 → Fin 4) : Prop :=
  ∃ t ∈ F, Sum.inl (2 : Fin 8) ∈ t ∧ Sum.inl (3 : Fin 8) ∈ t ∧
    ∀ j : Fin 4, ∃ c : ↥C, Sum.inr c ∈ t ∧ c.val = {gridPt 0 j, gridPt 1 (π j)}

private def HasColMatch (F : Finset (Finset (Fin 8 ⊕ ↥C))) (π : Fin 4 → Fin 4) : Prop :=
  ∃ t ∈ F, Sum.inl (6 : Fin 8) ∈ t ∧ Sum.inl (7 : Fin 8) ∈ t ∧
    ∀ i : Fin 4, ∃ c : ↥C, Sum.inr c ∈ t ∧ c.val = {gridPt i 0, gridPt (π i) 1}

private def HasRow01Match (F : Finset (Finset (Fin 8 ⊕ ↥C))) (π : Fin 4 → Fin 4) : Prop :=
  ∃ t ∈ F, Sum.inl (0 : Fin 8) ∈ t ∧ Sum.inl (1 : Fin 8) ∈ t ∧
    ∀ j : Fin 4, ∃ c : ↥C, Sum.inr c ∈ t ∧ c.val = {gridPt 2 j, gridPt 3 (π j)}

private def HasRow01In (F : Finset (Finset (Fin 8 ⊕ ↥C))) (L : List (Fin 4 → Fin 4)) : Prop :=
  ∃ π ∈ L, HasRow01Match F π

private def p2031 : Fin 4 → Fin 4 := ![2, 0, 3, 1]
private def p2301 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
private def p2310 : Fin 4 → Fin 4 := ![2, 3, 1, 0]
private def d1032 : Fin 4 → Fin 4 := ![1, 0, 3, 2]
private def d1230 : Fin 4 → Fin 4 := ![1, 2, 3, 0]
private def d1302 : Fin 4 → Fin 4 := ![1, 3, 0, 2]
private def d2031 : Fin 4 → Fin 4 := ![2, 0, 3, 1]
private def d2301 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
private def d2310 : Fin 4 → Fin 4 := ![2, 3, 1, 0]
private def d3012 : Fin 4 → Fin 4 := ![3, 0, 1, 2]
private def d3201 : Fin 4 → Fin 4 := ![3, 2, 0, 1]
private def d3210 : Fin 4 → Fin 4 := ![3, 2, 1, 0]

private def ValidF (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C))) : Prop :=
  b.val = {pt 0 4 (by decide), pt 1 5 (by decide)} ∧
  let pivot : Fin 8 ⊕ ↥C := .inr b
  (F.filter (fun t => t.card = 6)).card = 12 ∧
  (F.filter (fun t => t.card = 7)).card = 32 ∧
  (F.filter (fun t => t.card = 8)).card = 5 ∧
  (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ pivot ∈ t)) ∧
  (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
  (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
    ∃! t, t ∈ F ∧ Sum.inl a ∈ t ∧ l ∈ t) ∧
  (∀ t ∈ F, t.card = 6 → pivot ∉ t)

/- ### Stabilizer involutions `g6` (`false`) and `g7` (`true`) -/

private def stabG (u : Bool) : Equiv.Perm (Fin 8) :=
  (if u then Equiv.swap 2 3 else 1) * Equiv.swap 6 7 * Equiv.swap 0 1 * Equiv.swap 4 5

private def mkQ (i j : Fin 8) (hij : i ≠ j) : Q :=
  if h : i < j then ⟨(i, j), h⟩
  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

private def actQFn (g : Equiv.Perm (Fin 8)) (e : Q) : Q :=
  mkQ (g e.1.1) (g e.1.2) (fun h => ne_of_lt e.2 (g.injective h))

private lemma actQFn_inv (g : Equiv.Perm (Fin 8)) (e : Q) :
    actQFn g⁻¹ (actQFn g e) = e := by
  dsimp [actQFn, mkQ]
  split_ifs with h1 h2 h3
  · ext <;> simp
  · exact (h2 (by simpa using e.2)).elim
  · exact (not_lt_of_gt e.2 (by simpa using h3)).elim
  · ext <;> simp

private def actQ (g : Equiv.Perm (Fin 8)) : Q ≃ Q where
  toFun := actQFn g
  invFun := actQFn g⁻¹
  left_inv := actQFn_inv g
  right_inv := fun e => by simpa using actQFn_inv g⁻¹ e

private def actP (u : Bool) : P ≃ P :=
  Equiv.sumCongr (Equiv.sumCongr (actQ (stabG u)) (Equiv.refl _)) (Equiv.refl _)

private lemma stab_preserves_bit (u : Bool) :
    ∀ e : Q,
      (0xfc02187 : ℕ).testBit ((actQ (stabG u) e).1.1.val * (15 - (actQ (stabG u) e).1.1.val) / 2 +
        (actQ (stabG u) e).1.2.val - (actQ (stabG u) e).1.1.val - 1) =
      (0xfc02187 : ℕ).testBit (e.1.1.val * (15 - e.1.1.val) / 2 + e.1.2.val - e.1.1.val - 1) := by
  cases u <;> decide

private lemma stab_preserves_S (u : Bool) : S.map (actP u).toEmbedding = S := by
  ext p
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, S, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, ⟨e, he, rfl⟩, rfl⟩
    refine ⟨actQ (stabG u) e, ?_, rfl⟩
    rw [stab_preserves_bit u e]
    exact he
  · rintro ⟨e, he, rfl⟩
    refine ⟨Sum.inl (Sum.inl ((actQ (stabG u)).symm e)),
      ⟨(actQ (stabG u)).symm e, ?_, rfl⟩, ?_⟩
    · have h := stab_preserves_bit u ((actQ (stabG u)).symm e)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans he
    · simp [actP]

private lemma stab_star_mem (u : Bool) (a : Fin 8) (e : Q) :
    (stabG u a = (actQ (stabG u) e).1.1 ∨ stabG u a = (actQ (stabG u) e).1.2) ↔
    (a = e.1.1 ∨ a = e.1.2) := by
  dsimp [actQ, actQFn, mkQ]
  split_ifs
  · constructor
    · rintro (h | h)
      · exact Or.inl ((stabG u).injective h)
      · exact Or.inr ((stabG u).injective h)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  · constructor
    · rintro (h | h)
      · exact Or.inr ((stabG u).injective h)
      · exact Or.inl ((stabG u).injective h)
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl

private lemma stab_maps_star (u : Bool) (a : Fin 8) :
    (star a).map (actP u).toEmbedding = star (stabG u a) := by
  ext p
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, star, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hqS, hqa⟩, rfl⟩
    have hpS : actP u q ∈ S := by
      rw [← stab_preserves_S u]; exact Finset.mem_map.mpr ⟨q, hqS, rfl⟩
    refine ⟨hpS, ?_⟩
    rcases Finset.mem_image.mp hqS with ⟨e, _, rfl⟩
    simpa [actP, stab_star_mem u a e] using hqa
  · rintro ⟨hpS, hpa⟩
    have hqS : (actP u).symm p ∈ S := by
      have hpS' : p ∈ S.map (actP u).toEmbedding := by rw [stab_preserves_S u]; exact hpS
      rcases Finset.mem_map.mp hpS' with ⟨q, hqS, rfl⟩
      simpa using hqS
    refine ⟨(actP u).symm p, ⟨hqS, ?_⟩, Equiv.apply_symm_apply _ _⟩
    rcases Finset.mem_image.mp hqS with ⟨e, _, heq⟩
    have hp_eq : p = Sum.inl (Sum.inl (actQ (stabG u) e)) := by
      rw [← Equiv.apply_symm_apply (actP u) p, ← heq]; rfl
    rw [hp_eq] at hpa
    rw [← heq]
    simpa [actP, stab_star_mem u a e] using hpa

private lemma stab_preserves_C (u : Bool) (s : Finset P) :
    s ∈ C ↔ s.map (actP u).toEmbedding ∈ C := by
  simp only [C, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨hsS, hsc⟩, hnot⟩
    refine ⟨⟨?_, by simp [hsc]⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
      rw [← stab_preserves_S u]; exact Finset.mem_map.mpr ⟨q, hsS hq, rfl⟩
    · rintro ⟨a, ha⟩
      apply hnot
      refine ⟨(stabG u).symm a, ?_, hsc⟩
      intro q hq
      have h1 : actP u q ∈ star a := ha.1 (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
      have h2 : (star ((stabG u).symm a)).map (actP u).toEmbedding = star a := by
        simpa using stab_maps_star u ((stabG u).symm a)
      rw [← h2] at h1
      rcases Finset.mem_map.mp h1 with ⟨q', hq', hqq'⟩
      exact ((actP u).injective hqq') ▸ hq'
  · rintro ⟨⟨hsS, hsc⟩, hnot⟩
    have hsc' : s.card = 2 := by simpa using hsc
    refine ⟨⟨?_, hsc'⟩, ?_⟩
    · intro q hq
      have h1 : actP u q ∈ S := hsS (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [← stab_preserves_S u] at h1
      rcases Finset.mem_map.mp h1 with ⟨q', hq', hqq'⟩
      exact ((actP u).injective hqq') ▸ hq'
    · rintro ⟨a, ha⟩
      apply hnot
      refine ⟨stabG u a, ?_, hsc⟩
      rw [← stab_maps_star u a]
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact Finset.mem_map.mpr ⟨q, ha.1 hq, rfl⟩

private def actC (u : Bool) : ↥C ≃ ↥C where
  toFun c := ⟨c.val.map (actP u).toEmbedding, (stab_preserves_C u c.val).mp c.2⟩
  invFun c := ⟨c.val.map (actP u).symm.toEmbedding, by
    rw [stab_preserves_C u]
    have : (c.val.map (actP u).symm.toEmbedding).map (actP u).toEmbedding = c.val := by ext p; simp
    rw [this]; exact c.2⟩
  left_inv c := by ext p; simp
  right_inv c := by ext p; simp

private def actLine (u : Bool) : (Fin 8 ⊕ ↥C) ≃ (Fin 8 ⊕ ↥C) :=
  Equiv.sumCongr (stabG u) (actC u)

private lemma actLine_row (u : Bool) (l : Fin 8 ⊕ ↥C) :
    row (actLine u l) = (row l).map (actP u).toEmbedding := by
  cases l with
  | inl a => exact (stab_maps_star u a).symm
  | inr c => rfl

private lemma stab_fixes_pivot (u : Bool) :
    ({pt 0 4 (by decide), pt 1 5 (by decide)} : Finset P).map (actP u).toEmbedding =
    {pt 0 4 (by decide), pt 1 5 (by decide)} := by
  cases u <;> decide

private def actF (u : Bool) (F : Finset (Finset (Fin 8 ⊕ ↥C))) : Finset (Finset (Fin 8 ⊕ ↥C)) :=
  F.map (Finset.mapEmbedding (actLine u).toEmbedding).toEmbedding

private lemma actF_valid (u : Bool) (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C)))
    (hV : ValidF b F) : ValidF b (actF u F) := by
  rcases hV with ⟨hb, h6, h7, h8, hcards, hcov, hinter, huniq, hnopiv⟩
  have hactb : actC u b = b := Subtype.ext (by dsimp [actC]; rw [hb, stab_fixes_pivot u])
  have hactpiv : actLine u (.inr b) = .inr b := by simp [actLine, hactb]
  have hmap_card : ∀ t : Finset (Fin 8 ⊕ ↥C), (t.map (actLine u).toEmbedding).card = t.card :=
    fun t => Finset.card_map _
  have hfilt_card : ∀ n, ((actF u F).filter (fun t => t.card = n)).card =
      (F.filter (fun t => t.card = n)).card := by
    intro n
    have : (actF u F).filter (fun t => t.card = n) =
        (F.filter (fun t => t.card = n)).map (Finset.mapEmbedding (actLine u).toEmbedding).toEmbedding := by
      ext t
      simp only [actF, Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hc⟩; exact ⟨w, ⟨hw, by simpa [hmap_card] using hc⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hc⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, by simpa [hmap_card] using hc⟩
    rw [this, Finset.card_map]
  refine ⟨hb, by rw [hfilt_card 6, h6], by rw [hfilt_card 7, h7], by rw [hfilt_card 8, h8],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_map.mp ht with ⟨w, hw, rfl⟩
    change (w.map (actLine u).toEmbedding).card = 6 ∨ (w.map (actLine u).toEmbedding).card = 7 ∨
      ((w.map (actLine u).toEmbedding).card = 8 ∧ Sum.inr b ∈ w.map (actLine u).toEmbedding)
    rw [hmap_card]
    rcases hcards w hw with h | h | ⟨h, hp⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, hactpiv ▸ Finset.mem_map.mpr ⟨.inr b, hp, rfl⟩⟩)
  · intro t ht s hs
    rcases Finset.mem_map.mp ht with ⟨w, hw, rfl⟩
    have hs' : (actP u).symm s ∈ S := by
      have : s ∈ S.map (actP u).toEmbedding := by rw [stab_preserves_S u]; exact hs
      rcases Finset.mem_map.mp this with ⟨q, hq, rfl⟩; simpa using hq
    rcases hcov w hw _ hs' with ⟨l0, ⟨hl0w, hl0s⟩, hl0uniq⟩
    refine ⟨actLine u l0, ⟨Finset.mem_map.mpr ⟨l0, hl0w, rfl⟩, ?_⟩, ?_⟩
    · rw [actLine_row]
      exact Finset.mem_map.mpr ⟨(actP u).symm s, hl0s, Equiv.apply_symm_apply _ _⟩
    · rintro l ⟨hl, hls⟩
      rcases Finset.mem_map.mp hl with ⟨l', hl'w, rfl⟩
      rw [Equiv.toEmbedding_apply, actLine_row] at hls
      rcases Finset.mem_map.mp hls with ⟨s', hs'l, hs'eq⟩
      have hs'eq' : s' = (actP u).symm s := by rw [← hs'eq]; exact (Equiv.symm_apply_apply _ _).symm
      rw [hs'eq'] at hs'l
      exact congrArg (actLine u) (hl0uniq l' ⟨hl'w, hs'l⟩)
  · intro t ht w hw htw l hlt m hmt hlw hmw
    rcases Finset.mem_map.mp ht with ⟨t', ht', rfl⟩
    rcases Finset.mem_map.mp hw with ⟨w', hw', rfl⟩
    have hne : t' ≠ w' := fun h => htw (by rw [h])
    rcases Finset.mem_map.mp hlt with ⟨l', hl't, rfl⟩
    rcases Finset.mem_map.mp hmt with ⟨m', hm't, rfl⟩
    rcases Finset.mem_map.mp hlw with ⟨l'', hl''w, hl''eq⟩
    rcases Finset.mem_map.mp hmw with ⟨m'', hm''w, hm''eq⟩
    exact congrArg (actLine u) (hinter t' ht' w' hw' hne l' hl't m' hm't
      (((actLine u).injective hl''eq) ▸ hl''w) (((actLine u).injective hm''eq) ▸ hm''w))
  · intro a l hne hdisj
    let a' := (stabG u).symm a
    let l' := (actLine u).symm l
    have hne' : Sum.inl a' ≠ l' := fun h => hne (by simpa [a', l', actLine] using congrArg (actLine u) h)
    have hdisj' : Disjoint (star a') (row l') := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : actP u p ∈ star a := by
        have := stab_maps_star u a'; simp only [a', Equiv.apply_symm_apply] at this
        rw [← this]; exact Finset.mem_map.mpr ⟨p, hp1, rfl⟩
      have h2 : actP u p ∈ row l := by
        have := actLine_row u l'; simp only [l', Equiv.apply_symm_apply] at this
        rw [this]; exact Finset.mem_map.mpr ⟨p, hp2, rfl⟩
      exact Finset.disjoint_left.mp hdisj h1 h2
    rcases huniq a' l' hne' hdisj' with ⟨t0, ⟨ht0F, ha't0, hl't0⟩, ht0uniq⟩
    refine ⟨t0.map (actLine u).toEmbedding, ⟨Finset.mem_map.mpr ⟨t0, ht0F, rfl⟩, ?_, ?_⟩, ?_⟩
    · have : Sum.inl a = actLine u (Sum.inl a') := by simp [a', actLine]
      rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl a', ha't0, rfl⟩
    · have : l = actLine u l' := by simp [l']
      rw [this]; exact Finset.mem_map.mpr ⟨l', hl't0, rfl⟩
    · rintro t ⟨htF, hat, hlt⟩
      rcases Finset.mem_map.mp htF with ⟨w, hwF, rfl⟩
      have ha'w : Sum.inl a' ∈ w := by
        rcases Finset.mem_map.mp hat with ⟨x, hxw, hx⟩
        have hx' : x = Sum.inl a' := (actLine u).injective (by simpa [a', actLine] using hx)
        rwa [← hx']
      have hl'w : l' ∈ w := by
        rcases Finset.mem_map.mp hlt with ⟨x, hxw, hx⟩
        have hx' : x = l' := (actLine u).injective (by simpa [l'] using hx)
        rwa [← hx']
      rw [ht0uniq w ⟨hwF, ha'w, hl'w⟩]; rfl
  · intro t ht hc hpiv
    rcases Finset.mem_map.mp ht with ⟨w, hw, rfl⟩
    change (w.map (actLine u).toEmbedding).card = 6 at hc
    rw [hmap_card] at hc
    rcases Finset.mem_map.mp hpiv with ⟨x, hxw, hx⟩
    have hx' : x = .inr b := (actLine u).injective (by simpa [hactpiv] using hx)
    exact hnopiv w hw hc (hx' ▸ hxw)

/- ### Extracting the forced derangement `t_{0,1}` -/

private lemma gridPt_mem_S (r c : Fin 4) : gridPt r c ∈ S := by
  fin_cases r <;> fin_cases c <;> decide

private lemma gridPt_mem_star_row (r c : Fin 4) (a : Fin 4) :
    gridPt r c ∈ star ⟨a.val, by omega⟩ ↔ r = a := by
  fin_cases r <;> fin_cases c <;> fin_cases a <;> decide

private lemma gridPt_mem_star_col (r c : Fin 4) (a : Fin 4) :
    gridPt r c ∈ star ⟨a.val + 4, by omega⟩ ↔ c = a := by
  fin_cases r <;> fin_cases c <;> fin_cases a <;> decide

private lemma gridPt_inj {r1 c1 r2 c2 : Fin 4} (h : gridPt r1 c1 = gridPt r2 c2) :
    r1 = r2 ∧ c1 = c2 := by
  fin_cases r1 <;> fin_cases c1 <;> fin_cases r2 <;> fin_cases c2 <;> simp_all [gridPt, pt]

private lemma mem_S_exists_gridPt (p : P) (hp : p ∈ S) :
    ∃ r c : Fin 4, p = gridPt r c := by
  have hS : S = (univ : Finset (Fin 4 × Fin 4)).image (fun rc => gridPt rc.1 rc.2) := by decide
  rw [hS] at hp
  rcases Finset.mem_image.mp hp with ⟨⟨r, c⟩, _, rfl⟩
  exact ⟨r, c, rfl⟩

private lemma chord_disjoint_coords (c : ↥C) (r1 c1 r2 c2 : Fin 4)
    (h1 : gridPt r1 c1 ∈ c.val) (h2 : gridPt r2 c2 ∈ c.val) (hne : gridPt r1 c1 ≠ gridPt r2 c2) :
    r1 ≠ r2 ∧ c1 ≠ c2 := by
  have hC := c.2
  simp only [C, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_univ,
    true_and] at hC
  have hpair : c.val = {gridPt r1 c1, gridPt r2 c2} := by
    have hsub : {gridPt r1 c1, gridPt r2 c2} ⊆ c.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hC.1.2])).symm
  constructor
  · intro hr; subst hr; apply hC.2
    refine ⟨⟨r1.val, by omega⟩, ?_, hC.1.2⟩
    rw [hpair]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (gridPt_mem_star_row r1 c1 r1).mpr rfl
    · exact (gridPt_mem_star_row r1 c2 r1).mpr rfl
  · intro hc; subst hc; apply hC.2
    refine ⟨⟨c1.val + 4, by omega⟩, ?_, hC.1.2⟩
    rw [hpair]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (gridPt_mem_star_col r1 c1 c1).mpr rfl
    · exact (gridPt_mem_star_col r2 c1 c1).mpr rfl

private lemma star_card_4 (a : Fin 8) : (star a).card = 4 := by
  fin_cases a <;> decide

private lemma row_card (l : Fin 8 ⊕ ↥C) : (row l).card = if l.isLeft then 4 else 2 := by
  cases l with
  | inl a => simp [row, star_card_4]
  | inr c =>
    have hC := c.2; simp only [C, Finset.mem_sdiff, Finset.mem_powersetCard] at hC
    simp [row, hC.1.2]

private lemma row_subset_S (l : Fin 8 ⊕ ↥C) : row l ⊆ S := by
  cases l with
  | inl a => exact Finset.filter_subset _ _
  | inr c =>
    have hC := c.2; simp only [C, Finset.mem_sdiff, Finset.mem_powersetCard] at hC
    exact hC.1.1

private lemma clique_stars_01 (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C)))
    (hV : ValidF b F) (t : Finset (Fin 8 ⊕ ↥C)) (ht : t ∈ F)
    (h0 : Sum.inl (0 : Fin 8) ∈ t) (h1 : Sum.inl (1 : Fin 8) ∈ t) :
    ∀ a : Fin 8, Sum.inl a ∈ t → a = 0 ∨ a = 1 := by
  classical
  rcases hV with ⟨_, _, _, _, hcards, hcov, _, _, _⟩
  have hsum : ∑ l ∈ t, (row l).card = 16 := by
    have hpart : S = t.biUnion row := by
      ext s; simp only [Finset.mem_biUnion]
      exact ⟨fun hs => let ⟨l, hl, _⟩ := hcov t ht s hs; ⟨l, hl.1, hl.2⟩,
             fun ⟨l, _, hsl⟩ => row_subset_S l hsl⟩
    have hdisj : (t : Set (Fin 8 ⊕ ↥C)).PairwiseDisjoint row := by
      intro l1 hl1 l2 hl2 hne'; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases hcov t ht s (row_subset_S l1 hs1) with ⟨_, _, huniq⟩
      exact hne' ((huniq l1 ⟨hl1, hs1⟩).trans (huniq l2 ⟨hl2, hs2⟩).symm)
    have hS16 : S.card = 16 := by decide
    rw [← Finset.card_biUnion hdisj, ← hpart, hS16]
  let L := t.filter (fun l => l.isLeft)
  let R := t.filter (fun l => !l.isLeft)
  have hU : L ∪ R = t := by
    ext l; simp only [L, R, Finset.mem_union, Finset.mem_filter]; cases l.isLeft <;> simp
  have hD : Disjoint L R := by
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [L, R, Finset.mem_filter] at h1 h2; simp [h1.2] at h2
  have hLR_card : L.card + R.card = t.card := by rw [← Finset.card_union_of_disjoint hD, hU]
  have hLR_sum : 4 * L.card + 2 * R.card = 16 := by
    rw [← hU, Finset.sum_union hD] at hsum
    have hL : ∑ l ∈ L, (row l).card = 4 * L.card := by
      calc ∑ l ∈ L, (row l).card = ∑ _l ∈ L, 4 :=
            Finset.sum_congr rfl fun l hl => by rw [row_card, (Finset.mem_filter.mp hl).2]; rfl
        _ = 4 * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hR : ∑ l ∈ R, (row l).card = 2 * R.card := by
      calc ∑ l ∈ R, (row l).card = ∑ _l ∈ R, 2 :=
            Finset.sum_congr rfl fun l hl => by
              have hf : l.isLeft = false := by simpa using (Finset.mem_filter.mp hl).2
              rw [row_card, hf]; rfl
        _ = 2 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hL, hR] at hsum; exact hsum
  have hsub : ({Sum.inl (0 : Fin 8), Sum.inl 1} : Finset (Fin 8 ⊕ ↥C)) ⊆ L := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [L, h0, h1]
  have hc2 : ({Sum.inl (0 : Fin 8), Sum.inl 1} : Finset (Fin 8 ⊕ ↥C)).card = 2 :=
    Finset.card_pair (by decide)
  have hL_ge : 2 ≤ L.card := hc2 ▸ Finset.card_le_card hsub
  have ht_ge : 6 ≤ t.card := by rcases hcards t ht with h | h | ⟨h, _⟩ <;> omega
  have hL_eq : L.card = 2 := by omega
  have hL_pair : L = {Sum.inl (0 : Fin 8), Sum.inl 1} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  intro a ha
  have : Sum.inl a ∈ L := Finset.mem_filter.mpr ⟨ha, rfl⟩
  rw [hL_pair] at this
  simpa only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] using this

private lemma exists_row01_derangement (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C)))
    (hV : ValidF b F) :
    ∃ π : Fin 4 → Fin 4, Function.Bijective π ∧ (∀ j, π j ≠ j) ∧ HasRow01Match F π := by
  have hdisj01 : Disjoint (star 0) (star 1) := by decide
  rcases hV.2.2.2.2.2.2.2.1 0 (Sum.inl 1) (by decide) hdisj01 with ⟨t, ⟨htF, h0t, h1t⟩, _⟩
  have hstars := clique_stars_01 b F hV t htF h0t h1t
  have hcov := hV.2.2.2.2.2.1 t htF
  have hmatch : ∀ j : Fin 4, ∃ k : Fin 4, k ≠ j ∧
      ∃ c : ↥C, Sum.inr c ∈ t ∧ c.val = {gridPt 2 j, gridPt 3 k} := by
    intro j
    rcases hcov (gridPt 2 j) (gridPt_mem_S 2 j) with ⟨l, ⟨hlt, hsl⟩, _⟩
    cases l with
    | inl a =>
      rcases hstars a hlt with rfl | rfl
      · exact absurd ((gridPt_mem_star_row 2 j 0).mp hsl) (by decide)
      · exact absurd ((gridPt_mem_star_row 2 j 1).mp hsl) (by decide)
    | inr c =>
      have hc2 : c.val.card = 2 := by
        have := c.2; simp only [C, Finset.mem_sdiff, Finset.mem_powersetCard] at this; exact this.1.2
      rcases Finset.card_eq_two.mp hc2 with ⟨p1, p2, hpne, hceq⟩
      have hother : ∃ q ∈ c.val, q ≠ gridPt 2 j := by
        have hmem : gridPt 2 j ∈ ({p1, p2} : Finset P) := hceq ▸ hsl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact ⟨p2, hceq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2),
            fun he => hpne (h.symm.trans he.symm)⟩
        · exact ⟨p1, hceq ▸ Finset.mem_insert_self p1 {p2}, fun he => hpne (he.trans h)⟩
      rcases hother with ⟨q, hqc, hqne⟩
      rcases mem_S_exists_gridPt q (row_subset_S (.inr c) hqc) with ⟨r, k, rfl⟩
      have hdisj0 : Disjoint (star 0) c.val := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        rcases hcov s (row_subset_S (.inl 0) hs1) with ⟨_, _, hu⟩
        exact Sum.inl_ne_inr ((hu (.inl 0) ⟨h0t, hs1⟩).trans (hu (.inr c) ⟨hlt, hs2⟩).symm)
      have hdisj1 : Disjoint (star 1) c.val := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        rcases hcov s (row_subset_S (.inl 1) hs1) with ⟨_, _, hu⟩
        exact Sum.inl_ne_inr ((hu (.inl 1) ⟨h1t, hs1⟩).trans (hu (.inr c) ⟨hlt, hs2⟩).symm)
      have hrne0 : r ≠ 0 := fun hr => by
        subst hr; exact Finset.disjoint_left.mp hdisj0 ((gridPt_mem_star_row 0 k 0).mpr rfl) hqc
      have hrne1 : r ≠ 1 := fun hr => by
        subst hr; exact Finset.disjoint_left.mp hdisj1 ((gridPt_mem_star_row 1 k 1).mpr rfl) hqc
      have ⟨hrne2, hkne⟩ := chord_disjoint_coords c 2 j r k hsl hqc hqne.symm
      have hr3 : r = 3 := by fin_cases r <;> simp_all
      subst hr3
      have hpair : c.val = {gridPt 2 j, gridPt 3 k} := by
        have hsub : {gridPt 2 j, gridPt 3 k} ⊆ c.val := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hqne.symm, hc2])).symm
      exact ⟨k, hkne.symm, c, hlt, hpair⟩
  choose π hπne hC hCt hCeq using hmatch
  have hinj : Function.Injective π := by
    intro j1 j2 heq
    by_contra hne
    have hmem1 : gridPt 3 (π j1) ∈ (hC j1).val := by rw [hCeq j1]; simp
    have hmem2 : gridPt 3 (π j1) ∈ (hC j2).val := by rw [hCeq j2, heq]; simp
    rcases hcov (gridPt 3 (π j1)) (gridPt_mem_S 3 (π j1)) with ⟨_, _, hu⟩
    have hceq : hC j1 = hC j2 := Sum.inr.inj ((hu (.inr (hC j1)) ⟨hCt j1, hmem1⟩).trans
      (hu (.inr (hC j2)) ⟨hCt j2, hmem2⟩).symm)
    have hmem0 : gridPt 2 j1 ∈ ({gridPt 2 j2, gridPt 3 (π j2)} : Finset P) := by
      rw [← hCeq j2, ← hceq, hCeq j1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0
    rcases hmem0 with h | h
    · exact hne (gridPt_inj h).2
    · exact absurd (gridPt_inj h).1 (by decide)
  exact ⟨π, ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, hπne,
    ⟨t, htF, h0t, h1t, fun j => ⟨hC j, hCt j, hCeq j⟩⟩⟩

private def allDerangs : List (Fin 4 → Fin 4) :=
  [d1032, d1230, d1302, d2031, d2301, d2310, d3012, d3201, d3210]

private lemma derang_mem_all (π : Fin 4 → Fin 4)
    (hbij : Function.Bijective π) (hne : ∀ i, π i ≠ i) :
    π ∈ allDerangs := by
  have h0 : π 0 = 1 ∨ π 0 = 2 ∨ π 0 = 3 := by
    have := hne 0; generalize hv : π 0 = v at this ⊢; fin_cases v <;> simp_all
  have h1 : π 1 = 0 ∨ π 1 = 2 ∨ π 1 = 3 := by
    have := hne 1; generalize hv : π 1 = v at this ⊢; fin_cases v <;> simp_all
  have h2 : π 2 = 0 ∨ π 2 = 1 ∨ π 2 = 3 := by
    have := hne 2; generalize hv : π 2 = v at this ⊢; fin_cases v <;> simp_all
  have h3 : π 3 = 0 ∨ π 3 = 1 ∨ π 3 = 2 := by
    have := hne 3; generalize hv : π 3 = v at this ⊢; fin_cases v <;> simp_all
  have hne01 : π 0 ≠ π 1 := fun h => by have := hbij.1 h; cases this
  have hne02 : π 0 ≠ π 2 := fun h => by have := hbij.1 h; cases this
  have hne03 : π 0 ≠ π 3 := fun h => by have := hbij.1 h; cases this
  have hne12 : π 1 ≠ π 2 := fun h => by have := hbij.1 h; cases this
  have hne13 : π 1 ≠ π 3 := fun h => by have := hbij.1 h; cases this
  have hne23 : π 2 ≠ π 3 := fun h => by have := hbij.1 h; cases this
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals
    first
    | (exfalso; simp_all; done)
    | (have hπ : π = ![π 0, π 1, π 2, π 3] := funext fun x => by fin_cases x <;> rfl
       rw [hπ, h0, h1, h2, h3]; decide)

/- ### Action of `g6` (`false`) and `g7` (`true`) on matchings -/

private lemma act_rowMatch_fixed (u : Bool) (π idx : Fin 4 → Fin 4)
    (hstep : ∀ j : Fin 4,
      ({gridPt 0 (idx j), gridPt 1 (π (idx j))} : Finset P).map (actP u).toEmbedding =
      {gridPt 0 j, gridPt 1 (π j)})
    (F : Finset (Finset (Fin 8 ⊕ ↥C))) (h : HasRowMatch F π) :
    HasRowMatch (actF u F) π := by
  rcases h with ⟨t, htF, h2t, h3t, hc⟩
  refine ⟨t.map (actLine u).toEmbedding, Finset.mem_map.mpr ⟨t, htF, rfl⟩, ?_, ?_, ?_⟩
  · cases u
    · have : Sum.inl (2 : Fin 8) = actLine false (Sum.inl 2) := by simp [actLine, stabG]; decide
      rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 2, h2t, rfl⟩
    · have : Sum.inl (2 : Fin 8) = actLine true (Sum.inl 3) := by simp [actLine, stabG]; decide
      rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 3, h3t, rfl⟩
  · cases u
    · have : Sum.inl (3 : Fin 8) = actLine false (Sum.inl 3) := by simp [actLine, stabG]; decide
      rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 3, h3t, rfl⟩
    · have : Sum.inl (3 : Fin 8) = actLine true (Sum.inl 2) := by simp [actLine, stabG]; decide
      rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 2, h2t, rfl⟩
  · intro j
    rcases hc (idx j) with ⟨c, hct, hceq⟩
    refine ⟨actC u c, Finset.mem_map.mpr ⟨.inr c, hct, rfl⟩, ?_⟩
    dsimp [actC]; rw [hceq]; exact hstep j

private lemma act_colMatch_fixed (u : Bool) (π idx : Fin 4 → Fin 4)
    (hstep : ∀ i : Fin 4,
      ({gridPt (idx i) 0, gridPt (π (idx i)) 1} : Finset P).map (actP u).toEmbedding =
      {gridPt i 0, gridPt (π i) 1})
    (F : Finset (Finset (Fin 8 ⊕ ↥C))) (h : HasColMatch F π) :
    HasColMatch (actF u F) π := by
  rcases h with ⟨t, htF, h6t, h7t, hc⟩
  have hg6 : stabG u 7 = 6 := by cases u <;> decide
  have hg7 : stabG u 6 = 7 := by cases u <;> decide
  refine ⟨t.map (actLine u).toEmbedding, Finset.mem_map.mpr ⟨t, htF, rfl⟩, ?_, ?_, ?_⟩
  · have : Sum.inl (6 : Fin 8) = actLine u (Sum.inl 7) := by simp [actLine, hg6]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 7, h7t, rfl⟩
  · have : Sum.inl (7 : Fin 8) = actLine u (Sum.inl 6) := by simp [actLine, hg7]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 6, h6t, rfl⟩
  · intro i
    rcases hc (idx i) with ⟨c, hct, hceq⟩
    refine ⟨actC u c, Finset.mem_map.mpr ⟨.inr c, hct, rfl⟩, ?_⟩
    dsimp [actC]; rw [hceq]; exact hstep i

private lemma act_row01Match_explicit (u : Bool) (π₁ π₂ idx : Fin 4 → Fin 4)
    (hstep : ∀ j : Fin 4,
      ({gridPt 2 (idx j), gridPt 3 (π₁ (idx j))} : Finset P).map (actP u).toEmbedding =
      {gridPt 2 j, gridPt 3 (π₂ j)})
    (F : Finset (Finset (Fin 8 ⊕ ↥C))) (h : HasRow01Match F π₁) :
    HasRow01Match (actF u F) π₂ := by
  rcases h with ⟨t, htF, h0t, h1t, hc⟩
  have hg0 : stabG u 1 = 0 := by cases u <;> decide
  have hg1 : stabG u 0 = 1 := by cases u <;> decide
  refine ⟨t.map (actLine u).toEmbedding, Finset.mem_map.mpr ⟨t, htF, rfl⟩, ?_, ?_, ?_⟩
  · have : Sum.inl (0 : Fin 8) = actLine u (Sum.inl 1) := by simp [actLine, hg0]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 1, h1t, rfl⟩
  · have : Sum.inl (1 : Fin 8) = actLine u (Sum.inl 0) := by simp [actLine, hg1]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 0, h0t, rfl⟩
  · intro j
    rcases hc (idx j) with ⟨c, hct, hceq⟩
    refine ⟨actC u c, Finset.mem_map.mpr ⟨.inr c, hct, rfl⟩, ?_⟩
    dsimp [actC]; rw [hceq]; exact hstep j

def H1 : Prop :=
  ¬ ∃ (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C))), ValidF b F ∧
    HasRowMatch F p2031 ∧ HasColMatch F p2031 ∧
    HasRow01In F [d1032, d1230, d1302, d2031, d2301, d2310, d3012, d3210]

def H2 : Prop :=
  ¬ ∃ (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C))), ValidF b F ∧
    HasRowMatch F p2031 ∧ HasColMatch F p2301 ∧
    HasRow01In F [d1032, d1230, d1302, d2031, d2301, d2310, d3012, d3210]

def H3 : Prop :=
  ¬ ∃ (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C))), ValidF b F ∧
    HasRowMatch F p2031 ∧ HasColMatch F p2310 ∧
    HasRow01In F [d1032, d1230, d1302, d2301, d2310, d3201, d3210]

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3
  rintro ⟨b, F, hV, hRm, hCm⟩
  rcases exists_row01_derangement b F hV with ⟨π, hbij, hne, h01m⟩
  have hmem := derang_mem_all π hbij hne
  simp only [allDerangs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hCm with hC1 | hC2 | hC3
  · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1 ⟨b, F, hV, hRm, hC1, ⟨d1032, by simp, h01m⟩⟩
    · exact h1 ⟨b, F, hV, hRm, hC1, ⟨d1230, by simp, h01m⟩⟩
    · exact h1 ⟨b, F, hV, hRm, hC1, ⟨d1302, by simp, h01m⟩⟩
    · exact h1 ⟨b, F, hV, hRm, hC1, ⟨d2031, by simp, h01m⟩⟩
    · exact h1 ⟨b, F, hV, hRm, hC1, ⟨d2301, by simp, h01m⟩⟩
    · exact h1 ⟨b, F, hV, hRm, hC1, ⟨d2310, by simp, h01m⟩⟩
    · exact h1 ⟨b, F, hV, hRm, hC1, ⟨d3012, by simp, h01m⟩⟩
    · exact h1 ⟨b, actF true F, actF_valid true b F hV,
        act_rowMatch_fixed true p2031 ![3, 1, 2, 0] (fun j => by fin_cases j <;> decide) F hRm,
        act_colMatch_fixed true p2031 ![3, 1, 2, 0] (fun i => by fin_cases i <;> decide) F hC1,
        ⟨d2310, by simp, act_row01Match_explicit true d3201 d2310 ![3, 2, 0, 1]
          (fun j => by fin_cases j <;> decide) F h01m⟩⟩
    · exact h1 ⟨b, F, hV, hRm, hC1, ⟨d3210, by simp, h01m⟩⟩
  · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2 ⟨b, F, hV, hRm, hC2, ⟨d1032, by simp, h01m⟩⟩
    · exact h2 ⟨b, F, hV, hRm, hC2, ⟨d1230, by simp, h01m⟩⟩
    · exact h2 ⟨b, F, hV, hRm, hC2, ⟨d1302, by simp, h01m⟩⟩
    · exact h2 ⟨b, F, hV, hRm, hC2, ⟨d2031, by simp, h01m⟩⟩
    · exact h2 ⟨b, F, hV, hRm, hC2, ⟨d2301, by simp, h01m⟩⟩
    · exact h2 ⟨b, F, hV, hRm, hC2, ⟨d2310, by simp, h01m⟩⟩
    · exact h2 ⟨b, F, hV, hRm, hC2, ⟨d3012, by simp, h01m⟩⟩
    · exact h2 ⟨b, actF true F, actF_valid true b F hV,
        act_rowMatch_fixed true p2031 ![3, 1, 2, 0] (fun j => by fin_cases j <;> decide) F hRm,
        act_colMatch_fixed true p2301 ![3, 2, 1, 0] (fun i => by fin_cases i <;> decide) F hC2,
        ⟨d2310, by simp, act_row01Match_explicit true d3201 d2310 ![3, 2, 0, 1]
          (fun j => by fin_cases j <;> decide) F h01m⟩⟩
    · exact h2 ⟨b, F, hV, hRm, hC2, ⟨d3210, by simp, h01m⟩⟩
  · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3 ⟨b, F, hV, hRm, hC3, ⟨d1032, by simp, h01m⟩⟩
    · exact h3 ⟨b, F, hV, hRm, hC3, ⟨d1230, by simp, h01m⟩⟩
    · exact h3 ⟨b, F, hV, hRm, hC3, ⟨d1302, by simp, h01m⟩⟩
    · exact h3 ⟨b, actF false F, actF_valid false b F hV,
        act_rowMatch_fixed false p2031 ![3, 1, 2, 0] (fun j => by fin_cases j <;> decide) F hRm,
        act_colMatch_fixed false p2310 ![2, 3, 0, 1] (fun i => by fin_cases i <;> decide) F hC3,
        ⟨d1302, by simp, act_row01Match_explicit false d2031 d1302 ![1, 0, 3, 2]
          (fun j => by fin_cases j <;> decide) F h01m⟩⟩
    · exact h3 ⟨b, F, hV, hRm, hC3, ⟨d2301, by simp, h01m⟩⟩
    · exact h3 ⟨b, F, hV, hRm, hC3, ⟨d2310, by simp, h01m⟩⟩
    · exact h3 ⟨b, actF false F, actF_valid false b F hV,
        act_rowMatch_fixed false p2031 ![3, 1, 2, 0] (fun j => by fin_cases j <;> decide) F hRm,
        act_colMatch_fixed false p2310 ![2, 3, 0, 1] (fun i => by fin_cases i <;> decide) F hC3,
        ⟨d1230, by simp, act_row01Match_explicit false d3012 d1230 ![1, 0, 3, 2]
          (fun j => by fin_cases j <;> decide) F h01m⟩⟩
    · exact h3 ⟨b, F, hV, hRm, hC3, ⟨d3201, by simp, h01m⟩⟩
    · exact h3 ⟨b, F, hV, hRm, hC3, ⟨d3210, by simp, h01m⟩⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
