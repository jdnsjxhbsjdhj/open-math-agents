import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! A six-color precover when the four-set is disjoint from the singleton and the only low-degree outside point is isolated. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof

namespace E19TwelveIsolated

set_option maxHeartbeats 1000000 in
theorem close_isolated (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun a => 3 ≤ a.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun a' => (a ∩ a').Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c : ↑(L.filter fun a => 3 ≤ a.card) → Fin 6)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc5 : ∀ A, A.1 = b → c A = 5)
    (hcap : ∀ i : Fin 6, i.val < 5 →
      ((univ.filter fun A : ↑(L.filter fun a => 3 ≤ a.card) => c A = i).biUnion (·.1)).card ≤ 6)
    (s : Fin 13) (hsb : s ∉ b)
    (hs0 : ((L.filter fun a => 3 ≤ a.card).filter fun a => s ∈ a).card = 0)
    (hout : ∀ v : Fin 13, v ∉ b → v ≠ s →
      3 ≤ ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card) : False := by
  let L3 := L.filter fun a => 3 ≤ a.card
  let d (v : Fin 13) := (L3.filter fun a => v ∈ a).card
  let S (i : Fin 6) := (univ.filter fun A : ↑L3 => c A = i).biUnion (·.1)
  let G := b.filter fun v => d v = 1
  let B : ↑L3 := ⟨b, mem_filter.mpr ⟨hb, by omega⟩⟩
  have hG : G.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (le_of_eq hb4)
  let f : ↑G ≃ Fin G.card := Fintype.equivFinOfCardEq (Fintype.card_coe G)
  let cols (i : Fin 5) : Fin 6 := i.castSucc
  let F (i : Fin 5) := univ.filter fun v : ↑G => (f v).val = i.val ∨ (f v).val + 1 = i.val
  let U (i : Fin 5) : Finset (Fin 13) := (F i).image Subtype.val
  let A (i : Fin 5) : Finset (Fin 13) := insert s (U i)
  let need (v : Fin 13) := if v = s then 5 else if v ∈ G then 2 else 0
  have hsU (i : Fin 5) : s ∉ U i := by
    intro h
    obtain ⟨u, _, hu⟩ := mem_image.mp h
    exact hsb (hu ▸ (mem_filter.mp u.2).1)
  have hA_free (i : Fin 5) (v : Fin 13) (hv : v ∈ A i) : v ∉ S (cols i) := by
    rcases mem_insert.mp hv with rfl | hv
    · intro h
      obtain ⟨X, _, hvX⟩ := mem_biUnion.mp h
      have hp : 0 < d v := card_pos.mpr ⟨X.1, mem_filter.mpr ⟨X.2, hvX⟩⟩
      change d v = 0 at hs0
      omega
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    intro h
    obtain ⟨X, hX, hvX⟩ := mem_biUnion.mp h
    have hvb := (mem_filter.mp u.2).1
    have hdv : d u.1 = 1 := (mem_filter.mp u.2).2
    have hXb : X.1 ≠ b := by
      intro he
      have hj := congrArg Fin.val ((hc5 X he).symm.trans (mem_filter.mp hX).2)
      change 5 = i.val at hj
      have := i.isLt
      omega
    have hsub : ({b, X.1} : Finset (Finset (Fin 13))) ⊆ L3.filter (fun a => u.1 ∈ a) :=
      insert_subset (mem_filter.mpr ⟨B.2, hvb⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨X.2, hvX⟩))
    have hh := card_le_card hsub
    rw [card_pair hXb.symm] at hh
    change 2 ≤ d u.1 at hh
    omega
  have hneed (v : Fin 13) : need v ≤ (univ.filter fun i : Fin 5 => v ∈ A i).card := by
    by_cases hvs : v = s
    · subst v
      have hf : (univ.filter fun i : Fin 5 => s ∈ A i) = univ :=
        filter_true_of_mem fun _ _ => mem_insert_self _ _
      simp [need, hf]
    by_cases hv : v ∈ G
    · let u : ↑G := ⟨v, hv⟩
      have hu : (f u).val < 4 := (f u).isLt.trans_le hG
      let i : Fin 5 := ⟨(f u).val, by omega⟩
      let j : Fin 5 := ⟨(f u).val + 1, by omega⟩
      have hmemI : v ∈ A i := mem_insert_of_mem (mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩, rfl⟩)
      have hmemJ : v ∈ A j := mem_insert_of_mem (mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩, rfl⟩)
      have hsub : ({i,j} : Finset (Fin 5)) ⊆ univ.filter fun t : Fin 5 => v ∈ A t :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hmemI⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hmemJ⟩))
      have h := card_le_card hsub
      have hne : i ≠ j := by
        intro he
        have hh := congrArg (Fin.val : Fin 5 → ℕ) he
        change (f u).val = (f u).val + 1 at hh
        omega
      simpa only [need, if_neg hvs, if_pos hv, card_pair hne] using h
    · simp [need, hvs, hv]
  have hU_card (i : Fin 5) : (U i).card ≤ 2 := by
    let X := univ.filter fun v : ↑G => (f v).val = i.val
    let Y := univ.filter fun v : ↑G => (f v).val + 1 = i.val
    have hX : X.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact f.injective (Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    have hY : Y.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      apply f.injective
      apply Fin.ext
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      omega
    have hsub : F i ⊆ X ∪ Y := by
      intro v hv
      rcases (mem_filter.mp hv).2 with h | h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact ((card_image_le.trans (card_le_card hsub)).trans (card_union_le X Y)).trans (Nat.add_le_add hX hY)
  have hU_last (i : Fin 5) (hi : i.val = 4) : (U i).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    have hu' := (mem_filter.mp hu).2
    have hw' := (mem_filter.mp hw).2
    have hu4 : (f u).val < 4 := (f u).isLt.trans_le hG
    have hw4 : (f w).val < 4 := (f w).isLt.trans_le hG
    have he : (f u).val = (f w).val := by omega
    exact congrArg Subtype.val (f.injective (Fin.ext he))
  let margin (i : Fin 5) (v : Fin 13) := if v = s ∧ i.val ≠ 4 then 3 else 2
  have hm (i : Fin 5) (v : Fin 13) (hv : v ∈ A i) :
      margin i v + (need v - 1 -
        (univ.filter fun j : Fin 5 => i.val < j.val ∧ v ∈ A j).card) +
        (S (cols i)).card + 2 * d v + (if v ∈ b then 1 else 0) ≤ 12 := by
    have hcap' : (S (cols i)).card ≤ 6 := hcap (cols i) i.isLt
    by_cases hvs : v = s
    · subst v
      have hf : (univ.filter fun j : Fin 5 => i.val < j.val ∧ s ∈ A j) =
          univ.filter (fun j : Fin 5 => i < j) := by
        ext j
        simp [A]
      have hcard : (univ.filter fun j : Fin 5 => i.val < j.val ∧ s ∈ A j).card = 4 - i.val := by
        rw [hf]
        fin_cases i <;> decide
      change d s = 0 at hs0
      simp only [margin, need, if_pos rfl, true_and, hs0, if_neg hsb, hcard]
      have hi := i.isLt
      split_ifs <;> omega
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ((mem_insert.mp hv).resolve_left hvs)
    obtain ⟨hvb, hdv⟩ := mem_filter.mp u.2
    have hus : u.val ≠ s := fun h => hsb (h ▸ hvb)
    have hmargin : margin i u.val = 2 := if_neg (fun h => hus h.1)
    simp only [hmargin, need, if_neg hus, if_pos u.2, hdv, if_pos hvb]
    omega
  have hcnt (i : Fin 5) (q : ℕ) : ((A i).filter fun v => margin i v ≤ q).card ≤ q := by
    by_cases hq : 3 ≤ q
    · apply (card_le_card (filter_subset _ _)).trans
      simpa only [A, card_insert_of_notMem (hsU i)] using
        (show (U i).card + 1 ≤ q by have := hU_card i; omega)
    by_cases hq' : 2 ≤ q
    · by_cases hi : i.val = 4
      · apply (card_le_card (filter_subset _ _)).trans
        simpa only [A, card_insert_of_notMem (hsU i)] using
          (show (U i).card + 1 ≤ q by have := hU_last i hi; omega)
      · have hsub : (A i).filter (fun v => margin i v ≤ q) ⊆ U i := by
          intro v hv
          obtain ⟨ha, hm⟩ := mem_filter.mp hv
          rcases mem_insert.mp ha with rfl | h
          · have hs : margin i v = 3 := if_pos ⟨rfl, hi⟩
            omega
          · exact h
        exact (card_le_card hsub).trans ((hU_card i).trans hq')
    · rw [filter_eq_empty_iff.mpr]
      · simp
      · intro v _
        simp only [margin]
        split_ifs <;> omega
  obtain ⟨N, _, hmatch, havoid, _, _, hcover⟩ :=
    build_precover_of_margin_counts L hsize hlin hcov b hb hb4 hb3 S cols
      (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)) need A hA_free hneed margin hm hcnt
  have hcontain (X : ↑L3) : X.1 ⊆ S (c X) := fun v hv =>
    mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_univ _, rfl⟩, hv⟩
  have hrem (v : Fin 13) :
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
        if v ∈ insert s b then 7 else 6 := by
    have hp := hcover v
    have hdegP := deg_eq_12_n4_one L hsize hlin hcov b hb hb4 hb3 v
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d v +
      (if v ∈ b then 1 else 0) = 12 at hdegP
    have hsplit := card_sdiff_add_card_inter
      (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N)
    by_cases hvs : v = s
    · subst v
      change d s = 0 at hs0
      rw [if_neg hsb, hs0] at hdegP
      rw [if_pos (mem_insert_self s b)]
      simp only [need, if_pos rfl] at hp
      omega
    by_cases hvb : v ∈ b
    · rw [if_pos hvb] at hdegP
      rw [if_pos (mem_insert_of_mem hvb)]
      have hpos : 0 < d v := card_pos.mpr ⟨b, mem_filter.mpr ⟨B.2, hvb⟩⟩
      by_cases hdv : d v = 1
      · have hvG : v ∈ G := mem_filter.mpr ⟨hvb, hdv⟩
        simp only [need, if_neg hvs, if_pos hvG] at hp
        omega
      · omega
    · rw [if_neg hvb] at hdegP
      rw [if_neg (fun h => (mem_insert.mp h).elim hvs hvb)]
      have hh : 3 ≤ d v := hout v hvb hvs
      omega
  refine close_of_k6_star_precover L hlin b hb hb4 hMcore c hc N hmatch
    (fun X e he => (havoid (c X) e he).symm.mono_left (hcontain X)) s ?_ ?_
  · intro v
    have h := hrem v
    split_ifs at h <;> omega
  · intro v hv
    simpa only [if_neg hv] using hrem v

end E19TwelveIsolated

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d := fun v => (L3.filter fun b => v ∈ b).card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 12 → 
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  ∀ (c : ↑(L3.erase b₁) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
    (∀ i : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c A = i).card =
      if i.val < 5 then 2 else 1) →
  ∀ t : ↑(L3.erase b₁), c t = 5 →
  Disjoint b₁ t.1 → ∀ (s : Fin 13), s ∉ b₁ → d s = 0 → (∃ v, v ∉ b₁ ∧ d v = 1) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d := fun v => (L3.filter fun b => v ∈ b).card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 12 → 
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  ∀ (c : ↑(L3.erase b₁) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
    (∀ i : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c A = i).card =
      if i.val < 5 then 2 else 1) →
  ∀ t : ↑(L3.erase b₁), c t = 5 →
  Disjoint b₁ t.1 → ∀ (s : Fin 13), s ∉ b₁ → d s = 0 → (∀ v, v ∉ b₁ → d v ≠ 1) → (∃ v, v ∉ b₁ ∧ d v = 2) → False

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 L L3 d hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4
    c hc hsz t ht hdis hzero
  obtain ⟨s, hsb, hs0⟩ := hzero
  by_cases hone : ∃ v, v ∉ b ∧ d v = 1
  · exact h1 L hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4 c hc hsz t ht hdis s hsb hs0 hone
  have hnoOne (v : Fin 13) (hv : v ∉ b) : d v ≠ 1 := fun h => hone ⟨v, hv, h⟩
  by_cases htwo : ∃ v, v ∉ b ∧ d v = 2
  · exact h2 L hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4 c hc hsz t ht hdis s hsb hs0 hnoOne htwo
  let U : Finset (Fin 13) := univ \ L3.biUnion id
  have hU : U.card ≤ 1 := by
    dsimp [U]
    rw [card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ, Fintype.card_fin]
    have h := hW
    omega
  have hz (v : Fin 13) (hv : d v = 0) : v ∈ U := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro h
    obtain ⟨a, ha, hva⟩ := mem_biUnion.mp h
    have hp : 0 < d v := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hva⟩⟩
    omega
  have hout (v : Fin 13) (hvb : v ∉ b) (hvs : v ≠ s) : 3 ≤ d v := by
    have h0 : d v ≠ 0 := fun h => hvs (card_le_one.mp hU v (hz v h) s (hz s hs0))
    have h1' := hnoOne v hvb
    have h2' : d v ≠ 2 := fun h => htwo ⟨v, hvb, h⟩
    omega
  have h5 : (univ.filter fun A : ↑(L3.erase b) => c A = 5).card ≤ 1 := by
    simpa using (hsz 5).le
  have huniq (A : ↑(L3.erase b)) (ha : c A = 5) : A = t :=
    card_le_one.mp h5 A (mem_filter.mpr ⟨mem_univ _, ha⟩) t (mem_filter.mpr ⟨mem_univ _, ht⟩)
  let embed (A : ↑L3) (ha : A.1 ≠ b) : ↑(L3.erase b) := ⟨A.1, mem_erase.mpr ⟨ha, A.2⟩⟩
  let col (A : ↑L3) : Fin 6 := if ha : A.1 = b then 5 else c (embed A ha)
  have hproper (A B : ↑L3) (hne : A ≠ B) (hint : (A.1 ∩ B.1).Nonempty) : col A ≠ col B := by
    intro he
    by_cases ha : A.1 = b
    · have hb' : B.1 ≠ b := fun h => hne (Subtype.ext (ha.trans h.symm))
      have hcB : c (embed B hb') = 5 := by simpa only [col, dif_pos ha, dif_neg hb'] using he.symm
      have heq : B.1 = t.1 := congrArg Subtype.val (huniq _ hcB)
      rw [ha, heq, disjoint_iff_inter_eq_empty.mp hdis] at hint
      exact not_nonempty_empty hint
    · by_cases hb' : B.1 = b
      · have hcA : c (embed A ha) = 5 := by simpa only [col, dif_neg ha, dif_pos hb'] using he
        have heq : A.1 = t.1 := congrArg Subtype.val (huniq _ hcA)
        rw [heq, hb', disjoint_iff_inter_eq_empty.mp hdis.symm] at hint
        exact not_nonempty_empty hint
      · exact hc _ _ (fun heq => hne (Subtype.ext (congrArg (fun X : ↑(L3.erase b) => X.1) heq))) hint
          (by simpa only [col, dif_neg ha, dif_neg hb'] using he)
  have hcol5 (A : ↑L3) (h : A.1 = b) : col A = 5 := by simp [col, h]
  let S (i : Fin 6) := (univ.filter fun A : ↑L3 => col A = i).biUnion (·.1)
  let R (i : Fin 6) := (univ.filter fun A : ↑(L3.erase b) => c A = i).biUnion (·.1)
  have hS (i : Fin 6) (hi : i.val < 5) : S i = R i := by
    ext v
    constructor
    · intro hv
      obtain ⟨A, hA, hv⟩ := mem_biUnion.mp hv
      have he := (mem_filter.mp hA).2
      have hAne : A.1 ≠ b := by
        intro ha
        have hh : 5 = i.val := congrArg Fin.val ((hcol5 A ha).symm.trans he)
        omega
      have hcol : c (embed A hAne) = i := by simpa only [col, dif_neg hAne] using he
      exact mem_biUnion.mpr ⟨embed A hAne, mem_filter.mpr ⟨mem_univ _, hcol⟩, hv⟩
    · intro hv
      obtain ⟨A, hA, hv⟩ := mem_biUnion.mp hv
      obtain ⟨ha, hAL⟩ := mem_erase.mp A.2
      let B : ↑L3 := ⟨A.1, hAL⟩
      have hcol : col B = i := by
        have hh : B.1 ≠ b := ha
        simpa only [col, dif_neg hh] using (mem_filter.mp hA).2
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hcol⟩, hv⟩
  have hcap (i : Fin 6) (hi : i.val < 5) : (S i).card ≤ 6 := by
    rw [hS i hi]
    have hle := card_biUnion_le_card_mul (univ.filter fun A : ↑(L3.erase b) => c A = i)
      (fun A => A.1) 3 (fun A _ => hb3 A.1
        (mem_filter.mp (mem_erase.mp A.2).2).1 (mem_erase.mp A.2).1)
    rw [hsz i, if_pos hi] at hle
    exact hle
  exact E19TwelveIsolated.close_isolated L hsize hlin hcov b hb hb4 hb3 hMcore
    col hproper hcol5 hcap s hsb hs0 hout

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
