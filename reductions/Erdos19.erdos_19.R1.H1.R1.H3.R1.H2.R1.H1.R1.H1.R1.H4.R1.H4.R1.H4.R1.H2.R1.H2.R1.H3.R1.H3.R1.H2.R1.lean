import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-! Merge the singleton color with the four-set when they are disjoint.
If every point has enough large-block incidence, the remaining pair degrees
are already low enough for the star bound. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

open Finset
open scoped Classical

private theorem pair_budget (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4) (v : Fin 13) :
    (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
      2 * ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card +
      (if v ∈ b then 1 else 0) ≤ 12 := by
  let Q := L.filter fun a => a.card = 2 ∧ v ∈ a
  let S := (L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a
  let U := Q ∪ S
  have hQ (a : Finset (Fin 13)) (ha : a ∈ Q) := mem_filter.mp ha
  have hS (a : Finset (Fin 13)) (ha : a ∈ S) : a ∈ L ∧ 3 ≤ a.card ∧ v ∈ a :=
    ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp (mem_filter.mp ha).1).2,
      (mem_filter.mp ha).2⟩
  have hU (a : Finset (Fin 13)) (ha : a ∈ U) : a ∈ L ∧ v ∈ a := by
    rcases mem_union.mp ha with ha | ha
    · exact ⟨(hQ a ha).1, (hQ a ha).2.2⟩
    · exact ⟨(hS a ha).1, (hS a ha).2.2⟩
  have hpw : (U : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.erase v) := by
    intro a ha e he hne
    refine disjoint_left.mpr fun x hx hy => ?_
    have hsub : ({v, x} : Finset (Fin 13)) ⊆ a ∩ e :=
      insert_subset (mem_inter.mpr ⟨(hU a ha).2, (hU e he).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx).2, (mem_erase.mp hy).2⟩))
    have hc := (card_le_card hsub).trans (hlin a (hU a ha).1 e (hU e he).1 hne)
    rw [card_pair (mem_erase.mp hx).1.symm] at hc
    omega
  have hsub : U.biUnion (fun a => a.erase v) ⊆ univ.erase v := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, mem_univ x⟩
  have hle := card_le_card hsub
  rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hle
  have hdisj : Disjoint Q S := disjoint_left.mpr fun a ha hsa => by
    have := (hQ a ha).2.1
    have := (hS a hsa).2.1
    omega
  have hQsum : (∑ a ∈ Q, (a.erase v).card) = Q.card := by
    have h : ∀ a ∈ Q, (a.erase v).card = 1 := by
      intro a ha
      rw [card_erase_of_mem (hQ a ha).2.2, (hQ a ha).2.1]
    simp [sum_congr rfl h]
  have hSlo (a : Finset (Fin 13)) (ha : a ∈ S) : 2 ≤ (a.erase v).card := by
    rw [card_erase_of_mem (hS a ha).2.2]
    have := (hS a ha).2.1
    omega
  have hSsum : 2 * S.card + (if v ∈ b then 1 else 0) ≤ ∑ a ∈ S, (a.erase v).card := by
    by_cases hv : v ∈ b
    · have hbS : b ∈ S := mem_filter.mpr ⟨mem_filter.mpr ⟨hb, by omega⟩, hv⟩
      have hrest := sum_le_sum (s := S.erase b) (f := fun _ => 2) (g := fun a => (a.erase v).card)
        (fun a ha => hSlo a (mem_erase.mp ha).2)
      rw [sum_const, smul_eq_mul, card_erase_of_mem hbS] at hrest
      rw [if_pos hv, ← sum_erase_add _ _ hbS, card_erase_of_mem hv, hb4]
      have := card_pos.mpr ⟨b, hbS⟩
      omega
    · have hfull := sum_le_sum (s := S) (f := fun _ => 2) (g := fun a => (a.erase v).card) hSlo
      rw [sum_const, smul_eq_mul, mul_comm] at hfull
      simpa only [if_neg hv, add_zero] using hfull
  dsimp only [U] at hle
  rw [sum_union hdisj, hQsum] at hle
  change Q.card + 2 * S.card + (if v ∈ b then 1 else 0) ≤ 12
  omega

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
  ¬ Disjoint b₁ t.1 → False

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
  Disjoint b₁ t.1 → (∃ v, d v < if v ∈ b₁ then 2 else 3) → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hL3 _ _ hW12 b hb hb4 hb3 _ hd hbal
  obtain ⟨c, hc, hsz⟩ := hbal
  have h5 : (univ.filter fun A : ↑(L3.erase b) => c A = 5).card = 1 := by
    rw [hsz 5]
    decide
  obtain ⟨t, ht⟩ := card_eq_one.mp h5
  have htmem : t ∈ univ.filter (fun A : ↑(L3.erase b) => c A = 5) :=
    ht.symm ▸ mem_singleton_self t
  have ht5 : c t = 5 := (mem_filter.mp htmem).2
  have huniq (A : ↑(L3.erase b)) (ha : c A = 5) : A = t :=
    mem_singleton.mp (ht ▸ mem_filter.mpr ⟨mem_univ A, ha⟩)
  by_cases hdis : Disjoint b t.1
  · by_cases hlow : ∃ v, (L3.filter fun a => v ∈ a).card < if v ∈ b then 2 else 3
    · exact h2 L hsize hlin hcov hMcore hL3 hW12 b hb hb4 hb3 hd c hc hsz t ht5 hdis hlow
    have hbound (v : Fin 13) :
        (if v ∈ b then 2 else 3) ≤ (L3.filter fun a => v ∈ a).card :=
      Nat.le_of_not_gt (fun h => hlow ⟨v, h⟩)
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
    have hempty : (univ : Finset (Fin 6)).biUnion
        (fun _ => (∅ : Finset (Finset (Fin 13)))) = ∅ := by
      ext a
      simp
    apply E19H3Bal6Engine.close_of_k6_star_precover L hlin b hb hb4 hMcore col hproper
      (fun _ => ∅) (by simp) (by simp) (0 : Fin 13)
    · intro v
      have hp := pair_budget L hlin b hb hb4 v
      change (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
        2 * (L3.filter fun a => v ∈ a).card + (if v ∈ b then 1 else 0) ≤ 12 at hp
      have hv := hbound v
      by_cases hvb : v ∈ b
      · rw [if_pos hvb] at hp hv
        simp only [hempty, sdiff_empty]
        omega
      · rw [if_neg hvb] at hp hv
        simp only [hempty, sdiff_empty]
        omega
    · intro v hv
      have hvb : v ∉ b := fun h => hv (mem_insert_of_mem h)
      have hp := pair_budget L hlin b hb hb4 v
      change (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
        2 * (L3.filter fun a => v ∈ a).card + (if v ∈ b then 1 else 0) ≤ 12 at hp
      have hv' := hbound v
      rw [if_neg hvb] at hp hv'
      simp only [hempty, sdiff_empty]
      omega
  · exact h1 L hsize hlin hcov hMcore hL3 hW12 b hb hb4 hb3 hd c hc hsz t ht5 hdis

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
