import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1` (`n = 13`, `1x5 + exact 1x4-hit + 3disjU`)

Splits `P.H2.R1.H2.R1.H1` (`b_1(5)`, `b_2(4)` hitting `b_1`, `t(3)` disjoint from `b_1 ∪ b_2`, `|b_1 ∪ b_2 ∪ t| = 11`) by whether any 3-block contains the outside pair `R = univ \ (b_1 ∪ b_2 ∪ t')`:
- `H1`: for every 3-block `t'` disjoint from `b_1 ∪ b_2`, no 3-block contains `univ \ (b_1 ∪ b_2 ∪ t')`;
- `H2`: exists `t'` and a 3-block `b_4` containing `R` and hitting `b_1 ∩ b_2`;
- `H3`: exists `t'` and a 3-block `b_4` containing `R` and hitting `b_1 \ b_2`;
- `H4`: exists `t'` and a 3-block `b_4 ≠ t'` containing `R` and disjoint from `b_1`.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- H1: no 3-block contains `univ \ (b_1 ∪ b_2 ∪ t')` for any `t'` disjoint from `b_1 ∪ b_2`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ Disjoint t b₂ ∧
    (∀ t' ∈ L, t'.card = 3 → Disjoint t' b₁ → Disjoint t' b₂ →
      ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ b₂ ∪ t') ⊆ b)) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `3disjU` plus a 3-block `b_4` hitting `b_1 ∩ b_2` and avoiding `t` (`+{0,11,12}`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ b₄.card = 3 ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ Disjoint t b₂ ∧
    ((b₁ ∩ b₂) ∩ b₄).Nonempty ∧ Disjoint b₄ t ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `3disjU` plus a 3-block `b_4` hitting `b_1`, disjoint from `b_2` and `t` (`+{1,11,12}`). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ b₄.card = 3 ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ Disjoint t b₂ ∧
    (b₄ ∩ b₁).Nonempty ∧ Disjoint b₄ b₂ ∧ Disjoint b₄ t ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `3disjU` plus a 3-block `b_4 ≠ t` disjoint from `b_1` and containing `univ \ (b_1 ∪ b_2 ∪ t)`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ b₄.card = 3 ∧ b₄ ≠ t ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ Disjoint t b₂ ∧
    Disjoint b₄ b₁ ∧ univ \ (b₁ ∪ b₂ ∪ t) ⊆ b₄ ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hge7 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t, htL, hb₁5, hb₂4, ht3, hb12, hdt1, hdt2, hother3⟩ := hspec
  by_cases hex : ∃ t' ∈ L, ∃ b₄ ∈ L, t'.card = 3 ∧ b₄.card = 3 ∧
      Disjoint t' b₁ ∧ Disjoint t' b₂ ∧ univ \ (b₁ ∪ b₂ ∪ t') ⊆ b₄
  · obtain ⟨t', ht'L, b₄, hb₄L, ht'3, hb₄3, hdt'1, hdt'2, hRb₄⟩ := hex
    let U := b₁ ∪ b₂ ∪ t'
    let R := univ \ U
    have h12_card : (b₁ ∩ b₂).card = 1 := by
      have hpos := card_pos.mpr hb12
      have hle := hlin b₁ hb₁L b₂ hb₂L (fun h => by rw [h] at hb₁5; omega)
      omega
    have hU_card : U.card = 11 := by
      have h12u : (b₁ ∪ b₂).card = 8 := by
        have := card_union_add_card_inter b₁ b₂; omega
      have hd : Disjoint (b₁ ∪ b₂) t' := disjoint_union_left.mpr ⟨hdt'1.symm, hdt'2.symm⟩
      rw [show U = (b₁ ∪ b₂) ∪ t' from rfl, card_union_of_disjoint hd, h12u, ht'3]
    have hR_card : R.card = 2 := by
      rw [show R = univ \ U from rfl, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
    have hcard_sdiff : (b₄ \ R).card = 1 := by
      rw [card_sdiff_of_subset hRb₄, hb₄3, hR_card]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hcard_sdiff
    have hw_mem : w ∈ b₄ \ R := hw_eq ▸ mem_singleton_self w
    have hw_b4 : w ∈ b₄ := (mem_sdiff.mp hw_mem).1
    have hw_notR : w ∉ R := (mem_sdiff.mp hw_mem).2
    have hw_U : w ∈ U := by
      by_contra hnotU; exact hw_notR (mem_sdiff.mpr ⟨mem_univ w, hnotU⟩)
    have hdisj_of_not : ∀ S : Finset (Fin 13), S ⊆ U → w ∉ S → Disjoint b₄ S := by
      intro S hSU hwS
      refine disjoint_left.mpr fun x hxb4 hxS => ?_
      have hx_notR : x ∉ R := fun hxR => (mem_sdiff.mp hxR).2 (hSU hxS)
      have hx_eq : x = w := mem_singleton.mp (hw_eq ▸ mem_sdiff.mpr ⟨hxb4, hx_notR⟩)
      exact hwS (hx_eq ▸ hxS)
    have hb1U : b₁ ⊆ U := subset_union_left.trans subset_union_left
    have hb2U : b₂ ⊆ U := subset_union_right.trans subset_union_left
    have ht'U : t' ⊆ U := subset_union_right
    by_cases hw1 : w ∈ b₁
    · by_cases hw2 : w ∈ b₂
      · exact h2 L hsize hlin hcov hge7 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, t', ht'L, b₄, hb₄L, hb₁5, hb₂4, ht'3, hb₄3,
           hb12, hdt'1, hdt'2, ⟨w, mem_inter.mpr ⟨mem_inter.mpr ⟨hw1, hw2⟩, hw_b4⟩⟩,
           hdisj_of_not t' ht'U (fun h => disjoint_left.mp hdt'1 h hw1), hother3⟩
      · exact h3 L hsize hlin hcov hge7 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, t', ht'L, b₄, hb₄L, hb₁5, hb₂4, ht'3, hb₄3,
           hb12, hdt'1, hdt'2, ⟨w, mem_inter.mpr ⟨hw_b4, hw1⟩⟩,
           hdisj_of_not b₂ hb2U hw2,
           hdisj_of_not t' ht'U (fun h => disjoint_left.mp hdt'1 h hw1), hother3⟩
    · have hne4t' : b₄ ≠ t' := fun h => by
        obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < R.card)
        exact (mem_sdiff.mp hr).2 (ht'U (h ▸ hRb₄ hr))
      exact h4 L hsize hlin hcov hge7 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, t', ht'L, b₄, hb₄L, hb₁5, hb₂4, ht'3, hb₄3, hne4t',
         hb12, hdt'1, hdt'2, hdisj_of_not b₁ hb1U hw1, hRb₄, hother3⟩
  · have hno : ∀ t' ∈ L, t'.card = 3 → Disjoint t' b₁ → Disjoint t' b₂ →
        ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ b₂ ∪ t') ⊆ b) :=
      fun t' ht' ht'3 hd1 hd2 b hb hb3 hsub => hex ⟨t', ht', b, hb, ht'3, hb3, hd1, hd2, hsub⟩
    exact h1 L hsize hlin hcov hge7 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, t, htL, hb₁5, hb₂4, ht3, hb12, hdt1, hdt2, hno, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
