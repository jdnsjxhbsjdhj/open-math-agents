import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1` (`n = 13`, `3hit4` triangle pair)

Splits `P.H2.R1.H2.R1.H2.R1.H4` (`b_1(5)`, `b_2(4)` hitting `b_1`, `t_1, t_2` hitting `b_2 \ b_1` at distinct vertices and intersecting outside `b_2`, `|b_1 ∪ b_2 ∪ t_1 ∪ t_2| = 11`) by whether any 3-block contains the outside pair `R = univ \ (b_1 ∪ b_2 ∪ t_1' ∪ t_2')`:
- `H1`: for every such pair `(t_1', t_2')`, no 3-block contains `univ \ (b_1 ∪ b_2 ∪ t_1' ∪ t_2')`;
- `H2`: exists `(t_1', t_2', b_4)` with `b_4` containing `R` and hitting `b_1 ∩ b_2` (`+{0,11,12}`);
- `H3`: exists `(t_1', t_2', b_4)` with `b_4` containing `R` and hitting `b_1 \ b_2` (`+{1,11,12}`);
- `H4`: exists `(t_1', t_2', b_4)` with `b_4` containing `R`, disjoint from `b_1`, and hitting `b_2 \ b_1`.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1

open Finset
open scoped Classical

/-- H1: no 3-block contains `univ \ (b_1 ∪ b_2 ∪ t_1' ∪ t_2')` for any valid pair `(t_1', t_2')`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ t₁ ≠ t₂ ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧
    Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧
    (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.card = 3 → c₂.card = 3 → c₁ ≠ c₂ →
      Disjoint c₁ b₁ → (c₁ ∩ b₂).Nonempty → Disjoint c₂ b₁ → (c₂ ∩ b₂).Nonempty →
      (c₁ ∩ c₂).Nonempty → Disjoint (c₁ ∩ c₂) b₂ →
      ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ b₂ ∪ c₁ ∪ c₂) ⊆ b)) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `3hit4` triangle pair plus `b_4` hitting `b_1 ∩ b_2`, disjoint from `t_1, t_2` (`+{0,11,12}`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ b₄.card = 3 ∧ t₁ ≠ t₂ ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧
    Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧
    ((b₁ ∩ b₂) ∩ b₄).Nonempty ∧ Disjoint b₄ t₁ ∧ Disjoint b₄ t₂ ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `3hit4` triangle pair plus `b_4` hitting `b_1`, disjoint from `b_2, t_1, t_2` (`+{1,11,12}`). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ b₄.card = 3 ∧ t₁ ≠ t₂ ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧
    Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧
    (b₄ ∩ b₁).Nonempty ∧ Disjoint b₄ b₂ ∧ Disjoint b₄ t₁ ∧ Disjoint b₄ t₂ ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `3hit4` triangle pair plus `b_4` disjoint from `b_1`, hitting `b_2`, containing `univ \ (b_1 ∪ b_2 ∪ t_1 ∪ t_2)`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ b₄.card = 3 ∧
    t₁ ≠ t₂ ∧ b₄ ≠ t₁ ∧ b₄ ≠ t₂ ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧
    Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧
    Disjoint b₄ b₁ ∧ (b₄ ∩ b₂).Nonempty ∧ univ \ (b₁ ∪ b₂ ∪ t₁ ∪ t₂) ⊆ b₄ ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hge7 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, hb₁5, hb₂4, ht₁3, ht₂3, h12ne, hb12,
    hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hall_hit2, hother3⟩ := hspec
  by_cases hex : ∃ c₁ ∈ L, ∃ c₂ ∈ L, ∃ b₄ ∈ L, c₁.card = 3 ∧ c₂.card = 3 ∧ b₄.card = 3 ∧ c₁ ≠ c₂ ∧
      Disjoint c₁ b₁ ∧ (c₁ ∩ b₂).Nonempty ∧ Disjoint c₂ b₁ ∧ (c₂ ∩ b₂).Nonempty ∧
      (c₁ ∩ c₂).Nonempty ∧ Disjoint (c₁ ∩ c₂) b₂ ∧ univ \ (b₁ ∪ b₂ ∪ c₁ ∪ c₂) ⊆ b₄
  · obtain ⟨c₁, hc₁L, c₂, hc₂L, b₄, hb₄L, hc₁3, hc₂3, hb₄3, hc12ne,
      hdc1, hc1_2, hdc2, hc2_2, hc12, hdc12_2, hRb₄⟩ := hex
    let U := b₁ ∪ b₂ ∪ c₁ ∪ c₂
    let R := univ \ U
    have h12_card : (b₁ ∩ b₂).card = 1 := by
      have hpos := card_pos.mpr hb12
      have hle := hlin b₁ hb₁L b₂ hb₂L (fun h => by rw [h] at hb₁5; omega)
      omega
    have h12u : (b₁ ∪ b₂).card = 8 := by have := card_union_add_card_inter b₁ b₂; omega
    have hc1_12 : ((b₁ ∪ b₂) ∩ c₁).card = 1 := by
      have heq : (b₁ ∪ b₂) ∩ c₁ = b₂ ∩ c₁ := by
        ext x; simp only [mem_inter, mem_union]
        exact ⟨by rintro ⟨h1 | h2, hc⟩; exact (disjoint_left.mp hdc1 hc h1).elim; exact ⟨h2, hc⟩,
               fun ⟨h2, hc⟩ => ⟨Or.inr h2, hc⟩⟩
      rw [heq]
      have hpos := card_pos.mpr hc1_2; rw [inter_comm] at hpos
      have hle := hlin b₂ hb₂L c₁ hc₁L (fun h => by rw [h] at hb₂4; omega)
      omega
    have h12c1 : (b₁ ∪ b₂ ∪ c₁).card = 10 := by
      have := card_union_add_card_inter (b₁ ∪ b₂) c₁; omega
    have hc2_u : ((b₁ ∪ b₂ ∪ c₁) ∩ c₂).card = 2 := by
      have heq : (b₁ ∪ b₂ ∪ c₁) ∩ c₂ = (b₂ ∩ c₂) ∪ (c₁ ∩ c₂) := by
        ext x; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨(h1 | h2) | h3, hc⟩
          · exact (disjoint_left.mp hdc2 hc h1).elim
          · exact Or.inl ⟨h2, hc⟩
          · exact Or.inr ⟨h3, hc⟩
        · rintro (⟨h2, hc⟩ | ⟨h3, hc⟩)
          · exact ⟨Or.inl (Or.inr h2), hc⟩
          · exact ⟨Or.inr h3, hc⟩
      have hd : Disjoint (b₂ ∩ c₂) (c₁ ∩ c₂) := disjoint_left.mpr fun x h1 h2 =>
        disjoint_left.mp hdc12_2 h2 (mem_inter.mp h1).1
      have h_b2c2 : (b₂ ∩ c₂).card = 1 := by
        have hpos := card_pos.mpr hc2_2; rw [inter_comm] at hpos
        have hle := hlin b₂ hb₂L c₂ hc₂L (fun h => by rw [h] at hb₂4; omega)
        omega
      have h_c1c2 : (c₁ ∩ c₂).card = 1 := by
        have hpos := card_pos.mpr hc12
        have hle := hlin c₁ hc₁L c₂ hc₂L hc12ne
        omega
      rw [heq, card_union_of_disjoint hd, h_b2c2, h_c1c2]
    have hU_card : U.card = 11 := by
      dsimp only [U]; have := card_union_add_card_inter (b₁ ∪ b₂ ∪ c₁) c₂; omega
    have hR_card : R.card = 2 := by
      rw [show R = univ \ U from rfl, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
    have hcard_sdiff : (b₄ \ R).card = 1 := by rw [card_sdiff_of_subset hRb₄, hb₄3, hR_card]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hcard_sdiff
    have hw_mem : w ∈ b₄ \ R := hw_eq ▸ mem_singleton_self w
    have hw_b4 : w ∈ b₄ := (mem_sdiff.mp hw_mem).1
    have hw_notR : w ∉ R := (mem_sdiff.mp hw_mem).2
    have hw_U : w ∈ U := by by_contra hnotU; exact hw_notR (mem_sdiff.mpr ⟨mem_univ w, hnotU⟩)
    have hdisj_of_not : ∀ S : Finset (Fin 13), S ⊆ U → w ∉ S → Disjoint b₄ S := by
      intro S hSU hwS
      refine disjoint_left.mpr fun x hxb4 hxS => ?_
      have hx_notR : x ∉ R := fun hxR => (mem_sdiff.mp hxR).2 (hSU hxS)
      have hx_eq : x = w := mem_singleton.mp (hw_eq ▸ mem_sdiff.mpr ⟨hxb4, hx_notR⟩)
      exact hwS (hx_eq ▸ hxS)
    have hb1U : b₁ ⊆ U := subset_union_left.trans (subset_union_left.trans subset_union_left)
    have hb2U : b₂ ⊆ U := subset_union_right.trans (subset_union_left.trans subset_union_left)
    have hc1U : c₁ ⊆ U := subset_union_right.trans subset_union_left
    have hc2U : c₂ ⊆ U := subset_union_right
    by_cases hw1 : w ∈ b₁
    · by_cases hw2 : w ∈ b₂
      · exact h2 L hsize hlin hcov hge7 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, c₁, hc₁L, c₂, hc₂L, b₄, hb₄L, hb₁5, hb₂4, hc₁3, hc₂3, hb₄3, hc12ne,
           hb12, hdc1, hc1_2, hdc2, hc2_2, hc12, hdc12_2,
           ⟨w, mem_inter.mpr ⟨mem_inter.mpr ⟨hw1, hw2⟩, hw_b4⟩⟩,
           hdisj_of_not c₁ hc1U (fun h => disjoint_left.mp hdc1 h hw1),
           hdisj_of_not c₂ hc2U (fun h => disjoint_left.mp hdc2 h hw1), hall_hit2, hother3⟩
      · exact h3 L hsize hlin hcov hge7 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, c₁, hc₁L, c₂, hc₂L, b₄, hb₄L, hb₁5, hb₂4, hc₁3, hc₂3, hb₄3, hc12ne,
           hb12, hdc1, hc1_2, hdc2, hc2_2, hc12, hdc12_2,
           ⟨w, mem_inter.mpr ⟨hw_b4, hw1⟩⟩,
           hdisj_of_not b₂ hb2U hw2,
           hdisj_of_not c₁ hc1U (fun h => disjoint_left.mp hdc1 h hw1),
           hdisj_of_not c₂ hc2U (fun h => disjoint_left.mp hdc2 h hw1), hall_hit2, hother3⟩
    · have hd41 : Disjoint b₄ b₁ := hdisj_of_not b₁ hb1U hw1
      have h4hit2 : (b₄ ∩ b₂).Nonempty := hall_hit2 b₄ hb₄L hb₄3 hd41
      have hne41 : b₄ ≠ c₁ := fun h => by
        obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < R.card)
        exact (mem_sdiff.mp hr).2 (hc1U (h ▸ hRb₄ hr))
      have hne42 : b₄ ≠ c₂ := fun h => by
        obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < R.card)
        exact (mem_sdiff.mp hr).2 (hc2U (h ▸ hRb₄ hr))
      exact h4 L hsize hlin hcov hge7 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, c₁, hc₁L, c₂, hc₂L, b₄, hb₄L, hb₁5, hb₂4, hc₁3, hc₂3, hb₄3,
         hc12ne, hne41, hne42, hb12, hdc1, hc1_2, hdc2, hc2_2, hc12, hdc12_2,
         hd41, h4hit2, hRb₄, hall_hit2, hother3⟩
  · have hno : ∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.card = 3 → c₂.card = 3 → c₁ ≠ c₂ →
        Disjoint c₁ b₁ → (c₁ ∩ b₂).Nonempty → Disjoint c₂ b₁ → (c₂ ∩ b₂).Nonempty →
        (c₁ ∩ c₂).Nonempty → Disjoint (c₁ ∩ c₂) b₂ →
        ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ b₂ ∪ c₁ ∪ c₂) ⊆ b) :=
      fun c₁ hc₁ c₂ hc₂ hc₁3 hc₂3 hne hd1 h12 hd2 h22 hc12 hd12 b hb hb3 hsub =>
        hex ⟨c₁, hc₁, c₂, hc₂, b, hb, hc₁3, hc₂3, hb3, hne, hd1, h12, hd2, h22, hc12, hd12, hsub⟩
    exact h1 L hsize hlin hcov hge7 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, hb₁5, hb₂4, ht₁3, ht₂3, h12ne,
       hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hall_hit2, hno, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1
