import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1` (`n = 13`, `3hit4` triangle pair + `b_4` hitting `b_2 \ b_1`)

Splits `P.H2.R1.H2.R1.H2.R1.H4.R1.H4` (`b_4` disjoint from `b_1`, hitting `b_2`, containing `univ \ (b_1 ∪ b_2 ∪ t_1 ∪ t_2)`) into:
- `H1`: `b_4` hits `b_2 ∩ t_1` (after swapping `t_1, t_2` if needed) and is disjoint from `t_2` (`+{5,11,12}`);
- `H2`: `b_4` hits `b_2 \ (b_1 ∪ t_1 ∪ t_2)` and is disjoint from `t_1, t_2` (`+{7,11,12}`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

open Finset
open scoped Classical

/-- H1: `3hit4` triangle pair plus `b_4 ≠ t_1` hitting `b_2 ∩ t_1` and disjoint from `b_1, t_2` (`+{5,11,12}`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ b₄.card = 3 ∧
    t₁ ≠ t₂ ∧ b₄ ≠ t₁ ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧
    Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧
    Disjoint b₄ b₁ ∧ ((b₂ ∩ t₁) ∩ b₄).Nonempty ∧ Disjoint b₄ t₂ ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `3hit4` triangle pair plus `b_4` hitting `b_2`, disjoint from `b_1, t_1, t_2` (`+{7,11,12}`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ b₄.card = 3 ∧
    t₁ ≠ t₂ ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧
    Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧
    Disjoint b₄ b₁ ∧ (b₄ ∩ b₂).Nonempty ∧ Disjoint b₄ t₁ ∧ Disjoint b₄ t₂ ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 L L3 hsize hlin hcov hge7 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, b₄, hb₄L, hb₁5, hb₂4, ht₁3, ht₂3, hb₄3,
    h12ne, hne41, hne42, hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hd41, h4hit2, hRb₄, hall_hit2, hother3⟩ := hspec
  let U := b₁ ∪ b₂ ∪ t₁ ∪ t₂
  let R := univ \ U
  have h12_card : (b₁ ∩ b₂).card = 1 := by
    have hpos := card_pos.mpr hb12
    have hle := hlin b₁ hb₁L b₂ hb₂L (fun h => by rw [h] at hb₁5; omega)
    omega
  have h12u : (b₁ ∪ b₂).card = 8 := by have := card_union_add_card_inter b₁ b₂; omega
  have ht1_12 : ((b₁ ∪ b₂) ∩ t₁).card = 1 := by
    have heq : (b₁ ∪ b₂) ∩ t₁ = b₂ ∩ t₁ := by
      ext x; simp only [mem_inter, mem_union]
      exact ⟨by rintro ⟨h1 | h2, hc⟩; exact (disjoint_left.mp hdt1 hc h1).elim; exact ⟨h2, hc⟩,
             fun ⟨h2, hc⟩ => ⟨Or.inr h2, hc⟩⟩
    rw [heq]
    have hpos := card_pos.mpr ht1_2; rw [inter_comm] at hpos
    have hle := hlin b₂ hb₂L t₁ ht₁L (fun h => by rw [h] at hb₂4; omega)
    omega
  have h12t1 : (b₁ ∪ b₂ ∪ t₁).card = 10 := by
    have := card_union_add_card_inter (b₁ ∪ b₂) t₁; omega
  have ht2_u : ((b₁ ∪ b₂ ∪ t₁) ∩ t₂).card = 2 := by
    have heq : (b₁ ∪ b₂ ∪ t₁) ∩ t₂ = (b₂ ∩ t₂) ∪ (t₁ ∩ t₂) := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨(h1 | h2) | h3, hc⟩
        · exact (disjoint_left.mp hdt2 hc h1).elim
        · exact Or.inl ⟨h2, hc⟩
        · exact Or.inr ⟨h3, hc⟩
      · rintro (⟨h2, hc⟩ | ⟨h3, hc⟩)
        · exact ⟨Or.inl (Or.inr h2), hc⟩
        · exact ⟨Or.inr h3, hc⟩
    have hd : Disjoint (b₂ ∩ t₂) (t₁ ∩ t₂) := disjoint_left.mpr fun x h1 h2 =>
      disjoint_left.mp hd12_2 h2 (mem_inter.mp h1).1
    have h_b2t2 : (b₂ ∩ t₂).card = 1 := by
      have hpos := card_pos.mpr ht2_2; rw [inter_comm] at hpos
      have hle := hlin b₂ hb₂L t₂ ht₂L (fun h => by rw [h] at hb₂4; omega)
      omega
    have h_t1t2 : (t₁ ∩ t₂).card = 1 := by
      have hpos := card_pos.mpr ht12
      have hle := hlin t₁ ht₁L t₂ ht₂L h12ne
      omega
    rw [heq, card_union_of_disjoint hd, h_b2t2, h_t1t2]
  have hU_card : U.card = 11 := by
    dsimp only [U]; have := card_union_add_card_inter (b₁ ∪ b₂ ∪ t₁) t₂; omega
  have hR_card : R.card = 2 := by
    rw [show R = univ \ U from rfl, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
  have hcard_sdiff : (b₄ \ R).card = 1 := by rw [card_sdiff_of_subset hRb₄, hb₄3, hR_card]
  obtain ⟨w, hw_eq⟩ := card_eq_one.mp hcard_sdiff
  have hw_mem : w ∈ b₄ \ R := hw_eq ▸ mem_singleton_self w
  have hw_b4 : w ∈ b₄ := (mem_sdiff.mp hw_mem).1
  have hdisj_of_not : ∀ S : Finset (Fin 13), S ⊆ U → w ∉ S → Disjoint b₄ S := by
    intro S hSU hwS
    refine disjoint_left.mpr fun x hxb4 hxS => ?_
    have hx_notR : x ∉ R := fun hxR => (mem_sdiff.mp hxR).2 (hSU hxS)
    have hx_eq : x = w := mem_singleton.mp (hw_eq ▸ mem_sdiff.mpr ⟨hxb4, hx_notR⟩)
    exact hwS (hx_eq ▸ hxS)
  have hb2U : b₂ ⊆ U := subset_union_right.trans (subset_union_left.trans subset_union_left)
  have ht1U : t₁ ⊆ U := subset_union_right.trans subset_union_left
  have ht2U : t₂ ⊆ U := subset_union_right
  have hw2 : w ∈ b₂ := by
    by_contra hnot; exact (not_disjoint_iff_nonempty_inter.mpr h4hit2) (hdisj_of_not b₂ hb2U hnot)
  by_cases hwt1 : w ∈ t₁
  · have hwnot2 : w ∉ t₂ := fun h => disjoint_left.mp hd12_2 (mem_inter.mpr ⟨hwt1, h⟩) hw2
    exact h1 L hsize hlin hcov hge7 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, b₄, hb₄L, hb₁5, hb₂4, ht₁3, ht₂3, hb₄3,
       h12ne, hne41, hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hd41,
       ⟨w, mem_inter.mpr ⟨mem_inter.mpr ⟨hw2, hwt1⟩, hw_b4⟩⟩,
       hdisj_of_not t₂ ht2U hwnot2, hall_hit2, hother3⟩
  · by_cases hwt2 : w ∈ t₂
    · exact h1 L hsize hlin hcov hge7 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, t₂, ht₂L, t₁, ht₁L, b₄, hb₄L, hb₁5, hb₂4, ht₂3, ht₁3, hb₄3,
         h12ne.symm, hne42, hb12, hdt2, ht2_2, hdt1, ht1_2, by rw [inter_comm]; exact ht12,
         by rw [inter_comm]; exact hd12_2, hd41,
         ⟨w, mem_inter.mpr ⟨mem_inter.mpr ⟨hw2, hwt2⟩, hw_b4⟩⟩,
         hdisj_of_not t₁ ht1U hwt1, hall_hit2, hother3⟩
    · exact h2 L hsize hlin hcov hge7 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, b₄, hb₄L, hb₁5, hb₂4, ht₁3, ht₂3, hb₄3,
         h12ne, hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hd41, h4hit2,
         hdisj_of_not t₁ ht1U hwt1, hdisj_of_not t₂ ht2U hwt2, hall_hit2, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
