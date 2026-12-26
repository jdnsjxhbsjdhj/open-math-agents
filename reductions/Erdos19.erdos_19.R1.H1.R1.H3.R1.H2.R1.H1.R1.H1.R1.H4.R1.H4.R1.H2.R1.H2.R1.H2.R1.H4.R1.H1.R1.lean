import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1` (`n = 13`, `3hit4` triangle pair no-`R` split on `b_1 ∩ b_2`)

Splits `P.H2.R1.H2.R1.H2.R1.H4.R1.H1` (`3hit4` triangle pair `(t_1, t_2)` with no 3-block containing `univ \ (b_1 ∪ b_2 ∪ c_1 ∪ c_2)`) by whether any 3-block hits `b_1 ∩ b_2`:
- `H1`: no 3-block hits `b_1 ∩ b_2` (`2d1_no0`);
- `H2`: exists a 3-block `s` hitting `b_1 ∩ b_2` and `t_1 ∩ t_2` (`2d1_0_8_11`);
- `H3`: exists a 3-block `s` hitting `b_1 ∩ b_2`, `t_1`, and `t_2`, disjoint from `t_1 ∩ t_2` (`2d1_0_9_10`);
- `H4`: exists a 3-block `s` hitting `b_1 ∩ b_2` and `t_1`, disjoint from `t_2` (`2d1_0_9_11`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1

open Finset
open scoped Classical

/-- H1: `3hit4` triangle pair, no-`R`, and no 3-block hits `b_1 ∩ b_2`. -/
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
    (∀ s ∈ L, s.card = 3 → Disjoint s (b₁ ∩ b₂)) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `3hit4` triangle pair, no-`R`, plus `s` hitting `b_1 ∩ b_2` and `t_1 ∩ t_2`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ s ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ s.card = 3 ∧ t₁ ≠ t₂ ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧
    Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧
    ((b₁ ∩ b₂) ∩ s).Nonempty ∧ ((t₁ ∩ t₂) ∩ s).Nonempty ∧
    (∀ q ∈ L, q.card = 3 → Disjoint q b₁ → (q ∩ b₂).Nonempty) ∧
    (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.card = 3 → c₂.card = 3 → c₁ ≠ c₂ →
      Disjoint c₁ b₁ → (c₁ ∩ b₂).Nonempty → Disjoint c₂ b₁ → (c₂ ∩ b₂).Nonempty →
      (c₁ ∩ c₂).Nonempty → Disjoint (c₁ ∩ c₂) b₂ →
      ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ b₂ ∪ c₁ ∪ c₂) ⊆ b)) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `3hit4` triangle pair, no-`R`, plus `s` hitting `b_1 ∩ b_2`, `t_1`, and `t_2`, disjoint from `t_1 ∩ t_2`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ s ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ s.card = 3 ∧ t₁ ≠ t₂ ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧
    Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧
    ((b₁ ∩ b₂) ∩ s).Nonempty ∧ (s ∩ t₁).Nonempty ∧ (s ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) s ∧
    (∀ q ∈ L, q.card = 3 → Disjoint q b₁ → (q ∩ b₂).Nonempty) ∧
    (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.card = 3 → c₂.card = 3 → c₁ ≠ c₂ →
      Disjoint c₁ b₁ → (c₁ ∩ b₂).Nonempty → Disjoint c₂ b₁ → (c₂ ∩ b₂).Nonempty →
      (c₁ ∩ c₂).Nonempty → Disjoint (c₁ ∩ c₂) b₂ →
      ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ b₂ ∪ c₁ ∪ c₂) ⊆ b)) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `3hit4` triangle pair, no-`R`, plus `s` hitting `b_1 ∩ b_2` and `t_1`, disjoint from `t_2`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ s ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ s.card = 3 ∧ t₁ ≠ t₂ ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧
    Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧
    ((b₁ ∩ b₂) ∩ s).Nonempty ∧ (s ∩ t₁).Nonempty ∧ Disjoint s t₂ ∧
    (∀ q ∈ L, q.card = 3 → Disjoint q b₁ → (q ∩ b₂).Nonempty) ∧
    (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.card = 3 → c₂.card = 3 → c₁ ≠ c₂ →
      Disjoint c₁ b₁ → (c₁ ∩ b₂).Nonempty → Disjoint c₂ b₁ → (c₂ ∩ b₂).Nonempty →
      (c₁ ∩ c₂).Nonempty → Disjoint (c₁ ∩ c₂) b₂ →
      ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ b₂ ∪ c₁ ∪ c₂) ⊆ b)) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hge7 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, hb₁5, hb₂4, ht₁3, ht₂3, h12ne,
    hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hall_hit2, hno, hother3⟩ := hspec
  by_cases hs : ∃ s ∈ L, s.card = 3 ∧ ((b₁ ∩ b₂) ∩ s).Nonempty
  · obtain ⟨s, hsL, hs3, hs12⟩ := hs
    by_cases hsz : ((t₁ ∩ t₂) ∩ s).Nonempty
    · exact h2 L hsize hlin hcov hge7 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, s, hsL, hb₁5, hb₂4, ht₁3, ht₂3, hs3, h12ne,
         hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hs12, hsz, hall_hit2, hno, hother3⟩
    · have hdsz : Disjoint (t₁ ∩ t₂) s := by
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; exact hsz
      by_cases hst1 : (s ∩ t₁).Nonempty
      · by_cases hst2 : (s ∩ t₂).Nonempty
        · exact h3 L hsize hlin hcov hge7 hle13 hLlo hLhi
            ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, s, hsL, hb₁5, hb₂4, ht₁3, ht₂3, hs3, h12ne,
             hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hs12, hst1, hst2, hdsz, hall_hit2, hno, hother3⟩
        · have hdst2 : Disjoint s t₂ := by
            rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; exact hst2
          exact h4 L hsize hlin hcov hge7 hle13 hLlo hLhi
            ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, s, hsL, hb₁5, hb₂4, ht₁3, ht₂3, hs3, h12ne,
             hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hs12, hst1, hdst2, hall_hit2, hno, hother3⟩
      · have hdst1 : Disjoint s t₁ := by
          rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; exact hst1
        by_cases hst2 : (s ∩ t₂).Nonempty
        · exact h4 L hsize hlin hcov hge7 hle13 hLlo hLhi
            ⟨b₁, hb₁L, b₂, hb₂L, t₂, ht₂L, t₁, ht₁L, s, hsL, hb₁5, hb₂4, ht₂3, ht₁3, hs3, h12ne.symm,
             hb12, hdt2, ht2_2, hdt1, ht1_2, by rw [inter_comm]; exact ht12,
             by rw [inter_comm]; exact hd12_2, hs12, hst2, hdst1, hall_hit2, hno, hother3⟩
        · exfalso
          have hdst2 : Disjoint s t₂ := by
            rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; exact hst2
          obtain ⟨u, hu⟩ := hs12
          have hu1 : u ∈ b₁ := (mem_inter.mp (mem_inter.mp hu).1).1
          have hu2 : u ∈ b₂ := (mem_inter.mp (mem_inter.mp hu).1).2
          have hus : u ∈ s := (mem_inter.mp hu).2
          let U := b₁ ∪ b₂ ∪ t₁ ∪ t₂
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
          have hU_card : U.card = 11 := by dsimp only [U]; have := card_union_add_card_inter (b₁ ∪ b₂ ∪ t₁) t₂; omega
          have hR_card : (univ \ U).card = 2 := by
            rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
          have hs_sub : s.erase u ⊆ univ \ U := by
            intro x hx
            obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
            refine mem_sdiff.mpr ⟨mem_univ x, fun hxU => ?_⟩
            have hx1 : x ∉ b₁ := fun h => by
              have hle := hlin s hsL b₁ hb₁L (fun heq => by rw [heq] at hs3; omega)
              have hsub : ({u, x} : Finset (Fin 13)) ⊆ s ∩ b₁ := by
                intro y hy; rcases mem_insert.mp hy with rfl | hy
                · exact mem_inter.mpr ⟨hus, hu1⟩
                · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨hxs, h⟩
              have hc := (card_le_card hsub).trans hle
              rw [card_pair hxu.symm] at hc; omega
            have hx2 : x ∉ b₂ := fun h => by
              have hle := hlin s hsL b₂ hb₂L (fun heq => by rw [heq] at hs3; omega)
              have hsub : ({u, x} : Finset (Fin 13)) ⊆ s ∩ b₂ := by
                intro y hy; rcases mem_insert.mp hy with rfl | hy
                · exact mem_inter.mpr ⟨hus, hu2⟩
                · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨hxs, h⟩
              have hc := (card_le_card hsub).trans hle
              rw [card_pair hxu.symm] at hc; omega
            rcases mem_union.mp hxU with hx121 | hxt2
            · rcases mem_union.mp hx121 with hx12 | hxt1
              · rcases mem_union.mp hx12 with h1 | h2
                · exact hx1 h1
                · exact hx2 h2
              · exact disjoint_left.mp hdst1 hxs hxt1
            · exact disjoint_left.mp hdst2 hxs hxt2
          have hR_eq : s.erase u = univ \ U :=
            eq_of_subset_of_card_le hs_sub (by rw [card_erase_of_mem hus, hs3, hR_card])
          exact hno t₁ ht₁L t₂ ht₂L ht₁3 ht₂3 h12ne hdt1 ht1_2 hdt2 ht2_2 ht12 hd12_2 s hsL hs3
            (by rw [← hR_eq]; exact erase_subset u s)
  · have hno0 : ∀ s ∈ L, s.card = 3 → Disjoint s (b₁ ∩ b₂) := by
      intro s hsL hs3
      rw [disjoint_iff_inter_eq_empty, inter_comm, ← not_nonempty_iff_eq_empty]
      intro hne; exact hs ⟨s, hsL, hs3, hne⟩
    exact h1 L hsize hlin hcov hge7 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, hb₁5, hb₂4, ht₁3, ht₂3, h12ne,
       hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hall_hit2, hno, hno0, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
