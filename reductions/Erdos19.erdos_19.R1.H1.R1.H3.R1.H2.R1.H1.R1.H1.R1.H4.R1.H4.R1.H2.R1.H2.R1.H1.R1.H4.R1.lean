import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H4.R1` (`n = 13`, `3disjU + b_4` avoiding `b_1`)

Splits `P.H2.R1.H2.R1.H1.R1.H4` (`b_4 ≠ t` disjoint from `b_1` containing `univ \ (b_1 ∪ b_2 ∪ t)`) into:
- `H1`: `b_4` hits `b_2` and is disjoint from `t` (`+{5,11,12}`);
- `H2`: `b_4` hits `t` and is disjoint from `b_2` (`+{8,11,12}`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1

open Finset
open scoped Classical

/-- H1: `3disjU` plus `b_4` hitting `b_2`, disjoint from `b_1` and `t` (`+{5,11,12}`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ b₄.card = 3 ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ Disjoint t b₂ ∧
    Disjoint b₄ b₁ ∧ (b₄ ∩ b₂).Nonempty ∧ Disjoint b₄ t ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `3disjU` plus `b_4 ≠ t` hitting `t`, disjoint from `b_1` and `b_2` (`+{8,11,12}`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ b₄.card = 3 ∧ b₄ ≠ t ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ Disjoint t b₂ ∧
    Disjoint b₄ b₁ ∧ Disjoint b₄ b₂ ∧ (b₄ ∩ t).Nonempty ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 L L3 hsize hlin hcov hge7 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t, htL, b₄, hb₄L, hb₁5, hb₂4, ht3, hb₄3, hne4t, hb12, hdt1, hdt2, hd41, hRb₄, hother3⟩ := hspec
  let U := b₁ ∪ b₂ ∪ t
  let R := univ \ U
  have h12_card : (b₁ ∩ b₂).card = 1 := by
    have hpos := card_pos.mpr hb12
    have hle := hlin b₁ hb₁L b₂ hb₂L (fun h => by rw [h] at hb₁5; omega)
    omega
  have hU_card : U.card = 11 := by
    have h12u : (b₁ ∪ b₂).card = 8 := by have := card_union_add_card_inter b₁ b₂; omega
    have hd : Disjoint (b₁ ∪ b₂) t := disjoint_union_left.mpr ⟨hdt1.symm, hdt2.symm⟩
    rw [show U = (b₁ ∪ b₂) ∪ t from rfl, card_union_of_disjoint hd, h12u, ht3]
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
  have hb2U : b₂ ⊆ U := subset_union_right.trans subset_union_left
  have htU : t ⊆ U := subset_union_right
  rcases mem_union.mp hw_U with hw12 | hwt
  · rcases mem_union.mp hw12 with hw1 | hw2
    · exact (disjoint_left.mp hd41 hw_b4 hw1).elim
    · exact h1 L hsize hlin hcov hge7 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, t, htL, b₄, hb₄L, hb₁5, hb₂4, ht3, hb₄3,
         hb12, hdt1, hdt2, hd41, ⟨w, mem_inter.mpr ⟨hw_b4, hw2⟩⟩,
         hdisj_of_not t htU (fun h => disjoint_left.mp hdt2 h hw2), hother3⟩
  · exact h2 L hsize hlin hcov hge7 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, t, htL, b₄, hb₄L, hb₁5, hb₂4, ht3, hb₄3, hne4t,
       hb12, hdt1, hdt2, hd41,
       hdisj_of_not b₂ hb2U (fun h => disjoint_left.mp hdt2 hwt h),
       ⟨w, mem_inter.mpr ⟨hw_b4, hwt⟩⟩, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
