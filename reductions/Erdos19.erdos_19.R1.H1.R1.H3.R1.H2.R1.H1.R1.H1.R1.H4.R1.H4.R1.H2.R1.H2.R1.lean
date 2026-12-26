import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1` (`n = 13`, `1x5 + exact 1x4-hit + 3disj5`)

Splits `P.H2.R1.H2` (`b_1` of size 5, `b_2` of size 4 hitting `b_1`, all other blocks `<= 3`, at least one 3-block disjoint from `b_1`) into two disjoint sub-leaves:
- `H1`: exists a 3-block `t` disjoint from both `b_1` and `b_2` (`3disjU`);
- `H2`: every 3-block disjoint from `b_1` intersects `b_2` (`3hit4`, no `3disjU`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- H1: `1x5 + exact 1x4-hit` with a 3-block `t` disjoint from both `b_1` and `b_2`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ Disjoint t b₂ ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `1x5 + exact 1x4-hit` with a 3-block disjoint from `b_1`, and every such 3-block hits `b_2`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ (t ∩ b₂).Nonempty ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hge7 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t, htL, hb₁5, hb₂4, ht3, hb12, hdt1, hother3⟩ := hspec
  by_cases hdisjU : ∃ s ∈ L, s.card = 3 ∧ Disjoint s b₁ ∧ Disjoint s b₂
  · obtain ⟨s, hsL, hs3, hds1, hds2⟩ := hdisjU
    exact h1 L hsize hlin hcov hge7 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, s, hsL, hb₁5, hb₂4, hs3, hb12, hds1, hds2, hother3⟩
  · have hall_hit2 : ∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty := by
      intro s hsL hs3 hds1
      rw [← not_disjoint_iff_nonempty_inter]
      intro hds2; exact hdisjU ⟨s, hsL, hs3, hds1, hds2⟩
    exact h2 L hsize hlin hcov hge7 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, t, htL, hb₁5, hb₂4, ht3, hb12, hdt1, hall_hit2 t htL ht3 hdt1, hall_hit2, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
