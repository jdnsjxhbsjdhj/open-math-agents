import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1` (`n = 13`, `1x5 + exact 1x4-hit + 3hit4`)

Splits `P.H2.R1.H2.R1.H2` (`3hit4`, every 3-block disjoint from `b_1` hits `b_2`) into four disjoint sub-leaves by a second 3-block `t_2 ≠ t_1` disjoint from `b_1`:
- `H1`: `t_1` is the unique 3-block disjoint from `b_1` (`exact 1x 3disj5`);
- `H2`: exists `t_2` disjoint from `b_1` and disjoint from `t_1` (`{5,8,9}, {6,10,11}`);
- `H3`: exists `t_2 ≠ t_1` disjoint from `b_1` sharing a vertex of `b_2` with `t_1` (`{5,8,9}, {5,10,11}`);
- `H4`: exists `t_2 ≠ t_1` disjoint from `b_1` intersecting `t_1` outside `b_2` (`{5,8,9}, {6,8,10}`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- H1: unique 3-block `t` disjoint from `b_1` (hitting `b_2`); all other 3-blocks hit `b_1`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ (t ∩ b₂).Nonempty ∧
    (∀ s ∈ L, s.card = 3 → s ≠ t → (s ∩ b₁).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: two disjoint 3-blocks `t_1, t_2` disjoint from `b_1`, both hitting `b_2`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧
    Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ Disjoint t₁ t₂ ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: two distinct 3-blocks `t_1, t_2` disjoint from `b_1`, sharing a vertex of `b_2`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ u : Fin 13,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ t₁ ≠ t₂ ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ Disjoint t₂ b₁ ∧
    u ∈ b₂ ∧ u ∈ t₁ ∧ u ∈ t₂ ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: two distinct 3-blocks `t_1, t_2` disjoint from `b_1`, hitting `b_2` at distinct vertices and intersecting outside `b_2`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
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
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hge7 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, hb₁5, hb₂4, ht₁3, hb12, hdt1, ht1_2, hall_hit2, hother3⟩ := hspec
  by_cases hex2 : ∃ t₂ ∈ L, t₂.card = 3 ∧ t₂ ≠ t₁ ∧ Disjoint t₂ b₁
  · obtain ⟨t₂, ht₂L, ht₂3, hne21, hdt2⟩ := hex2
    have ht2_2 : (t₂ ∩ b₂).Nonempty := hall_hit2 t₂ ht₂L ht₂3 hdt2
    by_cases hdisj12 : Disjoint t₁ t₂
    · exact h2 L hsize hlin hcov hge7 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, hb₁5, hb₂4, ht₁3, ht₂3,
         hb12, hdt1, ht1_2, hdt2, ht2_2, hdisj12, hall_hit2, hother3⟩
    · have hhit12 : (t₁ ∩ t₂).Nonempty := not_disjoint_iff_nonempty_inter.mp hdisj12
      by_cases hsh2 : ((t₁ ∩ t₂) ∩ b₂).Nonempty
      · obtain ⟨u, hu⟩ := hsh2
        have hu12 := (mem_inter.mp hu).1
        exact h3 L hsize hlin hcov hge7 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, u, hb₁5, hb₂4, ht₁3, ht₂3, hne21.symm,
           hb12, hdt1, hdt2, (mem_inter.mp hu).2, (mem_inter.mp hu12).1, (mem_inter.mp hu12).2,
           hall_hit2, hother3⟩
      · have hd12_b2 : Disjoint (t₁ ∩ t₂) b₂ := by
          rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; exact hsh2
        exact h4 L hsize hlin hcov hge7 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, hb₁5, hb₂4, ht₁3, ht₂3, hne21.symm,
           hb12, hdt1, ht1_2, hdt2, ht2_2, hhit12, hd12_b2, hall_hit2, hother3⟩
  · have honly1 : ∀ s ∈ L, s.card = 3 → s ≠ t₁ → (s ∩ b₁).Nonempty := by
      intro s hsL hs3 hne
      rw [← not_disjoint_iff_nonempty_inter]
      intro hd; exact hex2 ⟨s, hsL, hs3, hne, hd⟩
    exact h1 L hsize hlin hcov hge7 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, hb₁5, hb₂4, ht₁3, hb12, hdt1, ht1_2, honly1, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
