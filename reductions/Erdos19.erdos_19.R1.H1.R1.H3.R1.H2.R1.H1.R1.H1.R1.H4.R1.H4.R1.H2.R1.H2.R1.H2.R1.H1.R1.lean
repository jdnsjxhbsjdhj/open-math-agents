import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1` (`n = 13`, `unique 3disj5` split on `b_1 ∩ b_2`)

Splits `P.H2.R1.H2.R1.H2.R1.H1` (`b_1(5)`, `b_2(4)` hitting `b_1`, unique `t(3)` disjoint from `b_1`) by whether any 3-block hits the unique vertex `b_1 ∩ b_2`:
- `H1`: no 3-block hits `b_1 ∩ b_2` (`2a_no0`);
- `H2`: exists a 3-block `s` hitting `b_1 ∩ b_2` and `t` (`2a_0_8_10`);
- `H3`: exists a 3-block `s` hitting `b_1 ∩ b_2` and disjoint from `t` (`2a_0_10_11`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- H1: unique 3-block `t` disjoint from `b_1`, and no 3-block hits `b_1 ∩ b_2`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ (t ∩ b₂).Nonempty ∧
    (∀ s ∈ L, s.card = 3 → s ≠ t → (s ∩ b₁).Nonempty) ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s (b₁ ∩ b₂)) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: unique 3-block `t` disjoint from `b_1`, plus a 3-block `s` hitting `b_1 ∩ b_2` and `t`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ s ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ s.card = 3 ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ (t ∩ b₂).Nonempty ∧
    ((b₁ ∩ b₂) ∩ s).Nonempty ∧ (s ∩ t).Nonempty ∧
    (∀ q ∈ L, q.card = 3 → q ≠ t → (q ∩ b₁).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: unique 3-block `t` disjoint from `b_1`, plus a 3-block `s` hitting `b_1 ∩ b_2` and disjoint from `t`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ s ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ s.card = 3 ∧
    (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ (t ∩ b₂).Nonempty ∧
    ((b₁ ∩ b₂) ∩ s).Nonempty ∧ Disjoint s t ∧
    (∀ q ∈ L, q.card = 3 → q ≠ t → (q ∩ b₁).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hge7 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t, htL, hb₁5, hb₂4, ht3, hb12, hdt1, ht2, honly1, hother3⟩ := hspec
  by_cases hs : ∃ s ∈ L, s.card = 3 ∧ ((b₁ ∩ b₂) ∩ s).Nonempty
  · obtain ⟨s, hsL, hs3, hs12⟩ := hs
    by_cases hst : (s ∩ t).Nonempty
    · exact h2 L hsize hlin hcov hge7 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, t, htL, s, hsL, hb₁5, hb₂4, ht3, hs3,
         hb12, hdt1, ht2, hs12, hst, honly1, hother3⟩
    · have hdst : Disjoint s t := by
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; exact hst
      exact h3 L hsize hlin hcov hge7 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, t, htL, s, hsL, hb₁5, hb₂4, ht3, hs3,
         hb12, hdt1, ht2, hs12, hdst, honly1, hother3⟩
  · have hno0 : ∀ s ∈ L, s.card = 3 → Disjoint s (b₁ ∩ b₂) := by
      intro s hsL hs3
      rw [disjoint_iff_inter_eq_empty, inter_comm, ← not_nonempty_iff_eq_empty]
      intro hne; exact hs ⟨s, hsL, hs3, hne⟩
    exact h1 L hsize hlin hcov hge7 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, t, htL, hb₁5, hb₂4, ht3, hb12, hdt1, ht2, honly1, hno0, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
