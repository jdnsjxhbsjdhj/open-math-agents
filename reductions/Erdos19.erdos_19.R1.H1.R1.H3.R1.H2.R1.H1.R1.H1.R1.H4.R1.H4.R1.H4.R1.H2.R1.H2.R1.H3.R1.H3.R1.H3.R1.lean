import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1`

Splits `H3` (`n = 13`, `n_4 = 1`, `Δ_{L_3} = 4`, `|L_3| = 11`, rebalanced `6`-coloring `[2,2,2,2,1,1]`)
by `|P_2 ∩ b₁|` and the `d_3 = 1` counts on the two singleton color classes `t₄, t₅`:
- `H1`: high-`d_3=1` singleton cases (Cases 0, 1, 4);
- `H2`: `|P_2 ∩ b₁| ≤ 1` with `d1(t₄) ≤ 2`, `d1(t₅) ≤ 2`, `¬(d1(t₄) = 2 ∧ d1(t₅) = 2)` (Case 2A);
- `H3`: `2 ≤ |P_2 ∩ b₁|` with `d1(t₄) ≤ 1`, `d1(t₅) ≤ 1` (Case 5).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

open Finset
open scoped Classical

/-- H1: high-`d_3=1` singleton cases (Cases 0, 1, 4). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d := fun v => (L3.filter fun b => v ∈ b).card
  let ones := fun (s : Finset (Fin 13)) => (s.filter fun v => d v = 1).card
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
  L3.card = 11 →
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, d v ≤ 4) →
  ∀ (c3 : ↑(L3.erase b₁) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).card =
      if c.val < 4 then 2 else 1) →
  ∀ (t₄ t₅ : ↑(L3.erase b₁)), c3 t₄ = 4 → c3 t₅ = 5 →
  (((b₁.filter fun v => d v ≤ 2).card ≤ 1 ∧
      ¬ (ones t₄.1 ≤ 2 ∧
         ones t₅.1 ≤ 2 ∧
         ¬ (ones t₄.1 = 2 ∧
            ones t₅.1 = 2))) ∨
   (2 ≤ (b₁.filter fun v => d v ≤ 2).card ∧
      ¬ (ones t₄.1 ≤ 1 ∧
         ones t₅.1 ≤ 1))) →
  False

/-- H2: `|P_2 ∩ b₁| ≤ 1` and `d1(t₄) ≤ 2`, `d1(t₅) ≤ 2`, `¬(d1(t₄) = 2 ∧ d1(t₅) = 2)` (Case 2A). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d := fun v => (L3.filter fun b => v ∈ b).card
  let ones := fun (s : Finset (Fin 13)) => (s.filter fun v => d v = 1).card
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
  L3.card = 11 →
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, d v ≤ 4) →
  ∀ (c3 : ↑(L3.erase b₁) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).card =
      if c.val < 4 then 2 else 1) →
  ∀ (t₄ t₅ : ↑(L3.erase b₁)), c3 t₄ = 4 → c3 t₅ = 5 →
  (b₁.filter fun v => d v ≤ 2).card ≤ 1 →
  ones t₄.1 ≤ 2 →
  ones t₅.1 ≤ 2 →
  ¬ (ones t₄.1 = 2 ∧
     ones t₅.1 = 2) →
  False

/-- H3: `2 ≤ |P_2 ∩ b₁|` and `d1(t₄) ≤ 1`, `d1(t₅) ≤ 1` (Case 5). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d := fun v => (L3.filter fun b => v ∈ b).card
  let ones := fun (s : Finset (Fin 13)) => (s.filter fun v => d v = 1).card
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
  L3.card = 11 →
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, d v ≤ 4) →
  ∀ (c3 : ↑(L3.erase b₁) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).card =
      if c.val < 4 then 2 else 1) →
  ∀ (t₄ t₅ : ↑(L3.erase b₁)), c3 t₄ = 4 → c3 t₅ = 5 →
  2 ≤ (b₁.filter fun v => d v ≤ 2).card →
  ones t₄.1 ≤ 1 →
  ones t₅.1 ≤ 1 →
  False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hMcore hL3 _ _ hW12 b₁ hb₁L hb₁4 hb3 _ hd4 hbal
  obtain ⟨c3, hc3, hsz⟩ := hbal
  have h4pos : 0 < (Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = 4).card := by
    rw [hsz 4]; decide
  have h5pos : 0 < (Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = 5).card := by
    rw [hsz 5]; decide
  obtain ⟨t₄, ht4⟩ := card_pos.mp h4pos
  obtain ⟨t₅, ht5⟩ := card_pos.mp h5pos
  have ht4c : c3 t₄ = 4 := (mem_filter.mp ht4).2
  have ht5c : c3 t₅ = 5 := (mem_filter.mp ht5).2
  by_cases hb1 : (b₁.filter fun v => (L3.filter fun b => v ∈ b).card ≤ 2).card ≤ 1
  · by_cases h2a : (t₄.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 2 ∧
        (t₅.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 2 ∧
        ¬ ((t₄.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card = 2 ∧
           (t₅.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card = 2)
    · exact h2 L hsize hlin hcov hMcore hL3 hW12 b₁ hb₁L hb₁4 hb3 hd4
        c3 hc3 hsz t₄ t₅ ht4c ht5c hb1 h2a.1 h2a.2.1 h2a.2.2
    · exact h1 L hsize hlin hcov hMcore hL3 hW12 b₁ hb₁L hb₁4 hb3 hd4
        c3 hc3 hsz t₄ t₅ ht4c ht5c (Or.inl ⟨hb1, h2a⟩)
  · have hb1_ge2 : 2 ≤ (b₁.filter fun v => (L3.filter fun b => v ∈ b).card ≤ 2).card := by omega
    by_cases h5 : (t₄.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 1 ∧
        (t₅.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 1
    · exact h3 L hsize hlin hcov hMcore hL3 hW12 b₁ hb₁L hb₁4 hb3 hd4
        c3 hc3 hsz t₄ t₅ ht4c ht5c hb1_ge2 h5.1 h5.2
    · exact h1 L hsize hlin hcov hMcore hL3 hW12 b₁ hb₁L hb₁4 hb3 hd4
        c3 hc3 hsz t₄ t₅ ht4c ht5c (Or.inr ⟨hb1_ge2, h5⟩)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
