import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3.R1` (`n = 13`, `n_4 = 2`, `|L_3| = 9`)

Applies `exists_solo7_bal` (from `H4.R1`) to obtain a balanced solo-4-block 7-coloring
`(bstar, bother, c3)` of `L_3` (`|L_3| = 9`, `n_3 = 7`), and splits `H4.R1.H3` into two disjoint
color-profile sub-leaves:
- `H1` (`W76`): `bother` shares its color class with a triple (`fiber card = 2`, weight profile `[7, 6, 3, 3, 3, 3]`);
- `H2` (`W66`): `bother` is alone in its color class (`fiber card = 1`, weight profile `[6, 6, 4, 3, 3, 3]`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1

open Finset E19H42TwoFoursH4
open scoped Classical

/-- H1 (`W76`): `n = 13`, two 4-blocks, `|L_3| = 9`, `12 ≤ |W|`, max degree `≤ 3`, with a balanced
    solo-4-block 7-coloring `c3` in which `bother` shares its color class with a triple (`card = 2`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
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
  L3.card = 9 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) →
  (∃ (bstar bother : Finset (Fin 13)) (c3 : ↑L3 → Fin 7),
    bstar ∈ L ∧ bother ∈ L ∧ bstar ≠ bother ∧ bstar.card = 4 ∧ bother.card = 4 ∧
    (∀ b ∈ L, b ≠ bstar → b ≠ bother → b.card ≤ 3) ∧
    (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, c3 A = 6 ↔ A.1 = bstar) ∧
    (∀ c : Fin 6, 1 ≤ (Finset.univ.filter fun A : ↑L3 => c3 A = c.castSucc).card) ∧
    (∀ c : Fin 6, (Finset.univ.filter fun A : ↑L3 => c3 A = c.castSucc).card ≤ 2) ∧
    (∃ hbo : bother ∈ L3, (Finset.univ.filter fun A : ↑L3 => c3 A = c3 ⟨bother, hbo⟩).card = 2)) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2 (`W66`): `n = 13`, two 4-blocks, `|L_3| = 9`, `12 ≤ |W|`, max degree `≤ 3`, with a balanced
    solo-4-block 7-coloring `c3` in which `bother` is alone in its color class (`card = 1`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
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
  L3.card = 9 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) →
  (∃ (bstar bother : Finset (Fin 13)) (c3 : ↑L3 → Fin 7),
    bstar ∈ L ∧ bother ∈ L ∧ bstar ≠ bother ∧ bstar.card = 4 ∧ bother.card = 4 ∧
    (∀ b ∈ L, b ≠ bstar → b ≠ bother → b.card ≤ 3) ∧
    (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, c3 A = 6 ↔ A.1 = bstar) ∧
    (∀ c : Fin 6, 1 ≤ (Finset.univ.filter fun A : ↑L3 => c3 A = c.castSucc).card) ∧
    (∀ c : Fin 6, (Finset.univ.filter fun A : ↑L3 => c3 A = c.castSucc).card ≤ 2) ∧
    (∃ hbo : bother ∈ L3, (Finset.univ.filter fun A : ↑L3 => c3 A = c3 ⟨bother, hbo⟩).card = 1)) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hcard9 hLlo hLhi hW12 hex4 hdeg
  obtain ⟨b₁, hb₁L, b₂, hb₂L, hb12, hb₁4, hb₂4, hb3⟩ := hex4
  have hb₁L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hb₂L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb₂L, by omega⟩
  have hlin3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have hb3_eq : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card = 3 := fun b hb h1' h2' => by
    have hge := (mem_filter.mp hb).2; have hle := hb3 b (mem_filter.mp hb).1 h1' h2'; omega
  obtain ⟨bstar, bother, c3, hch, hc3, hc6, hlo, hhi⟩ :=
    exists_solo7_bal L3 hlin3 (by omega) (by omega) b₁ b₂ hb₁L3 hb₂L3 hb12 hb₁4 hb₂4 hb3_eq hdeg
  have hbsL : bstar ∈ L := by rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hboL : bother ∈ L := by rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hbbne : bstar ≠ bother := by rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb12; exact hb12.symm
  have hbs4 : bstar.card = 4 := by rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hbo4 : bother.card = 4 := by rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hb3' : ∀ b ∈ L, b ≠ bstar → b ≠ bother → b.card ≤ 3 := fun b hb h1' h2' => by
    rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb3 b hb h1' h2'
    · exact hb3 b hb h2' h1'
  have hboL3 : bother ∈ L3 := mem_filter.mpr ⟨hboL, by omega⟩
  have hne6 : c3 ⟨bother, hboL3⟩ ≠ 6 := fun h => hbbne ((hc6 ⟨bother, hboL3⟩).mp h).symm
  let cbo : Fin 6 := ⟨(c3 ⟨bother, hboL3⟩).1, by have := (c3 ⟨bother, hboL3⟩).2; have : (c3 ⟨bother, hboL3⟩).1 ≠ 6 := fun e => hne6 (Fin.ext e); omega⟩
  have hcbo_eq : c3 ⟨bother, hboL3⟩ = cbo.castSucc := Fin.ext rfl
  have hcard_ge1 : 1 ≤ (Finset.univ.filter fun A : ↑L3 => c3 A = c3 ⟨bother, hboL3⟩).card := by
    rw [hcbo_eq]; exact hlo cbo
  have hcard_le2 : (Finset.univ.filter fun A : ↑L3 => c3 A = c3 ⟨bother, hboL3⟩).card ≤ 2 := by
    rw [hcbo_eq]; exact hhi cbo
  by_cases h2f : (Finset.univ.filter fun A : ↑L3 => c3 A = c3 ⟨bother, hboL3⟩).card = 2
  · exact h1 L hsize hlin hcov hMcore hcard9 hLlo hLhi hW12 hdeg
      ⟨bstar, bother, c3, hbsL, hboL, hbbne, hbs4, hbo4, hb3', hc3, hc6, hlo, hhi, hboL3, h2f⟩
  · have h1f : (Finset.univ.filter fun A : ↑L3 => c3 A = c3 ⟨bother, hboL3⟩).card = 1 := by omega
    exact h2 L hsize hlin hcov hMcore hcard9 hLlo hLhi hW12 hdeg
      ⟨bstar, bother, c3, hbsL, hboL, hbbne, hbs4, hbo4, hb3', hc3, hc6, hlo, hhi, hboL3, h1f⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1
