import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-!
Reduction for `...H1.R1.H3` (`|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `7 ≤ |P|`).
Since `∑ d_3 = 36 ≤ 2|P| + 4(13 - |P|) = 52 - 2|P|`, we have `|P| ≤ 8`.
When `|P| = 7`, `∑_{v ∈ Q} d_3(v) = 24 - n_3` and `∑_{v ∈ P} d_3(v) ≤ 14`, so `n_3 ≤ 2`.
Splits into `H1` (`|P| = 8`), `H2` (`|P| = 7, n_3 = 2`), `H3` (`|P| = 7, n_3 = 1`), `H4` (`|P| = 7, n_3 = 0`).
-/

open Finset

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-- H1: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 8`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 12 →
  (∃ v : Fin 13, d3 v = 4) →
  (∀ v : Fin 13, d3 v ≤ 4) →
  P.card = 8 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

/-- H2: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 7`, `n_3 = 2`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 12 →
  (∃ v : Fin 13, d3 v = 4) →
  (∀ v : Fin 13, d3 v ≤ 4) →
  P.card = 7 →
  (univ.filter fun v : Fin 13 => d3 v = 3).card = 2 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

/-- H3: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 7`, `n_3 = 1`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 12 →
  (∃ v : Fin 13, d3 v = 4) →
  (∀ v : Fin 13, d3 v ≤ 4) →
  P.card = 7 →
  (univ.filter fun v : Fin 13 => d3 v = 3).card = 1 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

/-- H4: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 7`, `n_3 = 0`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 12 →
  (∃ v : Fin 13, d3 v = 4) →
  (∀ v : Fin 13, d3 v ≤ 4) →
  P.card = 7 →
  (univ.filter fun v : Fin 13 => d3 v = 3).card = 0 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 L L3 d3 P hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP7 hcol
  have h3_L3 : ∀ b ∈ L3, b.card = 3 := fun b hb => le_antisymm (hb3 b (mem_filter.mp hb).1) (mem_filter.mp hb).2
  have hsum36 : ∑ v : Fin 13, d3 v = 36 := by
    have hsum_dc : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
      dsimp only [d3]
      simp_rw [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_eq_sum_ones]
      have hfeq : univ.filter (fun v : Fin 13 => v ∈ b) = b := by ext v; simp
      rw [hfeq]
    rw [hsum_dc, sum_congr rfl h3_L3, sum_const, smul_eq_mul, h12]
  let Q := univ.filter fun v : Fin 13 => 3 ≤ d3 v
  have hPQ_disj : Disjoint P Q := disjoint_filter.mpr fun v _ h1 h2 => by omega
  have hPQ_union : P ∪ Q = univ := by
    ext v; simp only [P, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hPQ13 : P.card + Q.card = 13 := by
    rw [← card_union_of_disjoint hPQ_disj, hPQ_union, card_univ, Fintype.card_fin]
  have hsumP_le : ∑ v ∈ P, d3 v ≤ 2 * P.card := by
    calc ∑ v ∈ P, d3 v ≤ ∑ _v ∈ P, 2 := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ = 2 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
  let n3 := (univ.filter fun v : Fin 13 => d3 v = 3).card
  have hsumQ : ∑ v ∈ Q, d3 v + n3 = 4 * Q.card := by
    have h1 : ∑ v ∈ Q, (d3 v + if d3 v = 3 then 1 else 0) = ∑ _v ∈ Q, 4 := by
      refine sum_congr rfl fun v hv => ?_
      have h3 := (mem_filter.mp hv).2; have h4 := hd4 v; split_ifs <;> omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at h1
    have h2 : ∑ v ∈ Q, (if d3 v = 3 then 1 else 0) = n3 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have hfeq : Q.filter (fun v : Fin 13 => d3 v = 3) = univ.filter (fun v : Fin 13 => d3 v = 3) := by
        ext v; simp only [Q, mem_filter, mem_univ, true_and]; omega
      rw [hfeq]
    omega
  have hsum_split : ∑ v ∈ P, d3 v + ∑ v ∈ Q, d3 v = 36 := by
    rw [← sum_union hPQ_disj, hPQ_union, hsum36]
  by_cases hP8 : P.card = 8
  · exact h1 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP8 hcol
  · have hPeq7 : P.card = 7 := by omega
    by_cases hn2 : n3 = 2
    · exact h2 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hPeq7 hn2 hcol
    · by_cases hn1 : n3 = 1
      · exact h3 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hPeq7 hn1 hcol
      · have hn0 : n3 = 0 := by omega
        exact h4 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hPeq7 hn0 hcol

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
