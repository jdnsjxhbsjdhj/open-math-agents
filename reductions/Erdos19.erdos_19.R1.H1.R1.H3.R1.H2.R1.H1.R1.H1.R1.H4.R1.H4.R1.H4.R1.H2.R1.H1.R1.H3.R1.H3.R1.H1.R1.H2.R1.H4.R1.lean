import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
Reduction for `...H1.R1.H2.R1.H4` (`|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6`, `3 ≤ n_3`).
Since `∑_{v ∈ P} d_3(v) ≤ 12` and `∑_{v ∈ Q} d_3(v) = 28 - n_3` with total `36`, we have `n_3 ≤ 4`.
Splits `H4` into `H1` (`n_3 = 3`) and `H2` (`n_3 = 4`).
-/

open Finset

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1

/-- H1: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6`, `n_3 = 3`. -/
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
  P.card = 6 →
  (univ.filter fun v : Fin 13 => d3 v = 3).card = 3 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

/-- H2: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6`, `n_3 = 4`. -/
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
  P.card = 6 →
  (univ.filter fun v : Fin 13 => d3 v = 3).card = 4 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 L L3 d3 P hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 hn3_ge hcol
  let n3 := (univ.filter fun v : Fin 13 => d3 v = 3).card
  by_cases hn3 : n3 = 3
  · exact h1 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 hn3 hcol
  · by_cases hn4 : n3 = 4
    · exact h2 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 hn4 hcol
    · exfalso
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
      have hPQ_disj : Disjoint P Q :=
        disjoint_filter.mpr fun v _ h1 h2 => by omega
      have hPQ_union : P ∪ Q = univ := by
        ext v; simp only [P, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
      have hQ7 : Q.card = 7 := by
        have h := card_union_of_disjoint hPQ_disj
        rw [hPQ_union, card_univ, Fintype.card_fin, hP6] at h; omega
      have hsumP_le : ∑ v ∈ P, d3 v ≤ 12 := by
        calc ∑ v ∈ P, d3 v ≤ ∑ _v ∈ P, 2 := sum_le_sum fun v hv => (mem_filter.mp hv).2
          _ = 12 := by rw [sum_const, smul_eq_mul, hP6]
      have hsumQ : ∑ v ∈ Q, d3 v + n3 = 28 := by
        have h1 : ∑ v ∈ Q, (d3 v + if d3 v = 3 then 1 else 0) = ∑ _v ∈ Q, 4 := by
          refine sum_congr rfl fun v hv => ?_
          have h3 := (mem_filter.mp hv).2; have h4 := hd4 v; split_ifs <;> omega
        rw [sum_add_distrib, sum_const, smul_eq_mul, hQ7] at h1
        have h2 : ∑ v ∈ Q, (if d3 v = 3 then 1 else 0) = n3 := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          have hfeq : Q.filter (fun v : Fin 13 => d3 v = 3) = univ.filter (fun v : Fin 13 => d3 v = 3) := by
            ext v; simp only [Q, mem_filter, mem_univ, true_and]; omega
          rw [hfeq]
        omega
      have hsum_split : ∑ v ∈ P, d3 v + ∑ v ∈ Q, d3 v = 36 := by
        rw [← sum_union hPQ_disj, hPQ_union, hsum36]
      have hn3_ge' : 3 ≤ n3 := hn3_ge
      omega

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
