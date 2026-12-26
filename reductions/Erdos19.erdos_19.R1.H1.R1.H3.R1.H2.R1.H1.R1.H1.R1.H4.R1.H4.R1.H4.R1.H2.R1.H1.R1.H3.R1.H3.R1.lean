import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1` (`n = 13`, `n_4 = 0`, `Δ_3 = 4`, `¬ K_7 ∧ ¬ 3STAR`)

Applies Tutte's theorem (`SimpleGraph.exists_isTutteViolator`) to the disjointness graph
`H = G(L_3)^c` (padded with `2` apexes for `|L_3| = 12` and `1` apex for `|L_3| = 13`) to
obtain either:
- an `STS(9)` configuration (`4` disjoint parallel classes of `3` triples each, plus an optional
  disjoint 13th triple), closed directly via an explicit `k = 4` precover; or
- a proper `7`-coloring with exact class weights `[6, 6, 6, 6, 6, 3, 3]` (for `|L_3| = 12`) or
  `[6, 6, 6, 6, 6, 6, 3]` (for `|L_3| = 13`).

Also closes the `|L_3| = 13`, `n_0 ≥ 3` (`3` isolated vertices) regime directly via an explicit
`k = 7` precover, leaving two clean sub-leaves:
- `H1`: `|L_3| = 12`, `Δ_3 = 4`, with a `[6, 6, 6, 6, 6, 3, 3]` `7`-coloring;
- `H2`: `|L_3| = 13`, `Δ_3 = 4`, `n_0 ≤ 2`, with a `[6, 6, 6, 6, 6, 6, 3]` `7`-coloring.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1

open Finset
open scoped Classical

/-- H1: `|L_3| = 12`, `Δ_3 = 4`, `¬ K_7 ∧ ¬ 3STAR`, with `[6,6,6,6,6,3,3]` `7`-coloring. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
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
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 12 →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

/-- H2: `|L_3| = 13`, `Δ_3 = 4`, `n_0 ≤ 2`, `¬ K_7 ∧ ¬ 3STAR`, with `[6,6,6,6,6,6,3]` `7`-coloring. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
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
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 13 →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card = 0).card ≤ 2 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)) →
  False

section

open E19BatchAEngine

private lemma card3_of_L3 (L : Finset (Finset (Fin 13))) (hb3 : ∀ b ∈ L, b.card ≤ 3) :
    ∀ b ∈ L.filter (fun b => 3 ≤ b.card), b.card = 3 := fun b hb => by
  have h1 := (mem_filter.mp hb).1
  have h2 := (mem_filter.mp hb).2
  have h3 := hb3 b h1
  omega

private lemma inter_cnt_le_9 (L3 : Finset (Finset (Fin 13)))
    (hc3 : ∀ b ∈ L3, b.card = 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (a : Finset (Fin 13)) (ha : a ∈ L3) :
    ((L3.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ 9 := by
  have hsub : (L3.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
      a.biUnion fun v => (L3.filter fun b => v ∈ b).erase a := by
    intro b hb
    have hba := (mem_erase.mp (mem_filter.mp hb).1).1
    have hbL := (mem_erase.mp (mem_filter.mp hb).1).2
    obtain ⟨v, hv⟩ := (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_erase.mpr ⟨hba, mem_filter.mpr ⟨hbL, (mem_inter.mp hv).2⟩⟩⟩
  calc ((L3.erase a).filter fun b => (a ∩ b).Nonempty).card
      ≤ (a.biUnion fun v => (L3.filter fun b => v ∈ b).erase a).card := card_le_card hsub
    _ ≤ ∑ v ∈ a, ((L3.filter fun b => v ∈ b).erase a).card := card_biUnion_le
    _ ≤ ∑ _v ∈ a, 3 := sum_le_sum fun v hv => by
          rw [card_erase_of_mem (mem_filter.mpr ⟨ha, hv⟩)]
          have := hd4 v; omega
    _ = 9 := by rw [sum_const, smul_eq_mul, hc3 a ha]

private lemma disj_cnt_ge (L3 : Finset (Finset (Fin 13)))
    (hc3 : ∀ b ∈ L3, b.card = 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (a : Finset (Fin 13)) (ha : a ∈ L3) :
    L3.card - 10 ≤ (L3.filter fun b => Disjoint a b).card := by
  have hnot : a ∉ L3.filter (fun b => Disjoint a b) := fun h => by
    have hd := (mem_filter.mp h).2
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 a ha]; omega : 0 < a.card)
    exact Finset.disjoint_left.mp hd hv hv
  have heq : (L3.erase a).filter (fun b => Disjoint a b) = L3.filter (fun b => Disjoint a b) := by
    ext b; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hb⟩, hd⟩; exact ⟨hb, hd⟩
    · rintro ⟨hb, hd⟩; exact ⟨⟨fun h => hnot (by subst h; exact mem_filter.mpr ⟨hb, hd⟩), hb⟩, hd⟩
  have hsp := card_filter_add_card_filter_not (s := L3.erase a) (p := fun b => Disjoint a b)
  have hnd : (L3.erase a).filter (fun b => ¬ Disjoint a b) =
      (L3.erase a).filter (fun b => (a ∩ b).Nonempty) := by
    ext b; simp only [mem_filter, not_disjoint_iff, Finset.Nonempty, mem_inter]
  rw [heq, hnd, card_erase_of_mem ha] at hsp
  have hle := inter_cnt_le_9 L3 hc3 hd4 a ha
  omega

/-- If `a ∈ L3` intersects 9 other triples of `L3` under `Δ_3 ≤ 4`, every `v ∈ a` has `d_3(v) = 4`. -/
private lemma deg_eq_4_of_inter_eq_9 (L3 : Finset (Finset (Fin 13)))
    (hc3 : ∀ b ∈ L3, b.card = 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (a : Finset (Fin 13)) (ha : a ∈ L3)
    (h9 : 9 ≤ ((L3.erase a).filter fun b => (a ∩ b).Nonempty).card) :
    ∀ v ∈ a, (L3.filter fun b => v ∈ b).card = 4 := by
  intro v hv
  have hsub : (L3.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
      a.biUnion fun x => (L3.filter fun b => x ∈ b).erase a := by
    intro b hb
    have hba := (mem_erase.mp (mem_filter.mp hb).1).1
    have hbL := (mem_erase.mp (mem_filter.mp hb).1).2
    obtain ⟨x, hx⟩ := (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_erase.mpr ⟨hba, mem_filter.mpr ⟨hbL, (mem_inter.mp hx).2⟩⟩⟩
  have hsum9 : 9 ≤ ∑ x ∈ a, ((L3.filter fun b => x ∈ b).erase a).card :=
    h9.trans ((card_le_card hsub).trans card_biUnion_le)
  have hle3 : ∀ x ∈ a, ((L3.filter fun b => x ∈ b).erase a).card ≤ 3 := fun x hx => by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ha, hx⟩)]; have := hd4 x; omega
  have hrest : ∑ x ∈ a.erase v, ((L3.filter fun b => x ∈ b).erase a).card ≤ 6 := by
    calc _ ≤ ∑ _x ∈ a.erase v, 3 := sum_le_sum fun x hx => hle3 x (mem_of_mem_erase hx)
      _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hc3 a ha]
  rw [← add_sum_erase a _ hv, card_erase_of_mem (mem_filter.mpr ⟨ha, hv⟩)] at hsum9
  have := hd4 v; omega

/-- Four pairwise-intersecting triples in a linear space whose union has size `≤ 8` actually have union size `≤ 7`. -/
private lemma four_clique_union_le_7 (A : Finset (Finset (Fin 13)))
    (hA4 : A.card = 4)
    (hc3 : ∀ a ∈ A, a.card = 3)
    (hlin : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).card ≤ 1)
    (hclq : ∀ a ∈ A, ∀ b ∈ A, (a ∩ b).Nonempty)
    (hU8 : (A.biUnion id).card ≤ 8) :
    (A.biUnion id).card ≤ 7 := by
  obtain ⟨a1, ha1, a2, ha2, h12⟩ := one_lt_card.mp (by omega : 1 < A.card)
  have hA_er12 : ((A.erase a1).erase a2).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, ha2⟩), card_erase_of_mem ha1, hA4]
  obtain ⟨a3, ha3', a4, ha4', h34⟩ := one_lt_card.mp (by omega : 1 < ((A.erase a1).erase a2).card)
  have ha3 : a3 ∈ A := mem_of_mem_erase (mem_of_mem_erase ha3')
  have ha4 : a4 ∈ A := mem_of_mem_erase (mem_of_mem_erase ha4')
  have h31 : a3 ≠ a1 := (mem_erase.mp (mem_of_mem_erase ha3')).1
  have h32 : a3 ≠ a2 := (mem_erase.mp ha3').1
  have h41 : a4 ≠ a1 := (mem_erase.mp (mem_of_mem_erase ha4')).1
  have h42 : a4 ≠ a2 := (mem_erase.mp ha4').1
  have hA_eq : A = {a1, a2, a3, a4} := (eq_of_subset_of_card_le
    (insert_subset ha1 (insert_subset ha2 (insert_subset ha3 (singleton_subset_iff.mpr ha4))))
    (by rw [card_insert_of_notMem (by simp [h12, h31.symm, h41.symm]),
            card_insert_of_notMem (by simp [h32.symm, h42.symm]),
            card_pair h34, hA4])).symm
  have hU_eq : A.biUnion id = a1 ∪ a2 ∪ a3 ∪ a4 := by
    rw [hA_eq]; ext x; simp [mem_union]
  rw [hU_eq] at hU8 ⊢
  obtain ⟨p, hp⟩ := hclq a1 ha1 a2 ha2
  have hp1 : p ∈ a1 := (mem_inter.mp hp).1
  have hp2 : p ∈ a2 := (mem_inter.mp hp).2
  have h12_inter : a1 ∩ a2 = {p} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr hp) (by rw [card_singleton]; exact hlin a1 ha1 a2 ha2 h12)).symm
  have h12_card : (a1 ∪ a2).card = 5 := by
    have := card_union_add_card_inter a1 a2; rw [hc3 a1 ha1, hc3 a2 ha2, h12_inter, card_singleton] at this; omega
  by_cases hp3 : p ∈ a3
  · have h3_inter : a3 ∩ (a1 ∪ a2) = {p} := by
      have hsub : a3 ∩ (a1 ∪ a2) = (a3 ∩ a1) ∪ (a3 ∩ a2) := inter_union_distrib_left a3 a1 a2
      have h31i : a3 ∩ a1 = {p} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp3, hp1⟩)) (by rw [card_singleton]; exact hlin a3 ha3 a1 ha1 h31)).symm
      have h32i : a3 ∩ a2 = {p} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp3, hp2⟩)) (by rw [card_singleton]; exact hlin a3 ha3 a2 ha2 h32)).symm
      rw [hsub, h31i, h32i, union_idempotent]
    have h123_card : (a1 ∪ a2 ∪ a3).card = 7 := by
      have := card_union_add_card_inter (a1 ∪ a2) a3
      rw [inter_comm, h3_inter, card_singleton, h12_card, hc3 a3 ha3] at this; omega
    by_cases hp4 : p ∈ a4
    · have h4_inter : a4 ∩ (a1 ∪ a2 ∪ a3) = {p} := by
        have h41i : a4 ∩ a1 = {p} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp4, hp1⟩)) (by rw [card_singleton]; exact hlin a4 ha4 a1 ha1 h41)).symm
        have h42i : a4 ∩ a2 = {p} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp4, hp2⟩)) (by rw [card_singleton]; exact hlin a4 ha4 a2 ha2 h42)).symm
        have h43i : a4 ∩ a3 = {p} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp4, hp3⟩)) (by rw [card_singleton]; exact hlin a4 ha4 a3 ha3 h34.symm)).symm
        rw [inter_union_distrib_left, inter_union_distrib_left, h41i, h42i, h43i, union_idempotent, union_idempotent]
      have := card_union_add_card_inter (a1 ∪ a2 ∪ a3) a4
      rw [inter_comm, h4_inter, card_singleton, h123_card, hc3 a4 ha4] at this; omega
    · obtain ⟨x1, hx1⟩ := hclq a4 ha4 a1 ha1
      obtain ⟨x2, hx2⟩ := hclq a4 ha4 a2 ha2
      obtain ⟨x3, hx3⟩ := hclq a4 ha4 a3 ha3
      have hx1p : x1 ≠ p := fun h => hp4 (h ▸ (mem_inter.mp hx1).1)
      have hx2p : x2 ≠ p := fun h => hp4 (h ▸ (mem_inter.mp hx2).1)
      have hx3p : x3 ≠ p := fun h => hp4 (h ▸ (mem_inter.mp hx3).1)
      have hx12 : x1 ≠ x2 := fun h => hx1p (mem_singleton.mp (h12_inter ▸ mem_inter.mpr ⟨(mem_inter.mp hx1).2, h ▸ (mem_inter.mp hx2).2⟩))
      have hx13 : x1 ≠ x3 := fun h => by
        have h31i : a3 ∩ a1 = {p} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp3, hp1⟩)) (by rw [card_singleton]; exact hlin a3 ha3 a1 ha1 h31)).symm
        exact hx1p (mem_singleton.mp (h31i ▸ mem_inter.mpr ⟨h ▸ (mem_inter.mp hx3).2, (mem_inter.mp hx1).2⟩))
      have hx23 : x2 ≠ x3 := fun h => by
        have h32i : a3 ∩ a2 = {p} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp3, hp2⟩)) (by rw [card_singleton]; exact hlin a3 ha3 a2 ha2 h32)).symm
        exact hx2p (mem_singleton.mp (h32i ▸ mem_inter.mpr ⟨h ▸ (mem_inter.mp hx3).2, (mem_inter.mp hx2).2⟩))
      have hsub : ({x1, x2, x3} : Finset (Fin 13)) ⊆ a4 ∩ (a1 ∪ a2 ∪ a3) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_inter.mpr ⟨(mem_inter.mp hx1).1, mem_union_left _ (mem_union_left _ (mem_inter.mp hx1).2)⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp hx2).1, mem_union_left _ (mem_union_right _ (mem_inter.mp hx2).2)⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp hx3).1, mem_union_right _ (mem_inter.mp hx3).2⟩
      have hge3 : 3 ≤ (a4 ∩ (a1 ∪ a2 ∪ a3)).card := by
        calc 3 = ({x1, x2, x3} : Finset (Fin 13)).card := by
              rw [card_insert_of_notMem (by simp [hx12, hx13]), card_pair hx23]
          _ ≤ (a4 ∩ (a1 ∪ a2 ∪ a3)).card := card_le_card hsub
      have := card_union_add_card_inter (a1 ∪ a2 ∪ a3) a4
      rw [inter_comm, h123_card, hc3 a4 ha4] at this; omega
  · obtain ⟨y1, hy1⟩ := hclq a3 ha3 a1 ha1
    obtain ⟨y2, hy2⟩ := hclq a3 ha3 a2 ha2
    have hy12 : y1 ≠ y2 := fun h => hp3 (by
      have := mem_singleton.mp (h12_inter ▸ mem_inter.mpr ⟨(mem_inter.mp hy1).2, h ▸ (mem_inter.mp hy2).2⟩)
      exact this ▸ (mem_inter.mp hy1).1)
    have hge2 : 2 ≤ (a3 ∩ (a1 ∪ a2)).card := by
      have hsub : ({y1, y2} : Finset (Fin 13)) ⊆ a3 ∩ (a1 ∪ a2) :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hy1).1, mem_union_left _ (mem_inter.mp hy1).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hy2).1, mem_union_right _ (mem_inter.mp hy2).2⟩))
      calc 2 = ({y1, y2} : Finset (Fin 13)).card := (card_pair hy12).symm
        _ ≤ (a3 ∩ (a1 ∪ a2)).card := card_le_card hsub
    have h123_le6 : (a1 ∪ a2 ∪ a3).card ≤ 6 := by
      have := card_union_add_card_inter (a1 ∪ a2) a3
      rw [inter_comm, h12_card, hc3 a3 ha3] at this; omega
    -- Show a4 meets a1 ∪ a2 ∪ a3 in ≥ 2 points (no single point hits all three of a1, a2, a3!)
    obtain ⟨z1, hz1⟩ := hclq a4 ha4 a1 ha1
    obtain ⟨z2, hz2⟩ := hclq a4 ha4 a2 ha2
    obtain ⟨z3, hz3⟩ := hclq a4 ha4 a3 ha3
    have h4_ge2 : 2 ≤ (a4 ∩ (a1 ∪ a2 ∪ a3)).card := by
      by_cases hz12 : z1 = z2
      · have hz1p : z1 = p := mem_singleton.mp (h12_inter ▸ mem_inter.mpr ⟨(mem_inter.mp hz1).2, hz12 ▸ (mem_inter.mp hz2).2⟩)
        have hz13 : z1 ≠ z3 := fun h => hp3 (hz1p ▸ h ▸ (mem_inter.mp hz3).2)
        have hsub : ({z1, z3} : Finset (Fin 13)) ⊆ a4 ∩ (a1 ∪ a2 ∪ a3) :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp hz1).1, mem_union_left _ (mem_union_left _ (mem_inter.mp hz1).2)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hz3).1, mem_union_right _ (mem_inter.mp hz3).2⟩))
        calc 2 = ({z1, z3} : Finset (Fin 13)).card := (card_pair hz13).symm
          _ ≤ (a4 ∩ (a1 ∪ a2 ∪ a3)).card := card_le_card hsub
      · have hsub : ({z1, z2} : Finset (Fin 13)) ⊆ a4 ∩ (a1 ∪ a2 ∪ a3) :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp hz1).1, mem_union_left _ (mem_union_left _ (mem_inter.mp hz1).2)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hz2).1, mem_union_left _ (mem_union_right _ (mem_inter.mp hz2).2)⟩))
        calc 2 = ({z1, z2} : Finset (Fin 13)).card := (card_pair hz12).symm
          _ ≤ (a4 ∩ (a1 ∪ a2 ∪ a3)).card := card_le_card hsub
    have := card_union_add_card_inter (a1 ∪ a2 ∪ a3) a4
    rw [inter_comm, hc3 a4 ha4] at this; omega

/-- Four singleton components in `H - S` (`|L3 \ S| = 10`, `|S| ≥ 2`) are impossible under `Δ_3 ≤ 4`. -/
private lemma four_singletons_impossible (L3 : Finset (Finset (Fin 13)))
    (hc3 : ∀ b ∈ L3, b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (S A : Finset (Finset (Fin 13)))
    (hSL : S ⊆ L3) (hS_ge2 : 2 ≤ S.card) (hrem10 : (L3 \ S).card = 10)
    (hAsub : A ⊆ L3 \ S) (hA4 : A.card = 4)
    (hAdisjS : ∀ a ∈ A, ∀ s ∈ S, Disjoint a s)
    (hAhitR : ∀ a ∈ A, ∀ b ∈ L3 \ S, b ≠ a → (a ∩ b).Nonempty) :
    False := by
  have hAL : A ⊆ L3 := hAsub.trans sdiff_subset
  let UA : Finset (Fin 13) := A.biUnion id
  have hUS_ge5 : 5 ≤ (S.biUnion id).card := by
    obtain ⟨s1, hs1, s2, hs2, h12⟩ := one_lt_card.mp (by omega : 1 < S.card)
    have hsub : s1 ∪ s2 ⊆ S.biUnion id := union_subset
      (fun x hx => mem_biUnion.mpr ⟨s1, hs1, hx⟩) (fun x hx => mem_biUnion.mpr ⟨s2, hs2, hx⟩)
    have h12c := card_union_add_card_inter s1 s2
    have hle := hlin s1 (hSL hs1) s2 (hSL hs2) h12
    rw [hc3 s1 (hSL hs1), hc3 s2 (hSL hs2)] at h12c
    exact (by omega : 5 ≤ (s1 ∪ s2).card).trans (card_le_card hsub)
  have hdisj_UA_US : Disjoint UA (S.biUnion id) := Finset.disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp h1
    obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp h2
    exact Finset.disjoint_left.mp (hAdisjS a ha s hs) hxa hxs
  have hUA_le8 : UA.card ≤ 8 := by
    have hu := card_union_of_disjoint hdisj_UA_US
    have h13 : (UA ∪ S.biUnion id).card ≤ 13 := by
      calc (UA ∪ S.biUnion id).card ≤ (univ : Finset (Fin 13)).card := card_le_card (subset_univ _)
        _ = 13 := by simp
    omega
  have hUA_ge5 : 5 ≤ UA.card := by
    obtain ⟨a1, ha1, a2, ha2, h12⟩ := one_lt_card.mp (by omega : 1 < A.card)
    have hsub : a1 ∪ a2 ⊆ UA := union_subset
      (fun x hx => mem_biUnion.mpr ⟨a1, ha1, hx⟩) (fun x hx => mem_biUnion.mpr ⟨a2, ha2, hx⟩)
    have h12c := card_union_add_card_inter a1 a2
    have hle := hlin a1 (hAL ha1) a2 (hAL ha2) h12
    rw [hc3 a1 (hAL ha1), hc3 a2 (hAL ha2)] at h12c
    exact (by omega : 5 ≤ (a1 ∪ a2).card).trans (card_le_card hsub)
  have hUA_le7 : UA.card ≤ 7 := four_clique_union_le_7 A hA4 (fun a ha => hc3 a (hAL ha))
    (fun a ha b hb => hlin a (hAL ha) b (hAL hb))
    (fun a ha b hb => by
      by_cases hab : b = a
      · subst hab; rw [inter_self]; exact card_pos.mp (by rw [hc3 b (hAL hb)]; omega)
      · exact hAhitR a ha b (hAsub hb) hab)
    hUA_le8
  have hdegUA : ∀ v ∈ UA, (L3.filter fun b => v ∈ b).card = 4 := fun v hv => by
    obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv
    have h9 : 9 ≤ ((L3.erase a).filter fun b => (a ∩ b).Nonempty).card := by
      have hsub : (L3 \ S).erase a ⊆ (L3.erase a).filter fun b => (a ∩ b).Nonempty := fun b hb =>
        mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hb).1, (mem_sdiff.mp (mem_erase.mp hb).2).1⟩,
          hAhitR a ha b (mem_erase.mp hb).2 (mem_erase.mp hb).1⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem (hAsub ha), hrem10] at hc; exact hc
    exact deg_eq_4_of_inter_eq_9 L3 hc3 hd4 a (hAL ha) h9 v hva
  -- Double-count incidences of L3 \ S in UA
  have hinc : 4 * UA.card = ∑ t ∈ L3 \ S, (t ∩ UA).card := by
    have h1 : 4 * UA.card = ∑ v ∈ UA, (L3.filter fun b => v ∈ b).card := by
      rw [sum_congr rfl hdegUA, sum_const, smul_eq_mul, mul_comm]
    have h2 : ∀ v ∈ UA, (L3.filter fun b => v ∈ b).card = ((L3 \ S).filter fun b => v ∈ b).card := fun v hv => by
      congr 1; ext b; simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hbL, hvb⟩
        refine ⟨⟨hbL, fun hbS => ?_⟩, hvb⟩
        exact Finset.disjoint_left.mp hdisj_UA_US hv (mem_biUnion.mpr ⟨b, hbS, hvb⟩)
      · rintro ⟨⟨hbL, _⟩, hvb⟩; exact ⟨hbL, hvb⟩
    rw [h1, sum_congr rfl h2]
    calc ∑ v ∈ UA, ((L3 \ S).filter fun b => v ∈ b).card
        = ∑ v ∈ UA, ∑ t ∈ L3 \ S, if v ∈ t then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
      _ = ∑ t ∈ L3 \ S, ∑ v ∈ UA, if v ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ L3 \ S, (t ∩ UA).card := sum_congr rfl fun t _ => by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
  -- Pair counting inside UA: ∑_{t ∈ L3 \ S} (t ∩ UA).card.choose 2 ≤ UA.card.choose 2
  have hpairs : ∑ t ∈ L3 \ S, (t ∩ UA).card.choose 2 ≤ UA.card.choose 2 := by
    have hpw : ((L3 \ S : Finset (Finset (Fin 13))) : Set (Finset (Fin 13))).PairwiseDisjoint
        (fun t => (t ∩ UA).powersetCard 2) := fun t1 h1 t2 h2 hne =>
      Finset.disjoint_left.mpr fun p hp1 hp2 => by
        have h1' := mem_powersetCard.mp hp1
        have h2' := mem_powersetCard.mp hp2
        have hsub : p ⊆ t1 ∩ t2 := subset_inter (h1'.1.trans inter_subset_left) (h2'.1.trans inter_subset_left)
        have hle := (card_le_card hsub).trans (hlin t1 (mem_sdiff.mp h1).1 t2 (mem_sdiff.mp h2).1 hne)
        rw [h1'.2] at hle; omega
    have hsub : (L3 \ S).biUnion (fun t => (t ∩ UA).powersetCard 2) ⊆ UA.powersetCard 2 :=
      biUnion_subset.mpr fun t _ => powersetCard_mono inter_subset_right
    calc ∑ t ∈ L3 \ S, (t ∩ UA).card.choose 2
        = ∑ t ∈ L3 \ S, ((t ∩ UA).powersetCard 2).card := sum_congr rfl fun t _ => (card_powersetCard 2 _).symm
      _ = ((L3 \ S).biUnion (fun t => (t ∩ UA).powersetCard 2)).card := (card_biUnion hpw).symm
      _ ≤ (UA.powersetCard 2).card := card_le_card hsub
      _ = UA.card.choose 2 := card_powersetCard 2 UA
  -- Pointwise bound: c ≤ c.choose 2 + (if t ∈ A then 0 else 1)
  have hpt : ∀ t ∈ L3 \ S, (t ∩ UA).card ≤ (t ∩ UA).card.choose 2 + if t ∈ A then 0 else 1 := fun t ht => by
    by_cases htA : t ∈ A
    · rw [if_pos htA]
      have hsub : t ⊆ UA := fun x hx => mem_biUnion.mpr ⟨t, htA, hx⟩
      rw [inter_eq_left.mpr hsub, hc3 t (hAL htA)]; decide
    · rw [if_neg htA]
      have hle3 : (t ∩ UA).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (hc3 t (mem_sdiff.mp ht).1))
      interval_cases (t ∩ UA).card <;> decide
  have hsum_le : ∑ t ∈ L3 \ S, (t ∩ UA).card ≤
      (∑ t ∈ L3 \ S, (t ∩ UA).card.choose 2) + ((L3 \ S) \ A).card := by
    calc ∑ t ∈ L3 \ S, (t ∩ UA).card
        ≤ ∑ t ∈ L3 \ S, ((t ∩ UA).card.choose 2 + if t ∈ A then 0 else 1) := sum_le_sum hpt
      _ = (∑ t ∈ L3 \ S, (t ∩ UA).card.choose 2) + ∑ t ∈ L3 \ S, if t ∈ A then 0 else 1 := sum_add_distrib
      _ = (∑ t ∈ L3 \ S, (t ∩ UA).card.choose 2) + ((L3 \ S) \ A).card := by
            congr 1; rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]
            congr 1; ext t; simp [mem_filter, mem_sdiff]
  have hsd6 : ((L3 \ S) \ A).card = 6 := by rw [card_sdiff_of_subset hAsub, hrem10, hA4]
  have hfin : 4 * UA.card ≤ UA.card.choose 2 + 6 := by omega
  have hUA_cases : UA.card = 5 ∨ UA.card = 6 ∨ UA.card = 7 := by omega
  rcases hUA_cases with h5 | h6 | h7
  · rw [h5] at hfin; exact absurd hfin (by decide)
  · rw [h6] at hfin; exact absurd hfin (by decide)
  · rw [h7] at hfin; exact absurd hfin (by decide)

/-- Explicit `k = 4` closer when `L3` contains an `STS(9)` (`4` parallel classes of `3` triples each,
with every pair of triples from distinct classes intersecting). Handles both `|L3| = 12` and `|L3| = 13`. -/
private lemma close_sts9_k4 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hle13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (C : Fin 4 → Finset (Finset (Fin 13)))
    (hCsub : ∀ i, C i ⊆ L.filter fun b => 3 ≤ b.card)
    (hC3 : ∀ i, (C i).card = 3)
    (hCdisj : ∀ i, ∀ a ∈ C i, ∀ b ∈ C i, a ≠ b → Disjoint a b)
    (hChit : ∀ i j, i ≠ j → ∀ a ∈ C i, ∀ b ∈ C j, (a ∩ b).Nonempty) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have hc3 : ∀ b ∈ L3, b.card = 3 := card3_of_L3 L hb3
  -- Pairwise disjointness of C 0..3 as sets of triples
  have hC_pdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (C i) (C j) := fun i j hij =>
    Finset.disjoint_left.mpr fun a ha1 ha2 => by
      obtain ⟨b, hb'⟩ := card_pos.mp (by rw [card_erase_of_mem ha1, hC3 i]; omega : 0 < ((C i).erase a).card)
      have hab : b ≠ a := (mem_erase.mp hb').1
      have hb : b ∈ C i := (mem_erase.mp hb').2
      have h1 := hCdisj i a ha1 b hb hab.symm
      obtain ⟨v, hv⟩ := hChit i j hij b hb a ha2
      exact Finset.disjoint_left.mp h1 (mem_inter.mp hv).2 (mem_inter.mp hv).1
  let P : Finset (Fin 13) := (C 0).biUnion id
  have hP9 : P.card = 9 := by
    dsimp only [P]
    rw [card_biUnion (s := C 0) (t := id) (fun a ha b hb hne => hCdisj 0 a ha b hb hne)]
    calc ∑ a ∈ C 0, a.card = ∑ _a ∈ C 0, 3 := sum_congr rfl fun a ha => hc3 a (hCsub 0 ha)
      _ = 9 := by rw [sum_const, smul_eq_mul, hC3 0]
  -- Every triple in C i (i ≠ 0) is contained in P (hits all 3 disjoint triples of C 0!)
  have hCinP : ∀ i : Fin 4, ∀ t ∈ C i, t ⊆ P := fun i t ht => by
    by_cases hi0 : i = 0
    · subst hi0; exact fun v hv => mem_biUnion.mpr ⟨t, ht, hv⟩
    · have hmap : ∀ a ∈ C 0, ∃ v ∈ t, v ∈ a := fun a ha => by
        obtain ⟨v, hv⟩ := hChit i 0 hi0 t ht a ha; exact ⟨v, (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
      have hinj : Set.InjOn (fun a => if h : a ∈ C 0 then (hmap a h).choose else (0 : Fin 13)) (C 0 : Set (Finset (Fin 13))) := by
        intro a1 h1 a2 h2 heq
        have h1' : a1 ∈ C 0 := mem_coe.mp h1; have h2' : a2 ∈ C 0 := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        exact Finset.disjoint_left.mp (hCdisj 0 a1 h1' a2 h2' hne)
          (hmap a1 h1').choose_spec.2 (heq ▸ (hmap a2 h2').choose_spec.2)
      have hle : 3 ≤ (t ∩ P).card := by
        rw [← hC3 0]
        refine card_le_card_of_injOn (fun a => if h : a ∈ C 0 then (hmap a h).choose else 0)
          (fun a ha => by
            have ha' : a ∈ C 0 := mem_coe.mp ha
            dsimp only; rw [dif_pos ha']
            exact mem_coe.mpr (mem_inter.mpr ⟨(hmap a ha').choose_spec.1, mem_biUnion.mpr ⟨a, ha', (hmap a ha').choose_spec.2⟩⟩))
          hinj
      have heq : t ∩ P = t := eq_of_subset_of_card_le inter_subset_left (by rw [hc3 t (hCsub i ht)]; exact hle)
      exact heq ▸ inter_subset_right
  let U12 : Finset (Finset (Fin 13)) := Finset.univ.biUnion C
  have hU12_sub : U12 ⊆ L3 := biUnion_subset.mpr fun i _ => hCsub i
  have hU12_12 : U12.card = 12 := by
    rw [card_biUnion (fun i _ j _ hij => hC_pdisj i j hij)]
    calc ∑ i : Fin 4, (C i).card = ∑ _i : Fin 4, 3 := sum_congr rfl fun i _ => hC3 i
      _ = 12 := by simp
  -- Every v ∈ P has degree 4 in U12 (hence in L3!)
  have hP_deg4_U12 : ∀ v ∈ P, (U12.filter fun b => v ∈ b).card = 4 := by
    have hsum36 : ∑ v ∈ P, (U12.filter fun b => v ∈ b).card = 36 := by
      calc ∑ v ∈ P, (U12.filter fun b => v ∈ b).card
          = ∑ v ∈ P, ∑ b ∈ U12, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
        _ = ∑ b ∈ U12, ∑ v ∈ P, if v ∈ b then 1 else 0 := sum_comm
        _ = ∑ b ∈ U12, (b ∩ P).card := sum_congr rfl fun b _ => by
              rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
        _ = ∑ b ∈ U12, 3 := sum_congr rfl fun b hb => by
              obtain ⟨i, _, hbi⟩ := mem_biUnion.mp hb
              rw [inter_eq_left.mpr (hCinP i b hbi), hc3 b (hCsub i hbi)]
        _ = 36 := by rw [sum_const, smul_eq_mul, hU12_12]
    have hle4 : ∀ v ∈ P, (U12.filter fun b => v ∈ b).card ≤ 4 := fun v _ =>
      (card_le_card (filter_subset_filter _ hU12_sub)).trans (hd4 v)
    intro v hv
    by_contra hne
    have hlt : (U12.filter fun b => v ∈ b).card < 4 := by have := hle4 v hv; omega
    have hrest : ∑ x ∈ P.erase v, (U12.filter fun b => x ∈ b).card ≤ 32 := by
      calc _ ≤ ∑ _x ∈ P.erase v, 4 := sum_le_sum fun x hx => hle4 x (mem_of_mem_erase hx)
        _ = 32 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hP9]
    rw [← add_sum_erase P _ hv] at hsum36; omega
  have hP_deg4 : ∀ v ∈ P, (L3.filter fun b => v ∈ b).card = 4 := fun v hv => by
    have h1 := hP_deg4_U12 v hv
    have h2 := card_le_card (filter_subset_filter (fun b => v ∈ b) hU12_sub)
    have h3 : (L3.filter fun b => v ∈ b).card ≤ 4 := hd4 v
    omega
  -- Any triple in L3 \ U12 is disjoint from P!
  have hrem_disjP : ∀ t ∈ L3 \ U12, Disjoint t P := fun t ht =>
    Finset.disjoint_left.mpr fun v hvt hvP => by
      have h1 : insert t (U12.filter fun b => v ∈ b) ⊆ L3.filter fun b => v ∈ b := by
        intro b hb; rcases mem_insert.mp hb with rfl | hb'
        · exact mem_filter.mpr ⟨(mem_sdiff.mp ht).1, hvt⟩
        · exact mem_filter.mpr ⟨hU12_sub (mem_filter.mp hb').1, (mem_filter.mp hb').2⟩
      have hnot : t ∉ U12.filter (fun b => v ∈ b) := fun h => (mem_sdiff.mp ht).2 (mem_filter.mp h).1
      have hc := (card_le_card h1).trans (hd4 v)
      rw [card_insert_of_notMem hnot, hP_deg4_U12 v hvP] at hc; omega
  let Q : Finset (Fin 13) := Finset.univ \ P
  have hQ4 : Q.card = 4 := by rw [card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_fin, hP9]
  obtain ⟨M, hML, hL3M, _, hMno⟩ := hMcore
  -- Helper: any pair {x, y} in Q not in any triple of L3 belongs to M (and L) as a 2-edge!
  -- Wait: actually hMno only requires M.filter (card = 2) \ biUnion N, and N can contain ANY 2-sets in L!
  -- Wait: N c only needs disjointness from A.1 and pairwise disjointness; we don't even need N c ⊆ M!
  -- Wait: to reduce (M.filter (card = 2 ∧ v ∈ e) \ biUnion N).card, we need the edges of N c to be IN L (and if they are in M, they subtract from M; if not in M, M already had ≤ d_2(v) - 1!).
  -- Check: for any edge e ∈ L with e.card = 2, (M.filter (e.card = 2 ∧ v ∈ e) \ biUnion N) ⊆ (L.filter (e.card = 2 ∧ v ∈ e) \ biUnion N)!
  have hdeg_le : ∀ (N : Fin 4 → Finset (Finset (Fin 13))) (v : Fin 13),
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card := fun N v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  -- Build c3 : ↑L3 → Fin 4: map each t ∈ C i to i, and any extra t ∈ L3 \ U12 (at most 1!) to 0!
  let c3 : ↑L3 → Fin 4 := fun A =>
    if h : ∃ i : Fin 4, A.1 ∈ C i then h.choose else 0
  have hc3_Ci : ∀ (i : Fin 4) (A : ↑L3), A.1 ∈ C i → c3 A = i := fun i A hAi => by
    have hex : ∃ j : Fin 4, A.1 ∈ C j := ⟨i, hAi⟩
    dsimp only [c3]; rw [dif_pos hex]
    by_contra hne
    exact Finset.disjoint_left.mp (hC_pdisj _ _ hne) hex.choose_spec hAi
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hinter => by
    obtain ⟨v0, hv0⟩ := hinter
    by_cases hA : ∃ i, A.1 ∈ C i
    · obtain ⟨i, hi⟩ := hA
      by_cases hB : ∃ j, B.1 ∈ C j
      · obtain ⟨j, hj⟩ := hB
        rw [hc3_Ci i A hi, hc3_Ci j B hj]
        rintro rfl
        exact Finset.disjoint_left.mp (hCdisj i A.1 hi B.1 hj (fun h => hAB (Subtype.ext h)))
          (mem_inter.mp hv0).1 (mem_inter.mp hv0).2
      · push Not at hB
        have hBrem : B.1 ∈ L3 \ U12 := mem_sdiff.mpr ⟨B.2, fun h => by obtain ⟨j, _, hj⟩ := mem_biUnion.mp h; exact hB j hj⟩
        have hdj := (hrem_disjP B.1 hBrem).mono_right (hCinP i A.1 hi)
        exact (Finset.disjoint_left.mp hdj (mem_inter.mp hv0).2 (mem_inter.mp hv0).1).elim
    · push Not at hA
      have hArem : A.1 ∈ L3 \ U12 := mem_sdiff.mpr ⟨A.2, fun h => by obtain ⟨i, _, hi⟩ := mem_biUnion.mp h; exact hA i hi⟩
      by_cases hB : ∃ j, B.1 ∈ C j
      · obtain ⟨j, hj⟩ := hB
        have hdj := (hrem_disjP A.1 hArem).mono_right (hCinP j B.1 hj)
        exact (Finset.disjoint_left.mp hdj (mem_inter.mp hv0).1 (mem_inter.mp hv0).2).elim
      · push Not at hB
        have hBrem : B.1 ∈ L3 \ U12 := mem_sdiff.mpr ⟨B.2, fun h => by obtain ⟨j, _, hj⟩ := mem_biUnion.mp h; exact hB j hj⟩
        have hL13' : L3.card ≤ 13 := hle13
        have hcard_rem : (L3 \ U12).card ≤ 1 := by rw [card_sdiff_of_subset hU12_sub, hU12_12]; omega
        have hpair : ({A.1, B.1} : Finset (Finset (Fin 13))) ⊆ L3 \ U12 :=
          insert_subset hArem (singleton_subset_iff.mpr hBrem)
        have h2 := card_le_card hpair
        rw [card_pair (fun h => hAB (Subtype.ext h))] at h2; omega
  -- Helper: any two distinct x, y ∈ Q not both in L3 \ U12 form an L2-edge {x, y} ∈ L!
  have hpair_L2 : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (∀ t ∈ L3 \ U12, ¬ (x ∈ t ∧ y ∈ t)) → ({x, y} : Finset (Fin 13)) ∈ L := by
    intro x hxQ y hyQ hxy hno
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ e := insert_subset hxe (singleton_subset_iff.mpr hye)
    by_cases he3 : 3 ≤ e.card
    · have heL3 : e ∈ L3 := mem_filter.mpr ⟨heL, he3⟩
      by_cases heU : e ∈ U12
      · obtain ⟨i, _, hei⟩ := mem_biUnion.mp heU
        exact absurd (hCinP i e hei hxe) (mem_sdiff.mp hxQ).2
      · exact absurd ⟨hxe, hye⟩ (hno e (mem_sdiff.mpr ⟨heL3, heU⟩))
    · have he2 : e.card = 2 := by have := hsize e heL; omega
      have heq : ({x, y} : Finset (Fin 13)) = e := eq_of_subset_of_card_le hsub (by rw [card_pair hxy, he2])
      exact heq ▸ heL
  -- Now split on L3 \ U12 empty (|L3|=12) vs singleton {s} (|L3|=13)!
  by_cases hemp : L3 \ U12 = ∅
  · -- Q = {q0, q1, q2, q3}: partition the 6 pairs of Q into 3 matchings N 0, N 1, N 2 (N 3 = ∅)!
    obtain ⟨q0, hq0, hQ3⟩ : ∃ q0 ∈ Q, (Q.erase q0).card = 3 := by
      obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < Q.card)
      exact ⟨q0, hq0, by rw [card_erase_of_mem hq0, hQ4]⟩
    obtain ⟨q1, hq1', hQ2⟩ : ∃ q1 ∈ Q.erase q0, ((Q.erase q0).erase q1).card = 2 := by
      obtain ⟨q1, hq1⟩ := card_pos.mp (by omega : 0 < (Q.erase q0).card)
      exact ⟨q1, hq1, by rw [card_erase_of_mem hq1, hQ3]⟩
    obtain ⟨q2, q3, h23, hQ2eq⟩ := card_eq_two.mp hQ2
    have hq1 : q1 ∈ Q := mem_of_mem_erase hq1'
    have h01 : q0 ≠ q1 := (mem_erase.mp hq1').1.symm
    have hq2' : q2 ∈ (Q.erase q0).erase q1 := hQ2eq.symm ▸ mem_insert_self q2 {q3}
    have hq3' : q3 ∈ (Q.erase q0).erase q1 := hQ2eq.symm ▸ mem_insert_of_mem (mem_singleton_self q3)
    have hq2 : q2 ∈ Q := mem_of_mem_erase (mem_of_mem_erase hq2')
    have hq3 : q3 ∈ Q := mem_of_mem_erase (mem_of_mem_erase hq3')
    have h02 : q0 ≠ q2 := (mem_erase.mp (mem_of_mem_erase hq2')).1.symm
    have h03 : q0 ≠ q3 := (mem_erase.mp (mem_of_mem_erase hq3')).1.symm
    have h12 : q1 ≠ q2 := (mem_erase.mp hq2').1.symm
    have h13 : q1 ≠ q3 := (mem_erase.mp hq3').1.symm
    have hQeq : Q = {q0, q1, q2, q3} := (eq_of_subset_of_card_le
      (insert_subset hq0 (insert_subset hq1 (insert_subset hq2 (singleton_subset_iff.mpr hq3))))
      (by rw [card_insert_of_notMem (by simp [h01, h02, h03]),
              card_insert_of_notMem (by simp [h12, h13]), card_pair h23, hQ4])).symm
    let N : Fin 4 → Finset (Finset (Fin 13)) := fun c =>
      match c.1 with
      | 0 => {{q0, q1}, {q2, q3}}
      | 1 => {{q0, q2}, {q1, q3}}
      | 2 => {{q0, q3}, {q1, q2}}
      | _ => ∅
    have hN_inQ : ∀ c, ∀ e ∈ N c, e ⊆ Q := fun c e he => by
      fin_cases c <;> simp only [N, mem_insert, mem_singleton, notMem_empty] at he
      · rcases he with rfl | rfl <;> (intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      · rcases he with rfl | rfl <;> (intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      · rcases he with rfl | rfl <;> (intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    have hUeq : L3 = U12 := (sdiff_eq_empty_iff_subset.mp hemp).antisymm hU12_sub
    have hN_disjA : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c3 A) → Disjoint A.1 e := fun A e he => by
      have hAU : A.1 ∈ U12 := hUeq ▸ A.2
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hAU
      exact (Finset.disjoint_left.mpr fun x hxP hxQ => (mem_sdiff.mp hxQ).2 hxP).mono (hCinP i A.1 hi) (hN_inQ _ e he)
    have hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun c e1 h1 e2 h2 hne => by
      fin_cases c <;> simp only [N, mem_insert, mem_singleton, notMem_empty] at h1 h2
      · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne
        · exact Finset.disjoint_left.mpr fun x hx1 hx2 => by simp at hx1 hx2; rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
        · exact Finset.disjoint_left.mpr fun x hx1 hx2 => by simp at hx1 hx2; rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
        · exact absurd rfl hne
      · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne
        · exact Finset.disjoint_left.mpr fun x hx1 hx2 => by simp at hx1 hx2; rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
        · exact Finset.disjoint_left.mpr fun x hx1 hx2 => by simp at hx1 hx2; rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
        · exact absurd rfl hne
      · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne
        · exact Finset.disjoint_left.mpr fun x hx1 hx2 => by simp at hx1 hx2; rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
        · exact Finset.disjoint_left.mpr fun x hx1 hx2 => by simp at hx1 hx2; rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
        · exact absurd rfl hne
    have hpair_in_N : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ({x, y} : Finset (Fin 13)) ∈ Finset.univ.biUnion N := by
      intro x hx y hy hxy
      rw [hQeq] at hx hy; simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact mem_biUnion.mpr ⟨0, mem_univ 0, by simp [N]⟩
      · exact mem_biUnion.mpr ⟨1, mem_univ 1, by simp [N]⟩
      · exact mem_biUnion.mpr ⟨2, mem_univ 2, by simp [N]⟩
      · exact mem_biUnion.mpr ⟨0, mem_univ 0, by rw [pair_comm]; simp [N]⟩
      · exact absurd rfl hxy
      · exact mem_biUnion.mpr ⟨2, mem_univ 2, by simp [N]⟩
      · exact mem_biUnion.mpr ⟨1, mem_univ 1, by simp [N]⟩
      · exact mem_biUnion.mpr ⟨1, mem_univ 1, by rw [pair_comm]; simp [N]⟩
      · exact mem_biUnion.mpr ⟨2, mem_univ 2, by rw [pair_comm]; simp [N]⟩
      · exact absurd rfl hxy
      · exact mem_biUnion.mpr ⟨0, mem_univ 0, by simp [N]⟩
      · exact mem_biUnion.mpr ⟨2, mem_univ 2, by rw [pair_comm]; simp [N]⟩
      · exact mem_biUnion.mpr ⟨1, mem_univ 1, by rw [pair_comm]; simp [N]⟩
      · exact mem_biUnion.mpr ⟨0, mem_univ 0, by rw [pair_comm]; simp [N]⟩
      · exact absurd rfl hxy
    have hno_edge_Q : ∀ e ∈ (M.filter fun e => e.card = 2) \ Finset.univ.biUnion N, ¬ e ⊆ Q := fun e he hsubQ => by
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he).1).2
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
      exact (mem_sdiff.mp he).2 (hpair_in_N x (hsubQ (mem_insert_self x {y})) y (hsubQ (mem_insert_of_mem (mem_singleton_self y))) hxy)
    have hdeg_rem : ∀ v : Fin 13, 4 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13 ∧
        (v ∈ P → 4 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card < 13) := fun v => by
      have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
      have hleM := hdeg_le N v
      by_cases hvP : v ∈ P
      · have h4 := hP_deg4 v hvP
        have hsd : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
          card_le_card sdiff_subset
        change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * (L3.filter fun b => v ∈ b).card = 12 at h12
        exact ⟨by omega, fun _ => by omega⟩
      · have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_univ v, hvP⟩
        have hsub3 : (Q.erase v).image (fun w => ({v, w} : Finset (Fin 13))) ⊆
            (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N := by
          intro e he
          obtain ⟨w, hw, rfl⟩ := mem_image.mp he
          have hwv : w ≠ v := (mem_erase.mp hw).1
          have hwQ : w ∈ Q := (mem_erase.mp hw).2
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_L2 v hvQ w hwQ hwv.symm (by simp [hemp]),
            card_pair hwv.symm, mem_insert_self v {w}⟩, hpair_in_N v hvQ w hwQ hwv.symm⟩
        have hinj : Set.InjOn (fun w => ({v, w} : Finset (Fin 13))) (Q.erase v : Set (Fin 13)) := by
          intro w1 h1 w2 h2 heq
          dsimp only at heq
          have h1' := (mem_erase.mp (mem_coe.mp h1)).1
          have hmem : w1 ∈ ({v, w2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self w1)
          simp only [mem_insert, mem_singleton] at hmem; rcases hmem with rfl | rfl
          · exact absurd rfl h1'
          · rfl
        have h3 : 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
          calc 3 = (Q.erase v).card := by rw [card_erase_of_mem hvQ, hQ4]
            _ = ((Q.erase v).image (fun w => ({v, w} : Finset (Fin 13)))).card := (card_image_of_injOn hinj).symm
            _ ≤ _ := card_le_card hsub3
        have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
        exact ⟨by omega, fun h => absurd h hvP⟩
    exact hMno ⟨4, c3, N, hc3_prop, hN_match, hN_disjA, fun v => (hdeg_rem v).1, fun B hB hBne => by
      obtain ⟨x, hxB⟩ := hBne
      refine ⟨x, hxB, ?_⟩
      suffices hempB : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) = ∅ by
        rw [hempB, card_empty]; omega
      refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
      have heM := (mem_filter.mp he).1
      have heB := (mem_filter.mp he).2.2
      have hBQ : B ⊆ Q := fun v hv => mem_sdiff.mpr ⟨mem_univ v, fun hvP => by
        have h13 := (mem_filter.mp (hB hv)).2; have hlt := (hdeg_rem v).2 hvP; omega⟩
      exact hno_edge_Q e heM (heB.trans hBQ)⟩
  · -- L3 \ U12 = {s}, s ⊆ Q, Q = insert w s!
    have hrem1 : (L3 \ U12).card = 1 := by
      have hpos : 0 < (L3 \ U12).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hemp)
      have hL13' : L3.card ≤ 13 := hle13
      have hle : (L3 \ U12).card ≤ 1 := by rw [card_sdiff_of_subset hU12_sub, hU12_12]; omega
      omega
    obtain ⟨s, hs_eq⟩ := card_eq_one.mp hrem1
    have hs_rem : s ∈ L3 \ U12 := hs_eq.symm ▸ mem_singleton_self s
    have hs_L3 : s ∈ L3 := (mem_sdiff.mp hs_rem).1
    have hs3 : s.card = 3 := hc3 s hs_L3
    have hsQ : s ⊆ Q := fun v hv => mem_sdiff.mpr ⟨mem_univ v, fun hvP => Finset.disjoint_left.mp (hrem_disjP s hs_rem) hv hvP⟩
    have hQs1 : (Q \ s).card = 1 := by rw [card_sdiff_of_subset hsQ, hQ4, hs3]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hQs1
    have hwQ : w ∈ Q := (mem_sdiff.mp (hw_eq.symm ▸ mem_singleton_self w)).1
    have hwnots : w ∉ s := (mem_sdiff.mp (hw_eq.symm ▸ mem_singleton_self w)).2
    have hQeq : Q = insert w s := by
      ext x; simp only [mem_insert]
      by_cases hxs : x ∈ s
      · exact ⟨fun _ => Or.inr hxs, fun _ => hsQ hxs⟩
      · constructor
        · intro hxQ; left; exact mem_singleton.mp (hw_eq ▸ mem_sdiff.mpr ⟨hxQ, hxs⟩)
        · rintro (rfl | h); exact hwQ; exact absurd h hxs
    -- Enumerate s = {s0, s1, s2}
    obtain ⟨s0, hs0, hs2c⟩ : ∃ s0 ∈ s, (s.erase s0).card = 2 := by
      obtain ⟨s0, hs0⟩ := card_pos.mp (by omega : 0 < s.card)
      exact ⟨s0, hs0, by rw [card_erase_of_mem hs0, hs3]⟩
    obtain ⟨s1, s2, hs12, hser⟩ := card_eq_two.mp hs2c
    have hs1 : s1 ∈ s := mem_of_mem_erase (hser.symm ▸ mem_insert_self s1 {s2})
    have hs2 : s2 ∈ s := mem_of_mem_erase (hser.symm ▸ mem_insert_of_mem (mem_singleton_self s2))
    have hs01 : s0 ≠ s1 := (mem_erase.mp (hser.symm ▸ mem_insert_self s1 {s2})).1.symm
    have hs02 : s0 ≠ s2 := (mem_erase.mp (hser.symm ▸ mem_insert_of_mem (mem_singleton_self s2))).1.symm
    have hseq : s = {s0, s1, s2} := (eq_of_subset_of_card_le
      (insert_subset hs0 (insert_subset hs1 (singleton_subset_iff.mpr hs2)))
      (by rw [card_insert_of_notMem (by simp [hs01, hs02]), card_pair hs12, hs3])).symm
    let N : Fin 4 → Finset (Finset (Fin 13)) := fun c =>
      match c.1 with
      | 1 => {{w, s0}}
      | 2 => {{w, s1}}
      | 3 => {{w, s2}}
      | _ => ∅
    have hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun c e1 h1 e2 h2 hne => by
      fin_cases c <;> simp only [N, mem_singleton, notMem_empty] at h1 h2
      · exact absurd (h1.trans h2.symm) hne
      · exact absurd (h1.trans h2.symm) hne
      · exact absurd (h1.trans h2.symm) hne
    have hN_disjA : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c3 A) → Disjoint A.1 e := fun A e he => by
      by_cases hAU : A.1 ∈ U12
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hAU
        have heQ : e ⊆ Q := by
          rw [hc3_Ci i A hi] at he
          fin_cases i <;> dsimp only at he
          · exact absurd he (notMem_empty _)
          · rw [show N ⟨1, by decide⟩ = {{w, s0}} from rfl, mem_singleton] at he; subst he; exact insert_subset hwQ (singleton_subset_iff.mpr (hsQ hs0))
          · rw [show N ⟨2, by decide⟩ = {{w, s1}} from rfl, mem_singleton] at he; subst he; exact insert_subset hwQ (singleton_subset_iff.mpr (hsQ hs1))
          · rw [show N ⟨3, by decide⟩ = {{w, s2}} from rfl, mem_singleton] at he; subst he; exact insert_subset hwQ (singleton_subset_iff.mpr (hsQ hs2))
        exact (Finset.disjoint_left.mpr fun x hxP hxQ => (mem_sdiff.mp hxQ).2 hxP).mono (hCinP i A.1 hi) heQ
      · have h0 : c3 A = 0 := by
          dsimp only [c3]; rw [dif_neg (fun ⟨i, hi⟩ => hAU (mem_biUnion.mpr ⟨i, mem_univ i, hi⟩))]
        rw [h0] at he; exact absurd he (notMem_empty _)
    have hws_inN : ∀ x ∈ s, ({w, x} : Finset (Fin 13)) ∈ Finset.univ.biUnion N := fun x hx => by
      rw [hseq] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_biUnion.mpr ⟨1, mem_univ 1, mem_singleton_self _⟩
      · exact mem_biUnion.mpr ⟨2, mem_univ 2, mem_singleton_self _⟩
      · exact mem_biUnion.mpr ⟨3, mem_univ 3, mem_singleton_self _⟩
    have hno_edge_Q : ∀ e ∈ (M.filter fun e => e.card = 2) \ Finset.univ.biUnion N, ¬ e ⊆ Q := fun e he hsubQ => by
      have heM : e ∈ M := (mem_filter.mp (mem_sdiff.mp he).1).1
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he).1).2
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
      have hxQ : x ∈ Q := hsubQ (mem_insert_self x {y})
      have hyQ : y ∈ Q := hsubQ (mem_insert_of_mem (mem_singleton_self y))
      rw [hQeq] at hxQ hyQ; simp only [mem_insert] at hxQ hyQ
      rcases hxQ with rfl | hxs <;> rcases hyQ with rfl | hys
      · exact hxy rfl
      · exact (mem_sdiff.mp he).2 (hws_inN y hys)
      · exact (mem_sdiff.mp he).2 (by rw [pair_comm]; exact hws_inN x hxs)
      · have hsub : ({x, y} : Finset (Fin 13)) ⊆ ({x, y} : Finset (Fin 13)) ∩ s :=
          subset_inter Subset.rfl (insert_subset hxs (singleton_subset_iff.mpr hys))
        have hne : ({x, y} : Finset (Fin 13)) ≠ s := fun h => by have := congrArg Finset.card h; rw [card_pair hxy, hs3] at this; omega
        have hle := (card_le_card hsub).trans (hlin _ (hML heM) s (mem_filter.mp hs_L3).1 hne)
        rw [card_pair hxy] at hle; omega
    have hdeg_rem : ∀ v : Fin 13, 4 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13 ∧
        (v ∈ P → 4 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card < 13) := fun v => by
      have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
      change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * (L3.filter fun b => v ∈ b).card = 12 at h12
      have hleM := hdeg_le N v
      by_cases hvP : v ∈ P
      · have h4 := hP_deg4 v hvP
        have hsd : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
          card_le_card sdiff_subset
        exact ⟨by omega, fun _ => by omega⟩
      · have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_univ v, hvP⟩
        have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
        by_cases hvw : v = w
        · subst v
          have hsub3 : s.image (fun x => ({w, x} : Finset (Fin 13))) ⊆
              (L.filter fun e => e.card = 2 ∧ w ∈ e) ∩ Finset.univ.biUnion N := by
            intro e he; obtain ⟨x, hxs, rfl⟩ := mem_image.mp he
            have hwx : w ≠ x := fun h => hwnots (h ▸ hxs)
            exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_L2 w hwQ x (hsQ hxs) hwx (fun t ht ⟨hw', _⟩ => by
              have hts : t = s := mem_singleton.mp (hs_eq ▸ ht); exact hwnots (hts ▸ hw')),
              card_pair hwx, mem_insert_self w {x}⟩, hws_inN x hxs⟩
          have hinj : Set.InjOn (fun x => ({w, x} : Finset (Fin 13))) (s : Set (Fin 13)) := by
            intro x1 h1 x2 h2 heq
            dsimp only at heq
            have hmem : x1 ∈ ({w, x2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self x1)
            simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with rfl | rfl; exact absurd (mem_coe.mp h1) hwnots; rfl
          have h3 : 3 ≤ ((L.filter fun e => e.card = 2 ∧ w ∈ e) ∩ Finset.univ.biUnion N).card := by
            calc 3 = s.card := hs3.symm
              _ = (s.image (fun x => ({w, x} : Finset (Fin 13)))).card := (card_image_of_injOn hinj).symm
              _ ≤ _ := card_le_card hsub3
          exact ⟨by omega, fun h => absurd h hvP⟩
        · have hvs : v ∈ s := by rw [hQeq] at hvQ; rcases mem_insert.mp hvQ with rfl | h; exact absurd rfl hvw; exact h
          have hd1 : 1 ≤ (L3.filter fun b => v ∈ b).card := card_pos.mpr ⟨s, mem_filter.mpr ⟨hs_L3, hvs⟩⟩
          have h1 : 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := card_pos.mpr ⟨{w, v},
            mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_L2 w hwQ v hvQ (Ne.symm hvw) (fun t ht ⟨hw', _⟩ => by
              have hts : t = s := mem_singleton.mp (hs_eq ▸ ht); exact hwnots (hts ▸ hw')),
              card_pair (Ne.symm hvw), mem_insert_of_mem (mem_singleton_self v)⟩, hws_inN v hvs⟩⟩
          exact ⟨by omega, fun h => absurd h hvP⟩
    exact hMno ⟨4, c3, N, hc3_prop, hN_match, hN_disjA, fun v => (hdeg_rem v).1, fun B hB hBne => by
      obtain ⟨x, hxB⟩ := hBne
      refine ⟨x, hxB, ?_⟩
      suffices hempB : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) = ∅ by
        rw [hempB, card_empty]; omega
      refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
      have heM := (mem_filter.mp he).1
      have heB := (mem_filter.mp he).2.2
      have hBQ : B ⊆ Q := fun v hv => mem_sdiff.mpr ⟨mem_univ v, fun hvP => by
        have h13 := (mem_filter.mp (hB hv)).2; have hlt := (hdeg_rem v).2 hvP; omega⟩
      exact hno_edge_Q e heM (heB.trans hBQ)⟩

/-- Explicit `k = 7` closer when `|L3| = 13`, `Δ_3 ≤ 4`, and `n_0 ≥ 3` (forces `d3 = [0,0,0,3,4^9]`),
given any `[6,6,6,6,6,6,3]` `7`-coloring. -/
private lemma close_m13_n0_ge3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL13 : (L.filter fun b => 3 ≤ b.card).card = 13)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (hn0 : 3 ≤ (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 0).card)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_iff : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hS_card : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let Z0 : Finset (Fin 13) := Finset.univ.filter fun v => d3 v = 0
  have hsum39 : ∑ v : Fin 13, d3 v = 39 := by
    calc ∑ v : Fin 13, d3 v
        = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by dsimp only [d3]; rw [card_filter]
      _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by rw [← card_filter]; congr 1; ext v; simp
      _ = ∑ _b ∈ L3, 3 := sum_congr rfl fun b hb => card3_of_L3 L hb3 b hb
      _ = 39 := by rw [sum_const, smul_eq_mul, hL13]
  have hZ0_3 : Z0.card = 3 := by
    have hn0' : 3 ≤ Z0.card := hn0
    have hrest : ∑ v ∈ Finset.univ \ Z0, d3 v ≤ 4 * (13 - Z0.card) := by
      calc _ ≤ ∑ _v ∈ Finset.univ \ Z0, 4 := sum_le_sum fun v _ => hd4 v
        _ = 4 * (Finset.univ \ Z0).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 4 * (13 - Z0.card) := by rw [card_sdiff_of_subset (subset_univ Z0), card_univ, Fintype.card_fin]
    have hsplit : ∑ v : Fin 13, d3 v = (∑ v ∈ Z0, d3 v) + ∑ v ∈ Finset.univ \ Z0, d3 v :=
      (sum_sdiff (subset_univ Z0)).symm.trans (add_comm _ _)
    have hzsum : ∑ v ∈ Z0, d3 v = 0 := sum_eq_zero fun v hv => (mem_filter.mp hv).2
    omega
  -- Every v ∉ Z0 has d3 v ≥ 3, and at most ONE v ∉ Z0 has d3 v = 3!
  have hnonZ0_ge3 : ∀ v, v ∉ Z0 → 3 ≤ d3 v := fun v hv => by
    have hsum_er : ∑ x ∈ (Finset.univ \ Z0).erase v, d3 x ≤ 36 := by
      calc _ ≤ ∑ _x ∈ (Finset.univ \ Z0).erase v, 4 := sum_le_sum fun x _ => hd4 x
        _ = 36 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ v, hv⟩),
                        card_sdiff_of_subset (subset_univ Z0), card_univ, Fintype.card_fin, hZ0_3]
    have hsplit : ∑ x : Fin 13, d3 x = (∑ x ∈ Z0, d3 x) + (d3 v + ∑ x ∈ (Finset.univ \ Z0).erase v, d3 x) := by
      rw [add_sum_erase (Finset.univ \ Z0) d3 (mem_sdiff.mpr ⟨mem_univ v, hv⟩)]
      exact (sum_sdiff (subset_univ Z0)).symm.trans (add_comm _ _)
    have hzsum : ∑ x ∈ Z0, d3 x = 0 := sum_eq_zero fun x hx => (mem_filter.mp hx).2
    omega
  have hd3_eq3_le1 : (Finset.univ.filter fun v : Fin 13 => d3 v = 3).card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨x1, hx1, x2, hx2, h12⟩ := one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun v : Fin 13 => d3 v = 3).card)
    have h1 : d3 x1 = 3 := (mem_filter.mp hx1).2
    have h2 : d3 x2 = 3 := (mem_filter.mp hx2).2
    have hnx1 : x1 ∈ Finset.univ \ Z0 := mem_sdiff.mpr ⟨mem_univ x1, fun h => by have := (mem_filter.mp h).2; omega⟩
    have hnx2 : x2 ∈ (Finset.univ \ Z0).erase x1 := mem_erase.mpr ⟨h12.symm, mem_sdiff.mpr ⟨mem_univ x2, fun h => by have := (mem_filter.mp h).2; omega⟩⟩
    have hrest : ∑ x ∈ ((Finset.univ \ Z0).erase x1).erase x2, d3 x ≤ 32 := by
      calc _ ≤ ∑ _x ∈ ((Finset.univ \ Z0).erase x1).erase x2, 4 := sum_le_sum fun x _ => hd4 x
        _ = 32 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hnx2, card_erase_of_mem hnx1,
                         card_sdiff_of_subset (subset_univ Z0), card_univ, Fintype.card_fin, hZ0_3]
    have hsplit : ∑ x : Fin 13, d3 x = (∑ x ∈ Z0, d3 x) + (d3 x1 + (d3 x2 + ∑ x ∈ ((Finset.univ \ Z0).erase x1).erase x2, d3 x)) := by
      rw [add_sum_erase _ d3 hnx2, add_sum_erase _ d3 hnx1]
      exact (sum_sdiff (subset_univ Z0)).symm.trans (add_comm _ _)
    have hzsum : ∑ x ∈ Z0, d3 x = 0 := sum_eq_zero fun x hx => (mem_filter.mp hx).2
    omega
  -- Enumerate Z0 = {z0, z1, z2}
  obtain ⟨z0, hz0, hz2c⟩ : ∃ z0 ∈ Z0, (Z0.erase z0).card = 2 := by
    obtain ⟨z0, hz0⟩ := card_pos.mp (by omega : 0 < Z0.card)
    exact ⟨z0, hz0, by rw [card_erase_of_mem hz0, hZ0_3]⟩
  obtain ⟨z1, z2, h12, hzer⟩ := card_eq_two.mp hz2c
  have hz1 : z1 ∈ Z0 := mem_of_mem_erase (hzer.symm ▸ mem_insert_self z1 {z2})
  have hz2 : z2 ∈ Z0 := mem_of_mem_erase (hzer.symm ▸ mem_insert_of_mem (mem_singleton_self z2))
  have h01 : z0 ≠ z1 := (mem_erase.mp (hzer.symm ▸ mem_insert_self z1 {z2})).1.symm
  have h02 : z0 ≠ z2 := (mem_erase.mp (hzer.symm ▸ mem_insert_of_mem (mem_singleton_self z2))).1.symm
  have hZ0_eq : Z0 = {z0, z1, z2} := (eq_of_subset_of_card_le
    (insert_subset hz0 (insert_subset hz1 (singleton_subset_iff.mpr hz2)))
    (by rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12, hZ0_3])).symm
  have hZ0_disjS : ∀ c : Fin 7, Disjoint Z0 (S c) := fun c =>
    Finset.disjoint_left.mpr fun z hz hzc => by
      obtain ⟨A, _, hzA⟩ := (hS_iff c z).mp hzc
      have hpos : 1 ≤ d3 z := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hzA⟩⟩
      have h0 := (mem_filter.mp hz).2; omega
  -- Helper: any edge {z, y} with z ∈ Z0 and y ≠ z is in L as a 2-edge!
  have hpair_z : ∀ z ∈ Z0, ∀ y : Fin 13, z ≠ y → ({z, y} : Finset (Fin 13)) ∈ L := fun z hz y hzy => by
    obtain ⟨e, heL, hze, hye⟩ := hcov z y hzy
    by_cases he3 : 3 ≤ e.card
    · have hpos : 1 ≤ d3 z := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hze⟩⟩
      have h0 := (mem_filter.mp hz).2; omega
    · have he2 : e.card = 2 := by have := hsize e heL; omega
      have heq : ({z, y} : Finset (Fin 13)) = e := eq_of_subset_of_card_le
        (insert_subset hze (singleton_subset_iff.mpr hye)) (by rw [card_pair hzy, he2])
      exact heq ▸ heL
  -- Helper: for each color c, W c = (univ \ Z0) \ S c has card 4 (c < 6) or 7 (c = 6)!
  let W : Fin 7 → Finset (Fin 13) := fun c => (Finset.univ \ Z0) \ S c
  have hW_card : ∀ c : Fin 7, (W c).card = if c.1 < 6 then 4 else 7 := fun c => by
    have hsub : S c ⊆ Finset.univ \ Z0 := fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun h => Finset.disjoint_left.mp (hZ0_disjS c) h hx⟩
    rw [card_sdiff_of_subset hsub, card_sdiff_of_subset (subset_univ Z0), card_univ, Fintype.card_fin, hZ0_3, hS_card c]
    split_ifs <;> omega
  -- Pick outside neighbors for z0, z1, z2 greedily across colors 0..6:
  -- c=0: {z0, z1} + {z2, a0} (a0 ∈ W 0, |W 0|=4)
  -- c=1: {z0, z2} + {z1, a1} (a1 ∈ W 1, |W 1|=4)
  -- c=2: {z1, z2} + {z0, a2} (a2 ∈ W 2, |W 2|=4)
  -- c=3: {z0, b0}, {z1, b1} (distinct in W 3, b0 ≠ a2, b1 ≠ a1; |W 3|=4 -> ≥3 choices each!)
  -- c=4: {z0, c0}, {z2, c2} (distinct in W 4, c0 ∉ {a2,b0}, c2 ≠ a0; |W 4|=4 -> ≥2 and ≥3 choices!)
  -- c=5: {z1, d1}, {z2, d2} (distinct in W 5, d1 ∉ {a1,b1}, d2 ∉ {a0,c2}; |W 5|=4 -> ≥2 choices each!)
  -- c=6: {z0, e0}, {z1, e1}, {z2, e2} (distinct in W 6, |W 6|=7, each forbids 3 -> ≥4 choices each!)
  have hW3c : (W 3).card = 4 := by rw [hW_card 3]; decide
  have hW4c : (W 4).card = 4 := by rw [hW_card 4]; decide
  have hW5c : (W 5).card = 4 := by rw [hW_card 5]; decide
  have hW6c : (W 6).card = 7 := by rw [hW_card 6]; decide
  obtain ⟨a0, ha0⟩ := card_pos.mp (by rw [hW_card 0]; decide : 0 < (W 0).card)
  obtain ⟨a1, ha1⟩ := card_pos.mp (by rw [hW_card 1]; decide : 0 < (W 1).card)
  obtain ⟨a2, ha2⟩ := card_pos.mp (by rw [hW_card 2]; decide : 0 < (W 2).card)
  obtain ⟨b0, hb0⟩ := card_pos.mp (by
    have h2 := card_sdiff_add_card_inter (W 3) {a2}
    have h3 : (W 3 ∩ {a2}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
    omega : 0 < (W 3 \ {a2}).card)
  obtain ⟨b1, hb1⟩ := card_pos.mp (by
    have h2 := card_sdiff_add_card_inter (W 3) {a1, b0}
    have h3 : (W 3 ∩ {a1, b0}).card ≤ 2 := (card_le_card inter_subset_right).trans (card_le_two)
    omega : 0 < (W 3 \ {a1, b0}).card)
  obtain ⟨c0, hc0⟩ := card_pos.mp (by
    have h2 := card_sdiff_add_card_inter (W 4) {a2, b0}
    have h3 : (W 4 ∩ {a2, b0}).card ≤ 2 := (card_le_card inter_subset_right).trans (card_le_two)
    omega : 0 < (W 4 \ {a2, b0}).card)
  obtain ⟨c2, hc2⟩ := card_pos.mp (by
    have h2 := card_sdiff_add_card_inter (W 4) {a0, c0}
    have h3 : (W 4 ∩ {a0, c0}).card ≤ 2 := (card_le_card inter_subset_right).trans (card_le_two)
    omega : 0 < (W 4 \ {a0, c0}).card)
  obtain ⟨d1, hd1⟩ := card_pos.mp (by
    have h2 := card_sdiff_add_card_inter (W 5) {a1, b1}
    have h3 : (W 5 ∩ {a1, b1}).card ≤ 2 := (card_le_card inter_subset_right).trans (card_le_two)
    omega : 0 < (W 5 \ {a1, b1}).card)
  obtain ⟨d2, hd2⟩ := card_pos.mp (by
    have h2 := card_sdiff_add_card_inter (W 5) {a0, c2, d1}
    have h3 : (W 5 ∩ {a0, c2, d1}).card ≤ 3 := (card_le_card inter_subset_right).trans (by
      exact (card_insert_le _ _).trans (by have := card_le_two (a := c2) (b := d1); omega))
    omega : 0 < (W 5 \ {a0, c2, d1}).card)
  obtain ⟨e0, he0⟩ := card_pos.mp (by
    have h2 := card_sdiff_add_card_inter (W 6) {a2, b0, c0}
    have h3 : (W 6 ∩ {a2, b0, c0}).card ≤ 3 := (card_le_card inter_subset_right).trans (by
      exact (card_insert_le _ _).trans (by have := card_le_two (a := b0) (b := c0); omega))
    omega : 0 < (W 6 \ {a2, b0, c0}).card)
  obtain ⟨e1, he1⟩ := card_pos.mp (by
    have h2 := card_sdiff_add_card_inter (W 6) {a1, b1, d1, e0}
    have h3 : (W 6 ∩ {a1, b1, d1, e0}).card ≤ 4 := (card_le_card inter_subset_right).trans (by
      exact (card_insert_le _ _).trans (by
        have := card_insert_le b1 {d1, e0}; have := card_le_two (a := d1) (b := e0); omega))
    omega : 0 < (W 6 \ {a1, b1, d1, e0}).card)
  obtain ⟨e2, he2⟩ := card_pos.mp (by
    have h2 := card_sdiff_add_card_inter (W 6) {a0, c2, d2, e0, e1}
    have h3 : (W 6 ∩ {a0, c2, d2, e0, e1}).card ≤ 5 := (card_le_card inter_subset_right).trans (by
      exact (card_insert_le _ _).trans (by
        have := card_insert_le c2 {d2, e0, e1}; have := card_insert_le d2 {e0, e1}; have := card_le_two (a := e0) (b := e1); omega))
    omega : 0 < (W 6 \ {a0, c2, d2, e0, e1}).card)
  -- Extract memberships and inequalities
  have hW_nZ0 : ∀ c x, x ∈ W c → x ∉ Z0 := fun c x hx => (mem_sdiff.mp (mem_sdiff.mp hx).1).2
  have hW_nS : ∀ c x, x ∈ W c → x ∉ S c := fun c x hx => (mem_sdiff.mp hx).2
  have hb0W : b0 ∈ W 3 := (mem_sdiff.mp hb0).1
  have hb1W : b1 ∈ W 3 := (mem_sdiff.mp hb1).1
  have hc0W : c0 ∈ W 4 := (mem_sdiff.mp hc0).1
  have hc2W : c2 ∈ W 4 := (mem_sdiff.mp hc2).1
  have hd1W : d1 ∈ W 5 := (mem_sdiff.mp hd1).1
  have hd2W : d2 ∈ W 5 := (mem_sdiff.mp hd2).1
  have he0W : e0 ∈ W 6 := (mem_sdiff.mp he0).1
  have he1W : e1 ∈ W 6 := (mem_sdiff.mp he1).1
  have he2W : e2 ∈ W 6 := (mem_sdiff.mp he2).1
  have hne_z : ∀ z ∈ Z0, ∀ c x, x ∈ W c → z ≠ x := fun z hz c x hx h => hW_nZ0 c x hx (h ▸ hz)
  let N : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    match c.1 with
    | 0 => {{z0, z1}, {z2, a0}}
    | 1 => {{z0, z2}, {z1, a1}}
    | 2 => {{z1, z2}, {z0, a2}}
    | 3 => {{z0, b0}, {z1, b1}}
    | 4 => {{z0, c0}, {z2, c2}}
    | 5 => {{z1, d1}, {z2, d2}}
    | _ => {{z0, e0}, {z1, e1}, {z2, e2}}
  obtain ⟨M, hML, _, _, hMno⟩ := hMcore
  have hdp : ∀ p1 p2 q1 q2 : Fin 13, p1 ≠ q1 → p1 ≠ q2 → p2 ≠ q1 → p2 ≠ q2 →
      Disjoint ({p1, p2} : Finset (Fin 13)) {q1, q2} := fun p1 p2 q1 q2 h1 h2 h3 h4 =>
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [mem_insert, mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl
  have hN_match : ∀ c, ∀ f1 ∈ N c, ∀ f2 ∈ N c, f1 ≠ f2 → Disjoint f1 f2 := fun c f1 h1 f2 h2 hne => by
    have hb01 : b0 ≠ b1 := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
    have hc02 : c0 ≠ c2 := fun h => (mem_sdiff.mp hc2).2 (by simp [h])
    have hd12 : d1 ≠ d2 := fun h => (mem_sdiff.mp hd2).2 (by simp [h])
    have he01 : e0 ≠ e1 := fun h => (mem_sdiff.mp he1).2 (by simp [h])
    have he02 : e0 ≠ e2 := fun h => (mem_sdiff.mp he2).2 (by simp [h])
    have he12 : e1 ≠ e2 := fun h => (mem_sdiff.mp he2).2 (by simp [h])
    fin_cases c <;> simp only [N, mem_insert, mem_singleton] at h1 h2
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hdp _ _ _ _ h02 (hne_z z0 hz0 0 a0 ha0) h12 (hne_z z1 hz1 0 a0 ha0)
      · exact (hdp _ _ _ _ h02 (hne_z z0 hz0 0 a0 ha0) h12 (hne_z z1 hz1 0 a0 ha0)).symm
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hdp _ _ _ _ h01 (hne_z z0 hz0 1 a1 ha1) h12.symm (hne_z z2 hz2 1 a1 ha1)
      · exact (hdp _ _ _ _ h01 (hne_z z0 hz0 1 a1 ha1) h12.symm (hne_z z2 hz2 1 a1 ha1)).symm
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hdp _ _ _ _ h01.symm (hne_z z1 hz1 2 a2 ha2) h02.symm (hne_z z2 hz2 2 a2 ha2)
      · exact (hdp _ _ _ _ h01.symm (hne_z z1 hz1 2 a2 ha2) h02.symm (hne_z z2 hz2 2 a2 ha2)).symm
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hdp _ _ _ _ h01 (hne_z z0 hz0 3 b1 hb1W) (hne_z z1 hz1 3 b0 hb0W).symm hb01
      · exact (hdp _ _ _ _ h01 (hne_z z0 hz0 3 b1 hb1W) (hne_z z1 hz1 3 b0 hb0W).symm hb01).symm
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hdp _ _ _ _ h02 (hne_z z0 hz0 4 c2 hc2W) (hne_z z2 hz2 4 c0 hc0W).symm hc02
      · exact (hdp _ _ _ _ h02 (hne_z z0 hz0 4 c2 hc2W) (hne_z z2 hz2 4 c0 hc0W).symm hc02).symm
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hdp _ _ _ _ h12 (hne_z z1 hz1 5 d2 hd2W) (hne_z z2 hz2 5 d1 hd1W).symm hd12
      · exact (hdp _ _ _ _ h12 (hne_z z1 hz1 5 d2 hd2W) (hne_z z2 hz2 5 d1 hd1W).symm hd12).symm
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      all_goals try exact absurd rfl hne
      · exact hdp _ _ _ _ h01 (hne_z z0 hz0 6 e1 he1W) (hne_z z1 hz1 6 e0 he0W).symm he01
      · exact hdp _ _ _ _ h02 (hne_z z0 hz0 6 e2 he2W) (hne_z z2 hz2 6 e0 he0W).symm he02
      · exact (hdp _ _ _ _ h01 (hne_z z0 hz0 6 e1 he1W) (hne_z z1 hz1 6 e0 he0W).symm he01).symm
      · exact hdp _ _ _ _ h12 (hne_z z1 hz1 6 e2 he2W) (hne_z z2 hz2 6 e1 he1W).symm he12
      · exact (hdp _ _ _ _ h02 (hne_z z0 hz0 6 e2 he2W) (hne_z z2 hz2 6 e0 he0W).symm he02).symm
      · exact (hdp _ _ _ _ h12 (hne_z z1 hz1 6 e2 he2W) (hne_z z2 hz2 6 e1 he1W).symm he12).symm
  have hN_disjA : ∀ (A : ↑L3) (f : Finset (Fin 13)), f ∈ N (c3 A) → Disjoint A.1 f := fun A f hf => by
    have hAS : A.1 ⊆ S (c3 A) := fun v hv => (hS_iff (c3 A) v).mpr ⟨A, rfl, hv⟩
    have hfc : ∀ x ∈ f, x ∉ S (c3 A) := by
      generalize hc_eq : c3 A = c at hf ⊢
      fin_cases c <;> dsimp only [N] at hf <;> simp only [mem_insert, mem_singleton] at hf
      · rcases hf with rfl | rfl <;> (intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with h | h <;> rw [h])
        · exact Finset.disjoint_left.mp (hZ0_disjS 0) hz0
        · exact Finset.disjoint_left.mp (hZ0_disjS 0) hz1
        · exact Finset.disjoint_left.mp (hZ0_disjS 0) hz2
        · exact hW_nS 0 a0 ha0
      · rcases hf with rfl | rfl <;> (intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with h | h <;> rw [h])
        · exact Finset.disjoint_left.mp (hZ0_disjS 1) hz0
        · exact Finset.disjoint_left.mp (hZ0_disjS 1) hz2
        · exact Finset.disjoint_left.mp (hZ0_disjS 1) hz1
        · exact hW_nS 1 a1 ha1
      · rcases hf with rfl | rfl <;> (intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with h | h <;> rw [h])
        · exact Finset.disjoint_left.mp (hZ0_disjS 2) hz1
        · exact Finset.disjoint_left.mp (hZ0_disjS 2) hz2
        · exact Finset.disjoint_left.mp (hZ0_disjS 2) hz0
        · exact hW_nS 2 a2 ha2
      · rcases hf with rfl | rfl <;> (intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with h | h <;> rw [h])
        · exact Finset.disjoint_left.mp (hZ0_disjS 3) hz0
        · exact hW_nS 3 b0 hb0W
        · exact Finset.disjoint_left.mp (hZ0_disjS 3) hz1
        · exact hW_nS 3 b1 hb1W
      · rcases hf with rfl | rfl <;> (intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with h | h <;> rw [h])
        · exact Finset.disjoint_left.mp (hZ0_disjS 4) hz0
        · exact hW_nS 4 c0 hc0W
        · exact Finset.disjoint_left.mp (hZ0_disjS 4) hz2
        · exact hW_nS 4 c2 hc2W
      · rcases hf with rfl | rfl <;> (intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with h | h <;> rw [h])
        · exact Finset.disjoint_left.mp (hZ0_disjS 5) hz1
        · exact hW_nS 5 d1 hd1W
        · exact Finset.disjoint_left.mp (hZ0_disjS 5) hz2
        · exact hW_nS 5 d2 hd2W
      · rcases hf with rfl | rfl | rfl <;> (intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with h | h <;> rw [h])
        · exact Finset.disjoint_left.mp (hZ0_disjS 6) hz0
        · exact hW_nS 6 e0 he0W
        · exact Finset.disjoint_left.mp (hZ0_disjS 6) hz1
        · exact hW_nS 6 e1 he1W
        · exact Finset.disjoint_left.mp (hZ0_disjS 6) hz2
        · exact hW_nS 6 e2 he2W
    exact Finset.disjoint_left.mpr fun x hxA hxf => hfc x hxf (hAS hxA)
  -- Each z ∈ Z0 has 6 distinct absorbed L2-edges in Finset.univ.biUnion N!
  have hcov6 : ∀ z ∈ Z0, 6 ≤ ((L.filter fun e => e.card = 2 ∧ z ∈ e) ∩ Finset.univ.biUnion N).card := fun z hz => by
    rw [hZ0_eq] at hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with hz_eq | hz_eq | hz_eq <;> rw [hz_eq]
    · let K0 : Finset (Fin 13) := {z1, z2, a2, b0, c0, e0}
      have hK0_6 : K0.card = 6 := by
        have h_z1 : z1 ∉ ({z2, a2, b0, c0, e0} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨h12, hne_z z1 hz1 2 a2 ha2, hne_z z1 hz1 3 b0 hb0W, hne_z z1 hz1 4 c0 hc0W, hne_z z1 hz1 6 e0 he0W⟩
        have h_z2 : z2 ∉ ({a2, b0, c0, e0} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨hne_z z2 hz2 2 a2 ha2, hne_z z2 hz2 3 b0 hb0W, hne_z z2 hz2 4 c0 hc0W, hne_z z2 hz2 6 e0 he0W⟩
        have h_a2 : a2 ∉ ({b0, c0, e0} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨fun h => (mem_sdiff.mp hb0).2 (by simp [h]), fun h => (mem_sdiff.mp hc0).2 (by simp [h]), fun h => (mem_sdiff.mp he0).2 (by simp [h])⟩
        have h_b0 : b0 ∉ ({c0, e0} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨fun h => (mem_sdiff.mp hc0).2 (by simp [h]), fun h => (mem_sdiff.mp he0).2 (by simp [h])⟩
        have h_c0 : c0 ≠ e0 := fun h => (mem_sdiff.mp he0).2 (by simp [h])
        rw [card_insert_of_notMem h_z1, card_insert_of_notMem h_z2, card_insert_of_notMem h_a2,
            card_insert_of_notMem h_b0, card_pair h_c0]
      have hsub : K0.image (fun y => ({z0, y} : Finset (Fin 13))) ⊆
          (L.filter fun e => e.card = 2 ∧ z0 ∈ e) ∩ Finset.univ.biUnion N := by
        intro e he; obtain ⟨y, hy, rfl⟩ := mem_image.mp he
        simp only [K0, mem_insert, mem_singleton] at hy
        rcases hy with hy_eq | hy_eq | hy_eq | hy_eq | hy_eq | hy_eq <;> rw [hy_eq]
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z0 hz0 z1 h01, card_pair h01, mem_insert_self _ _⟩, mem_biUnion.mpr ⟨0, mem_univ 0, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z0 hz0 z2 h02, card_pair h02, mem_insert_self _ _⟩, mem_biUnion.mpr ⟨1, mem_univ 1, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z0 hz0 a2 (hne_z z0 hz0 2 a2 ha2), card_pair (hne_z z0 hz0 2 a2 ha2), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨2, mem_univ 2, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z0 hz0 b0 (hne_z z0 hz0 3 b0 hb0W), card_pair (hne_z z0 hz0 3 b0 hb0W), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨3, mem_univ 3, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z0 hz0 c0 (hne_z z0 hz0 4 c0 hc0W), card_pair (hne_z z0 hz0 4 c0 hc0W), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨4, mem_univ 4, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z0 hz0 e0 (hne_z z0 hz0 6 e0 he0W), card_pair (hne_z z0 hz0 6 e0 he0W), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨6, mem_univ 6, by simp [N]⟩⟩
      have hinj : Set.InjOn (fun y => ({z0, y} : Finset (Fin 13))) (K0 : Set (Fin 13)) := by
        intro y1 h1 y2 h2 heq; dsimp only at heq
        have hy1ne : y1 ≠ z0 := by
          have := mem_coe.mp h1; simp only [K0, mem_insert, mem_singleton] at this
          rcases this with h | h | h | h | h | h <;> rw [h]
          · exact h01.symm
          · exact h02.symm
          · exact (hne_z z0 hz0 2 a2 ha2).symm
          · exact (hne_z z0 hz0 3 b0 hb0W).symm
          · exact (hne_z z0 hz0 4 c0 hc0W).symm
          · exact (hne_z z0 hz0 6 e0 he0W).symm
        have hm : y1 ∈ ({z0, y2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact absurd rfl hy1ne; rfl
      calc 6 = K0.card := hK0_6.symm
        _ = (K0.image (fun y => ({z0, y} : Finset (Fin 13)))).card := (card_image_of_injOn hinj).symm
        _ ≤ _ := card_le_card hsub
    · let K1 : Finset (Fin 13) := {z0, z2, a1, b1, d1, e1}
      have hK1_6 : K1.card = 6 := by
        have h_z0 : z0 ∉ ({z2, a1, b1, d1, e1} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨h02, hne_z z0 hz0 1 a1 ha1, hne_z z0 hz0 3 b1 hb1W, hne_z z0 hz0 5 d1 hd1W, hne_z z0 hz0 6 e1 he1W⟩
        have h_z2 : z2 ∉ ({a1, b1, d1, e1} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨hne_z z2 hz2 1 a1 ha1, hne_z z2 hz2 3 b1 hb1W, hne_z z2 hz2 5 d1 hd1W, hne_z z2 hz2 6 e1 he1W⟩
        have h_a1 : a1 ∉ ({b1, d1, e1} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨fun h => (mem_sdiff.mp hb1).2 (by simp [h]), fun h => (mem_sdiff.mp hd1).2 (by simp [h]), fun h => (mem_sdiff.mp he1).2 (by simp [h])⟩
        have h_b1 : b1 ∉ ({d1, e1} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨fun h => (mem_sdiff.mp hd1).2 (by simp [h]), fun h => (mem_sdiff.mp he1).2 (by simp [h])⟩
        have h_d1 : d1 ≠ e1 := fun h => (mem_sdiff.mp he1).2 (by simp [h])
        rw [card_insert_of_notMem h_z0, card_insert_of_notMem h_z2, card_insert_of_notMem h_a1,
            card_insert_of_notMem h_b1, card_pair h_d1]
      have hsub : K1.image (fun y => ({z1, y} : Finset (Fin 13))) ⊆
          (L.filter fun e => e.card = 2 ∧ z1 ∈ e) ∩ Finset.univ.biUnion N := by
        intro e he; obtain ⟨y, hy, rfl⟩ := mem_image.mp he
        simp only [K1, mem_insert, mem_singleton] at hy
        rcases hy with hy_eq | hy_eq | hy_eq | hy_eq | hy_eq | hy_eq <;> rw [hy_eq]
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z1 hz1 z0 h01.symm, card_pair h01.symm, mem_insert_self _ _⟩, mem_biUnion.mpr ⟨0, mem_univ 0, by rw [pair_comm]; simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z1 hz1 z2 h12, card_pair h12, mem_insert_self _ _⟩, mem_biUnion.mpr ⟨2, mem_univ 2, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z1 hz1 a1 (hne_z z1 hz1 1 a1 ha1), card_pair (hne_z z1 hz1 1 a1 ha1), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨1, mem_univ 1, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z1 hz1 b1 (hne_z z1 hz1 3 b1 hb1W), card_pair (hne_z z1 hz1 3 b1 hb1W), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨3, mem_univ 3, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z1 hz1 d1 (hne_z z1 hz1 5 d1 hd1W), card_pair (hne_z z1 hz1 5 d1 hd1W), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨5, mem_univ 5, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z1 hz1 e1 (hne_z z1 hz1 6 e1 he1W), card_pair (hne_z z1 hz1 6 e1 he1W), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨6, mem_univ 6, by simp [N]⟩⟩
      have hinj : Set.InjOn (fun y => ({z1, y} : Finset (Fin 13))) (K1 : Set (Fin 13)) := by
        intro y1 h1 y2 h2 heq; dsimp only at heq
        have hy1ne : y1 ≠ z1 := by
          have := mem_coe.mp h1; simp only [K1, mem_insert, mem_singleton] at this
          rcases this with h | h | h | h | h | h <;> rw [h]
          · exact h01
          · exact h12.symm
          · exact (hne_z z1 hz1 1 a1 ha1).symm
          · exact (hne_z z1 hz1 3 b1 hb1W).symm
          · exact (hne_z z1 hz1 5 d1 hd1W).symm
          · exact (hne_z z1 hz1 6 e1 he1W).symm
        have hm : y1 ∈ ({z1, y2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact absurd rfl hy1ne; rfl
      calc 6 = K1.card := hK1_6.symm
        _ = (K1.image (fun y => ({z1, y} : Finset (Fin 13)))).card := (card_image_of_injOn hinj).symm
        _ ≤ _ := card_le_card hsub
    · let K2 : Finset (Fin 13) := {z0, z1, a0, c2, d2, e2}
      have hK2_6 : K2.card = 6 := by
        have h_z0 : z0 ∉ ({z1, a0, c2, d2, e2} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨h01, hne_z z0 hz0 0 a0 ha0, hne_z z0 hz0 4 c2 hc2W, hne_z z0 hz0 5 d2 hd2W, hne_z z0 hz0 6 e2 he2W⟩
        have h_z1 : z1 ∉ ({a0, c2, d2, e2} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨hne_z z1 hz1 0 a0 ha0, hne_z z1 hz1 4 c2 hc2W, hne_z z1 hz1 5 d2 hd2W, hne_z z1 hz1 6 e2 he2W⟩
        have h_a0 : a0 ∉ ({c2, d2, e2} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨fun h => (mem_sdiff.mp hc2).2 (by simp [h]), fun h => (mem_sdiff.mp hd2).2 (by simp [h]), fun h => (mem_sdiff.mp he2).2 (by simp [h])⟩
        have h_c2 : c2 ∉ ({d2, e2} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨fun h => (mem_sdiff.mp hd2).2 (by simp [h]), fun h => (mem_sdiff.mp he2).2 (by simp [h])⟩
        have h_d2 : d2 ≠ e2 := fun h => (mem_sdiff.mp he2).2 (by simp [h])
        rw [card_insert_of_notMem h_z0, card_insert_of_notMem h_z1, card_insert_of_notMem h_a0,
            card_insert_of_notMem h_c2, card_pair h_d2]
      have hsub : K2.image (fun y => ({z2, y} : Finset (Fin 13))) ⊆
          (L.filter fun e => e.card = 2 ∧ z2 ∈ e) ∩ Finset.univ.biUnion N := by
        intro e he; obtain ⟨y, hy, rfl⟩ := mem_image.mp he
        simp only [K2, mem_insert, mem_singleton] at hy
        rcases hy with hy_eq | hy_eq | hy_eq | hy_eq | hy_eq | hy_eq <;> rw [hy_eq]
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z2 hz2 z0 h02.symm, card_pair h02.symm, mem_insert_self _ _⟩, mem_biUnion.mpr ⟨1, mem_univ 1, by rw [pair_comm]; simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z2 hz2 z1 h12.symm, card_pair h12.symm, mem_insert_self _ _⟩, mem_biUnion.mpr ⟨2, mem_univ 2, by rw [pair_comm]; simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z2 hz2 a0 (hne_z z2 hz2 0 a0 ha0), card_pair (hne_z z2 hz2 0 a0 ha0), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨0, mem_univ 0, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z2 hz2 c2 (hne_z z2 hz2 4 c2 hc2W), card_pair (hne_z z2 hz2 4 c2 hc2W), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨4, mem_univ 4, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z2 hz2 d2 (hne_z z2 hz2 5 d2 hd2W), card_pair (hne_z z2 hz2 5 d2 hd2W), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨5, mem_univ 5, by simp [N]⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z z2 hz2 e2 (hne_z z2 hz2 6 e2 he2W), card_pair (hne_z z2 hz2 6 e2 he2W), mem_insert_self _ _⟩, mem_biUnion.mpr ⟨6, mem_univ 6, by simp [N]⟩⟩
      have hinj : Set.InjOn (fun y => ({z2, y} : Finset (Fin 13))) (K2 : Set (Fin 13)) := by
        intro y1 h1 y2 h2 heq; dsimp only at heq
        have hy1ne : y1 ≠ z2 := by
          have := mem_coe.mp h1; simp only [K2, mem_insert, mem_singleton] at this
          rcases this with h | h | h | h | h | h <;> rw [h]
          · exact h02
          · exact h12
          · exact (hne_z z2 hz2 0 a0 ha0).symm
          · exact (hne_z z2 hz2 4 c2 hc2W).symm
          · exact (hne_z z2 hz2 5 d2 hd2W).symm
          · exact (hne_z z2 hz2 6 e2 he2W).symm
        have hm : y1 ∈ ({z2, y2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact absurd rfl hy1ne; rfl
      calc 6 = K2.card := hK2_6.symm
        _ = (K2.image (fun y => ({z2, y} : Finset (Fin 13)))).card := (card_image_of_injOn hinj).symm
        _ ≤ _ := card_le_card hsub
  have hdeg_rem : ∀ v : Fin 13, 7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13 ∧
      (d3 v = 4 → 7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card < 13) := fun v => by
    have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3 v = 12 at h12
    have hleM : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card :=
      card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
    have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
    by_cases hvZ : v ∈ Z0
    · have h6 := hcov6 v hvZ; have h0 := (mem_filter.mp hvZ).2; exact ⟨by omega, fun h => by omega⟩
    · have hge3 := hnonZ0_ge3 v hvZ; exact ⟨by omega, fun h => by omega⟩
  exact hMno ⟨7, c3, N, hc3, hN_match, hN_disjA, fun v => (hdeg_rem v).1, fun B hB hBne => by
    -- Every vertex of B is either in Z0 or the unique d3 = 3 vertex!
    -- And NO remaining edge has both endpoints in Z0 (all 3 pairs of Z0 are in N 0, N 1, N 2)!
    have hno_Z0_edge : ∀ e ∈ (M.filter fun e => e.card = 2) \ Finset.univ.biUnion N, ¬ e ⊆ Z0 := fun e he hsub => by
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he).1).2
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
      have hx := hsub (mem_insert_self x {y}); have hy := hsub (mem_insert_of_mem (mem_singleton_self y))
      rw [hZ0_eq] at hx hy; simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals try exact hxy rfl
      · exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨0, mem_univ 0, by simp [N, pair_comm]⟩)
      · exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨1, mem_univ 1, by simp [N, pair_comm]⟩)
      · exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨0, mem_univ 0, by simp [N, pair_comm]⟩)
      · exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨2, mem_univ 2, by simp [N, pair_comm]⟩)
      · exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨1, mem_univ 1, by simp [N, pair_comm]⟩)
      · exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨2, mem_univ 2, by simp [N, pair_comm]⟩)
    have hBsub : B \ Z0 ⊆ Finset.univ.filter fun v : Fin 13 => d3 v = 3 := fun v hv => by
      have hvB := (mem_sdiff.mp hv).1; have hvnZ := (mem_sdiff.mp hv).2
      have hge3 := hnonZ0_ge3 v hvnZ; have hle4 : d3 v ≤ 4 := hd4 v
      have h13 := (mem_filter.mp (hB hvB)).2
      have hne4 : d3 v ≠ 4 := fun h => by have := (hdeg_rem v).2 h; omega
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    have hBZ_le1 : (B \ Z0).card ≤ 1 := (card_le_card hBsub).trans hd3_eq3_le1
    by_cases hBZ0 : (B ∩ Z0).Nonempty
    · obtain ⟨z, hz⟩ := hBZ0
      refine ⟨z, (mem_inter.mp hz).1, ?_⟩
      -- Any remaining edge e ⊆ B containing z has its other endpoint in B \ Z0 (size ≤ 1)!
      have hmap : ∀ e ∈ ((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter (fun e => z ∈ e ∧ e ⊆ B),
          ∃ y ∈ B \ Z0, e = {z, y} := fun e he => by
        have heM := (mem_filter.mp he).1; have hze := (mem_filter.mp he).2.1; have heB := (mem_filter.mp he).2.2
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heM).1).2
        obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hze, he2]; omega : 0 < (e.erase z).card)
        have hyz : y ≠ z := (mem_erase.mp hy).1; have hye : y ∈ e := (mem_erase.mp hy).2
        have heq : e = {z, y} := (eq_of_subset_of_card_le (insert_subset hze (singleton_subset_iff.mpr hye))
          (by rw [card_pair hyz.symm, he2])).symm
        have hynZ : y ∉ Z0 := fun h => hno_Z0_edge e heM (heq ▸ insert_subset (mem_inter.mp hz).2 (singleton_subset_iff.mpr h))
        exact ⟨y, mem_sdiff.mpr ⟨heB hye, hynZ⟩, heq⟩
      have hle : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter (fun e => z ∈ e ∧ e ⊆ B)).card ≤ (B \ Z0).card :=
        card_le_card_of_injOn (fun e => if h : e ∈ _ then (hmap e h).choose else z)
          (fun e he => by dsimp only; rw [dif_pos (mem_coe.mp he)]; exact mem_coe.mpr (hmap e (mem_coe.mp he)).choose_spec.1)
          (fun e1 h1 e2 h2 heq => by
            dsimp only at heq; rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at heq
            rw [(hmap e1 (mem_coe.mp h1)).choose_spec.2, (hmap e2 (mem_coe.mp h2)).choose_spec.2, heq])
      exact hle.trans hBZ_le1
    · -- B ∩ Z0 = ∅, so B ⊆ B \ Z0 has card ≤ 1, hence 0 edges in B!
      have hBeq : B = B \ Z0 := by
        ext v; simp only [mem_sdiff]; exact ⟨fun hv => ⟨hv, fun h => hBZ0 ⟨v, mem_inter.mpr ⟨hv, h⟩⟩⟩, fun h => h.1⟩
      have hB1 : B.card ≤ 1 := hBeq ▸ hBZ_le1
      obtain ⟨x, hxB⟩ := hBne
      refine ⟨x, hxB, ?_⟩
      suffices hempB : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) = ∅ by
        rw [hempB, card_empty]; omega
      refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
      have hle := card_le_card (mem_filter.mp he).2.2; omega⟩

set_option maxHeartbeats 800000 in
/-- Extract either `STS(9)` (`4` parallel classes of `3` triples each) or a `k`-matching of disjoint
triples (`k = 5` for `|L3| = 12`, `k = 6` for `|L3| = 13`) via `SimpleGraph.exists_isTutteViolator`. -/
private lemma tutte_matching_or_sts9 (L3 : Finset (Finset (Fin 13)))
    (hc3 : ∀ b ∈ L3, b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (p : ℕ) (hp : (p = 2 ∧ L3.card = 12) ∨ (p = 1 ∧ L3.card = 13)) :
    (∃ C : Fin 4 → Finset (Finset (Fin 13)),
      (∀ i, C i ⊆ L3) ∧ (∀ i, (C i).card = 3) ∧
      (∀ i, ∀ a ∈ C i, ∀ b ∈ C i, a ≠ b → Disjoint a b) ∧
      (∀ i j, i ≠ j → ∀ a ∈ C i, ∀ b ∈ C j, (a ∩ b).Nonempty)) ∨
    (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
      (∀ c : Fin 7, (S c).card = if c.1 < 7 - p then 6 else 3)) := by
  -- Define the padded disjointness graph G on V = ↑L3 ⊕ Fin p (|V| = 14, even!)
  let V := ↑L3 ⊕ Fin p
  let G : SimpleGraph V :=
    { Adj := fun x y => match x, y with
        | Sum.inl a, Sum.inl b => Disjoint a.1 b.1
        | Sum.inl _, Sum.inr _ => True
        | Sum.inr _, Sum.inl _ => True
        | Sum.inr i, Sum.inr j => i ≠ j
      symm := ⟨fun x y h => by
        cases x <;> cases y
        · exact h.symm
        · trivial
        · trivial
        · exact h.symm⟩
      loopless := ⟨fun x => by
        cases x with
        | inl a =>
          intro h; obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 a.1 a.2]; omega : 0 < a.1.card)
          exact Finset.disjoint_left.mp h hv hv
        | inr i => exact fun h => h rfl⟩ }
  have hcardV : Nat.card V = 14 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    rcases hp with ⟨rfl, h12⟩ | ⟨rfl, h13⟩ <;> omega
  by_cases hPM : ∃ M : G.Subgraph, M.IsPerfectMatching
  · right
    obtain ⟨M, hM⟩ := hPM
    -- Extract the L3-L3 edges of M!
    -- For each a : ↑L3, M matches a with a unique partner mate a : V.
    have hmate : ∀ x : V, ∃! y : V, M.Adj x y := fun x => hM.1 (hM.2 x)
    let mate : V → V := fun x => (hmate x).choose
    have hmate_adj : ∀ x, M.Adj x (mate x) := fun x => (hmate x).choose_spec.1
    have hmate_inv : ∀ x, mate (mate x) = x := fun x =>
      ((hmate (mate x)).choose_spec.2 x (M.adj_symm (hmate_adj x))).symm
    have hmate_ne : ∀ x, mate x ≠ x := fun x h => by
      have hxx : M.Adj x x := by have h' := hmate_adj x; rwa [h] at h'
      exact G.loopless.irrefl x (M.adj_sub hxx)
    -- Separate ↑L3 into matched-in-L3 pairs and matched-with-apex singletons!
    let paired : Finset ↑L3 := Finset.univ.filter fun a => (mate (Sum.inl a)).isLeft
    let sing : Finset ↑L3 := Finset.univ.filter fun a => (mate (Sum.inl a)).isRight
    have hsing_le : sing.card ≤ p := by
      have hinj : Set.InjOn (fun a : ↑L3 => match mate (Sum.inl a) with | Sum.inr i => i | Sum.inl _ => ⟨0, by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩) (sing : Set ↑L3) := by
        intro a1 h1 a2 h2 heq
        have h1' := (mem_filter.mp (mem_coe.mp h1)).2
        have h2' := (mem_filter.mp (mem_coe.mp h2)).2
        cases hm1 : mate (Sum.inl a1) with
        | inl _ => simp [hm1] at h1'
        | inr i1 =>
          cases hm2 : mate (Sum.inl a2) with
          | inl _ => simp [hm2] at h2'
          | inr i2 =>
            simp [hm1, hm2] at heq; subst heq
            have h1i : mate (Sum.inr i1) = Sum.inl a1 := hm1 ▸ hmate_inv (Sum.inl a1)
            have h2i : mate (Sum.inr i1) = Sum.inl a2 := hm2 ▸ hmate_inv (Sum.inl a2)
            exact Sum.inl.inj (h1i.symm.trans h2i)
      calc sing.card ≤ (Finset.univ : Finset (Fin p)).card :=
            card_le_card_of_injOn _ (fun _ _ => mem_coe.mpr (mem_univ _)) hinj
        _ = p := by simp
    -- Form the Finset of unordered pairs {a, b} in paired
    let pairOf (a : ↑L3) : Finset ↑L3 := match mate (Sum.inl a) with | Sum.inl b => {a, b} | Sum.inr _ => {a}
    let Pset : Finset (Finset ↑L3) := paired.image pairOf
    have hpair_card2 : ∀ e ∈ Pset, e.card = 2 := fun e he => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      have ha' := (mem_filter.mp ha).2
      cases hm : mate (Sum.inl a) with
      | inr _ => simp [hm] at ha'
      | inl b =>
        dsimp only [pairOf]; rw [hm]
        exact card_pair (fun h => hmate_ne (Sum.inl a) (by rw [hm, h]))
    have hPset_disj : ∀ e1 ∈ Pset, ∀ e2 ∈ Pset, e1 ≠ e2 → Disjoint e1 e2 := fun e1 h1 e2 h2 hne => by
      obtain ⟨a1, ha1, rfl⟩ := mem_image.mp h1
      obtain ⟨a2, ha2, rfl⟩ := mem_image.mp h2
      have h1' := (mem_filter.mp ha1).2; have h2' := (mem_filter.mp ha2).2
      cases hm1 : mate (Sum.inl a1) with
      | inr _ => simp [hm1] at h1'
      | inl b1 =>
        cases hm2 : mate (Sum.inl a2) with
        | inr _ => simp [hm2] at h2'
        | inl b2 =>
          dsimp only [pairOf] at hne ⊢; rw [hm1, hm2] at hne ⊢; dsimp only at hne ⊢
          refine Finset.disjoint_left.mpr fun x hx1 hx2 => hne ?_
          simp only [mem_insert, mem_singleton] at hx1 hx2
          have hb1m : mate (Sum.inl b1) = Sum.inl a1 := hm1 ▸ hmate_inv (Sum.inl a1)
          have hb2m : mate (Sum.inl b2) = Sum.inl a2 := hm2 ▸ hmate_inv (Sum.inl a2)
          rcases hx1 with h1x | h1x <;> rcases hx2 with h2x | h2x
          · have : a1 = a2 := h1x.symm.trans h2x
            have : b1 = b2 := Sum.inl.inj (by rw [← hm1, ← hm2, ‹a1 = a2›])
            rw [‹a1 = a2›, ‹b1 = b2›]
          · have : a1 = b2 := h1x.symm.trans h2x
            have : b1 = a2 := Sum.inl.inj (by rw [← hm1, ‹a1 = b2›, hb2m])
            rw [‹a1 = b2›, ‹b1 = a2›, pair_comm]
          · have : b1 = a2 := h1x.symm.trans h2x
            have : a1 = b2 := Sum.inl.inj (by rw [← hb1m, ‹b1 = a2›, hm2])
            rw [‹a1 = b2›, ‹b1 = a2›, pair_comm]
          · have : b1 = b2 := h1x.symm.trans h2x
            have : a1 = a2 := Sum.inl.inj (by rw [← hb1m, ‹b1 = b2›, hb2m])
            rw [‹a1 = a2›, ‹b1 = b2›]
    have hPset_union : Pset.biUnion id = paired := by
      ext x; simp only [mem_biUnion, id, mem_image, Pset]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
        have ha' := (mem_filter.mp ha).2
        cases hm : mate (Sum.inl a) with
        | inr _ => simp [hm] at ha'
        | inl b =>
          dsimp only [pairOf] at hx; rw [hm] at hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with hxa | hxb
          · rw [hxa]; exact ha
          · have hbm : mate (Sum.inl b) = Sum.inl a := hm ▸ hmate_inv (Sum.inl a)
            rw [hxb]; exact mem_filter.mpr ⟨mem_univ b, by simp [hbm]⟩
      · intro hx; refine ⟨pairOf x, ⟨x, hx, rfl⟩, ?_⟩
        cases hm : mate (Sum.inl x) with
        | inl b => simp [pairOf, hm]
        | inr _ => simp [pairOf, hm]
    have h2P : 2 * Pset.card = paired.card := by
      rw [← hPset_union, card_biUnion (s := Pset) (t := id) (fun e1 h1 e2 h2 hne => hPset_disj e1 h1 e2 h2 hne)]
      simp only [id]
      rw [sum_congr rfl hpair_card2, sum_const, smul_eq_mul, mul_comm]
    have hps_sum : paired.card + sing.card = L3.card := by
      have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset ↑L3)) (p := fun a => (mate (Sum.inl a)).isLeft)
      have hnot : (Finset.univ.filter fun a : ↑L3 => ¬ (mate (Sum.inl a)).isLeft) = sing := by
        ext a; simp only [mem_filter, mem_univ, true_and, sing]; cases mate (Sum.inl a) <;> simp
      rw [hnot, card_univ, Fintype.card_coe] at hsp; exact hsp
    have hP_ge : 7 - p ≤ Pset.card := by rcases hp with ⟨rfl, h12⟩ | ⟨rfl, h13⟩ <;> omega
    -- Take a subset P0 ⊆ Pset of size (7 - p), leaving exactly p singletons!
    obtain ⟨P0, hP0sub, hP0card⟩ := exists_subset_card_eq hP_ge
    let U0 : Finset ↑L3 := P0.biUnion id
    have hU0_card : U0.card = 2 * (7 - p) := by
      dsimp only [U0]
      rw [card_biUnion (s := P0) (t := id) (fun e1 h1 e2 h2 hne => hPset_disj e1 (hP0sub h1) e2 (hP0sub h2) hne)]
      simp only [id]
      rw [sum_congr rfl (fun e he => hpair_card2 e (hP0sub he)), sum_const, smul_eq_mul, hP0card, mul_comm]
    let Rem : Finset ↑L3 := Finset.univ \ U0
    have hRem_card : Rem.card = p := by
      rw [card_sdiff_of_subset (subset_univ U0), card_univ, Fintype.card_coe, hU0_card]
      rcases hp with ⟨rfl, h12⟩ | ⟨rfl, h13⟩ <;> omega
    -- Enumerate P0 by Fin (7 - p) and Rem by Fin p!
    let fP : ↑P0 ≃ Fin (7 - p) := Finset.equivFinOfCardEq hP0card
    let fR : ↑Rem ≃ Fin p := Finset.equivFinOfCardEq hRem_card
    let cls : Fin 7 → Finset ↑L3 := fun c =>
      if hc : c.1 < 7 - p then (fP.symm ⟨c.1, hc⟩).1 else {(fR.symm ⟨c.1 - (7 - p), by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩).1}
    have hcls_disj : ∀ c : Fin 7, ∀ A ∈ cls c, ∀ B ∈ cls c, A ≠ B → Disjoint A.1 B.1 := fun c A hA B hB hne => by
      dsimp only [cls] at hA hB
      split_ifs at hA hB with hc
      · have heP : (fP.symm ⟨c.1, hc⟩).1 ∈ Pset := hP0sub (fP.symm ⟨c.1, hc⟩).2
        obtain ⟨a, ha, heq⟩ := mem_image.mp heP
        have ha' := (mem_filter.mp ha).2
        cases hm : mate (Sum.inl a) with
        | inr _ => simp [hm] at ha'
        | inl b =>
          rw [← heq] at hA hB; dsimp only [pairOf] at hA hB; rw [hm] at hA hB; dsimp only at hA hB
          simp only [mem_insert, mem_singleton] at hA hB
          have hadj : Disjoint a.1 b.1 := by
            have := M.adj_sub (hm ▸ hmate_adj (Sum.inl a)); exact this
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
          · exact absurd rfl hne
          · exact hadj
          · exact hadj.symm
          · exact absurd rfl hne
      · simp only [mem_singleton] at hA hB; exact absurd (hA.trans hB.symm) hne
    have hcls_part : ∀ A : ↑L3, ∃! c : Fin 7, A ∈ cls c := fun A => by
      by_cases hAU : A ∈ U0
      · obtain ⟨e, heP0, hAe⟩ := mem_biUnion.mp hAU
        let idx := fP ⟨e, heP0⟩
        refine ⟨⟨idx.1, by omega⟩, ?_, ?_⟩
        · dsimp only [cls]; rw [dif_pos idx.2]
          have hsym : fP.symm ⟨idx.1, idx.2⟩ = ⟨e, heP0⟩ := by
            have : (⟨idx.1, idx.2⟩ : Fin (7 - p)) = fP ⟨e, heP0⟩ := rfl
            rw [this, Equiv.symm_apply_apply]
          rw [hsym]; exact hAe
        · intro c' hc'; dsimp only [cls] at hc'; split_ifs at hc' with hc'lt
          · have heq : (fP.symm ⟨c'.1, hc'lt⟩).1 = e := by
              by_contra hne
              exact Finset.disjoint_left.mp (hPset_disj _ (hP0sub (fP.symm _).2) _ (hP0sub heP0) hne) hc' hAe
            have h1 : fP.symm ⟨c'.1, hc'lt⟩ = ⟨e, heP0⟩ := Subtype.ext heq
            have h2 := congrArg fP h1; rw [Equiv.apply_symm_apply] at h2
            exact Fin.ext (show c'.1 = idx.1 from congrArg Fin.val h2)
          · rw [mem_singleton] at hc'
            exact absurd hAU (hc' ▸ (mem_sdiff.mp (fR.symm _).2).2)
      · have hAR : A ∈ Rem := mem_sdiff.mpr ⟨mem_univ A, hAU⟩
        let idx := fR ⟨A, hAR⟩
        refine ⟨⟨7 - p + idx.1, by have := idx.2; rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩, ?_, ?_⟩
        · dsimp only [cls]; rw [dif_neg (by omega)]
          have : (⟨7 - p + idx.1 - (7 - p), by have := idx.2; rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩ : Fin p) = idx := Fin.ext (by dsimp only; omega)
          rw [this]; simp [idx]
        · intro c' hc'; dsimp only [cls] at hc'; split_ifs at hc' with hc'lt
          · exact absurd (mem_biUnion.mpr ⟨_, (fP.symm ⟨c'.1, hc'lt⟩).2, hc'⟩) hAU
          · rw [mem_singleton] at hc'
            have h1 : fR.symm ⟨c'.1 - (7 - p), _⟩ = ⟨A, hAR⟩ := Subtype.ext hc'.symm
            have h2 := congrArg fR h1; rw [Equiv.apply_symm_apply] at h2
            have hv := congrArg Fin.val h2; dsimp at hv
            exact Fin.ext (by dsimp only; omega)
    let c3 : ↑L3 → Fin 7 := fun A => (hcls_part A).choose
    have hc3_mem : ∀ A, A ∈ cls (c3 A) := fun A => (hcls_part A).choose_spec.1
    have hc3_eq : ∀ A c, A ∈ cls c → c3 A = c := fun A c h => (hcls_part A).choose_spec.2 c h |>.symm
    let S : Fin 7 → Finset (Fin 13) := fun c => (cls c).biUnion fun A => A.1
    refine ⟨c3, S, fun A B hAB hinter => ?_, fun c v => ?_, fun c => ?_⟩
    · intro heq
      have hB : B ∈ cls (c3 A) := heq ▸ hc3_mem B
      obtain ⟨v, hv⟩ := hinter
      exact Finset.disjoint_left.mp (hcls_disj (c3 A) A (hc3_mem A) B hB hAB) (mem_inter.mp hv).1 (mem_inter.mp hv).2
    · simp only [S, mem_biUnion]
      exact ⟨fun ⟨A, hAc, hvA⟩ => ⟨A, hc3_eq A c hAc, hvA⟩, fun ⟨A, hAc, hvA⟩ => ⟨A, hAc ▸ hc3_mem A, hvA⟩⟩
    · rw [card_biUnion (fun A hA B hB hne => hcls_disj c A hA B hB hne)]
      rw [sum_congr rfl (fun A _ => hc3 A.1 A.2), sum_const, smul_eq_mul]
      dsimp only [cls]; split_ifs with hc
      · rw [hpair_card2 _ (hP0sub (fP.symm ⟨c.1, hc⟩).2)]
      · rw [card_singleton]
  · -- No perfect matching in G -> Tutte violator u!
    left
    push Not at hPM
    obtain ⟨u, hu⟩ := SimpleGraph.exists_isTutteViolator hPM (by rw [hcardV]; exact ⟨7, rfl⟩)
    -- Step 1: Every apex (Sum.inr i) must be in u (otherwise G - u is connected, ≤ 1 component!)
    have hall_apex : ∀ i : Fin p, (Sum.inr i : V) ∈ u := fun i => by
      by_contra hnot
      -- Every vertex in G - u is reachable from Sum.inr i (distance ≤ 1)!
      let H := (⊤ : G.Subgraph).deleteVerts u
      have hconn : ∀ x : H.verts, H.coe.Reachable ⟨Sum.inr i, ⟨trivial, hnot⟩⟩ x := fun x => by
        by_cases hx : x = ⟨Sum.inr i, ⟨trivial, hnot⟩⟩
        · rw [hx]
        · refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.Subgraph.coe_adj]
          refine ⟨⟨trivial, hnot⟩, x.2, ?_⟩
          change G.Adj (Sum.inr i) x.1
          cases hxv : x.1 with
          | inl a => trivial
          | inr j => exact fun h => hx (Subtype.ext (by dsimp only; rw [hxv, h]))
      have h1 : H.coe.oddComponents.ncard ≤ 1 := by
        have hsub : H.coe.oddComponents ⊆ {H.coe.connectedComponentMk ⟨Sum.inr i, ⟨trivial, hnot⟩⟩} := fun C _ => by
          obtain ⟨x, rfl⟩ := C.exists_rep
          exact Set.mem_singleton_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr (hconn x).symm)
        exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
      have hu0 : u.ncard = 0 := by
        have hu' : u.ncard < H.coe.oddComponents.ncard := hu
        omega
      have huemp : u = ∅ := (Set.ncard_eq_zero (Set.toFinite u)).mp hu0
      have hcard_H : Nat.card H.verts = 14 := by
        have hbij : H.verts = Set.univ := by ext x; simp [H, huemp]
        rw [hbij, Nat.card_coe_set_eq, Set.ncard_univ, hcardV]
      -- Since 14 is even and H.coe is connected, its single component has even size 14 -> 0 odd components!
      have hodd0 : H.coe.oddComponents = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun C hC => by
        have hCeq : C = H.coe.connectedComponentMk ⟨Sum.inr i, ⟨trivial, hnot⟩⟩ := by
          obtain ⟨x, rfl⟩ := C.exists_rep
          exact SimpleGraph.ConnectedComponent.eq.mpr (hconn x).symm
        have hsupp : C.supp = Set.univ := by
          ext x; simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true, hCeq]
          exact SimpleGraph.ConnectedComponent.eq.mpr (hconn x).symm
        have hodd : Odd C.supp.ncard := hC
        rw [hsupp, Set.ncard_univ, hcard_H] at hodd
        obtain ⟨k, hk⟩ := hodd; omega
      dsimp only [SimpleGraph.IsTutteViolator] at hu
      rw [hodd0, Set.ncard_empty] at hu; omega
    -- Step 2: Pull u back to S ⊆ L3 (|u| = |S| + p), and components of H = G - u to subsets of L3 \ S!
    let S : Finset (Finset (Fin 13)) := L3.filter fun b => ∃ hb : b ∈ L3, (Sum.inl ⟨b, hb⟩ : V) ∈ u
    have hSL : S ⊆ L3 := filter_subset _ _
    have hu_card : u.ncard = S.card + p := by
      let uL : Finset ↑L3 := Finset.univ.filter fun a => (Sum.inl a : V) ∈ u
      have hu_eq : u.toFinset = uL.image Sum.inl ∪ (Finset.univ : Finset (Fin p)).image Sum.inr := by
        ext x; simp only [Set.mem_toFinset, mem_union, mem_image, mem_filter, mem_univ, true_and, uL]
        cases x with
        | inl a =>
          exact ⟨fun h => Or.inl ⟨a, h, rfl⟩, fun h => by
            rcases h with ⟨a1, h1, h2⟩ | ⟨i, hi⟩
            · exact Sum.inl.inj h2 ▸ h1
            · exact absurd hi Sum.inr_ne_inl⟩
        | inr i => simp [hall_apex i]
      have hdj : Disjoint (uL.image Sum.inl) ((Finset.univ : Finset (Fin p)).image Sum.inr) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨a, _, rfl⟩ := mem_image.mp h1; obtain ⟨i, _, hi⟩ := mem_image.mp h2; exact Sum.inr_ne_inl hi
      have huL_eq : uL.card = S.card := card_bij (fun a _ => a.1)
        (fun a ha => mem_filter.mpr ⟨a.2, a.2, (mem_filter.mp ha).2⟩)
        (fun a1 _ a2 _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.choose_spec⟩, rfl⟩)
      rw [Set.ncard_eq_toFinset_card', hu_eq, card_union_of_disjoint hdj,
          card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective,
          huL_eq, card_univ, Fintype.card_fin]
    let H := (⊤ : G.Subgraph).deleteVerts u
    let oddC : Finset (SimpleGraph.ConnectedComponent H.coe) := H.coe.oddComponents.toFinset
    have hodd_gt : S.card + p < oddC.card := by
      rw [← hu_card, ← Set.ncard_eq_toFinset_card']; exact hu
    -- Map each component C to its Finset of triples compSet C ⊆ L3 \ S!
    let proj : H.verts → Finset (Fin 13) := fun x => match x.1 with | Sum.inl a => a.1 | Sum.inr _ => ∅
    have hproj_mem : ∀ x : H.verts, proj x ∈ L3 \ S := fun x => by
      cases hx : x.1 with
      | inr i => exact absurd (hall_apex i) (hx ▸ x.2.2)
      | inl a =>
        dsimp only [proj]; rw [hx]
        exact mem_sdiff.mpr ⟨a.2, fun h => (hx ▸ x.2.2) (mem_filter.mp h).2.choose_spec⟩
    have hproj_inj : Function.Injective proj := fun x y hxy => by
      cases hx : x.1 with
      | inr i => exact absurd (hall_apex i) (hx ▸ x.2.2)
      | inl a =>
        cases hy : y.1 with
        | inr j => exact absurd (hall_apex j) (hy ▸ y.2.2)
        | inl b =>
          dsimp only [proj] at hxy; rw [hx, hy] at hxy; dsimp only at hxy
          exact Subtype.ext (by rw [hx, hy]; exact congrArg Sum.inl (Subtype.ext hxy))
    let compSet (C : SimpleGraph.ConnectedComponent H.coe) : Finset (Finset (Fin 13)) :=
      C.supp.toFinset.image proj
    have hcomp_card : ∀ C, (compSet C).card = C.supp.ncard := fun C => by
      rw [card_image_of_injective _ hproj_inj, Set.ncard_eq_toFinset_card']
    have hcomp_odd : ∀ C ∈ oddC, Odd (compSet C).card := fun C hC => by
      rw [hcomp_card]
      have hC' : C ∈ H.coe.oddComponents := Set.mem_toFinset.mp hC
      exact hC'
    have hcomp_sub : ∀ C, compSet C ⊆ L3 \ S := fun C b hb => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hb; exact hproj_mem x
    have hcomp_disj : ∀ C1 C2, C1 ≠ C2 → Disjoint (compSet C1) (compSet C2) := fun C1 C2 hne =>
      Finset.disjoint_left.mpr fun b h1 h2 => by
        obtain ⟨x1, hx1, rfl⟩ := mem_image.mp h1
        obtain ⟨x2, hx2, hxeq⟩ := mem_image.mp h2
        have hx12 : x1 = x2 := hproj_inj hxeq.symm
        subst hx12
        have hC1 : H.coe.connectedComponentMk x1 = C1 := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hx1
        have hC2 : H.coe.connectedComponentMk x1 = C2 := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hx2
        exact hne (hC1.symm.trans hC2)
    -- Distinct components have all cross-pairs intersecting!
    have hcomp_hit : ∀ C1 C2, C1 ≠ C2 → ∀ a ∈ compSet C1, ∀ b ∈ compSet C2, (a ∩ b).Nonempty := fun C1 C2 hne a ha b hb => by
      obtain ⟨x1, hx1, rfl⟩ := mem_image.mp ha
      obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hb
      by_contra hnot
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnot
      have hadj : H.coe.Adj x1 x2 := by
        rw [SimpleGraph.Subgraph.coe_adj]
        refine ⟨x1.2, x2.2, ?_⟩
        change G.Adj x1.1 x2.1
        cases h1 : x1.1 with
        | inr i => exact absurd (hall_apex i) (h1 ▸ x1.2.2)
        | inl a1 =>
          cases h2 : x2.1 with
          | inr j => exact absurd (hall_apex j) (h2 ▸ x2.2.2)
          | inl a2 => dsimp only [proj] at hnot; rw [h1, h2] at hnot; dsimp only at hnot; exact hnot
      have hC1 : H.coe.connectedComponentMk x1 = C1 := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hx1
      have hC2 : H.coe.connectedComponentMk x2 = C2 := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hx2
      exact hne (hC1.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hC2))
    -- Parity: ∑_{C ∈ allC} |compSet C| = |L3 \ S| = (14 - p) - |S|, so oddC.card ≡ |S| + p (mod 2)!
    have hodd_parity : (oddC.card + (S.card + p)) % 2 = 0 := by
      let allC : Finset (SimpleGraph.ConnectedComponent H.coe) := Finset.univ
      have hsum_all : ∑ C ∈ allC, (compSet C).card = (L3 \ S).card := by
        rw [← card_biUnion (fun C1 _ C2 _ hne => hcomp_disj C1 C2 hne)]
        congr 1; ext b; simp only [mem_biUnion, mem_univ, true_and, allC]
        constructor
        · rintro ⟨C, hb⟩; exact hcomp_sub C hb
        · intro hb
          have hbL := (mem_sdiff.mp hb).1; have hbS := (mem_sdiff.mp hb).2
          have hnotu : (Sum.inl ⟨b, hbL⟩ : V) ∉ u := fun h => hbS (mem_filter.mpr ⟨hbL, hbL, h⟩)
          let x : H.verts := ⟨Sum.inl ⟨b, hbL⟩, ⟨trivial, hnotu⟩⟩
          exact ⟨H.coe.connectedComponentMk x, mem_image.mpr ⟨x, by simp [SimpleGraph.ConnectedComponent.mem_supp_iff], rfl⟩⟩
      have hrem_eq : (L3 \ S).card + S.card + p = 14 := by
        have hS_le : S.card ≤ L3.card := card_le_card hSL
        rw [card_sdiff_of_subset hSL]; rcases hp with ⟨rfl, h12⟩ | ⟨rfl, h13⟩ <;> omega
      have hmod : (∑ C ∈ allC, (compSet C).card) % 2 = oddC.card % 2 := by
        have hstep : ∀ C ∈ allC, (compSet C).card % 2 = if C ∈ oddC then 1 else 0 := fun C _ => by
          by_cases hC : C ∈ oddC
          · rw [if_pos hC]; obtain ⟨k, hk⟩ := hcomp_odd C hC; omega
          · rw [if_neg hC]
            have hev : ¬ Odd (compSet C).card := fun h => hC (Set.mem_toFinset.mpr (by
              change Odd C.supp.ncard; rw [← hcomp_card]; exact h))
            rw [Nat.not_odd_iff_even] at hev; obtain ⟨k, hk⟩ := hev; omega
        calc (∑ C ∈ allC, (compSet C).card) % 2
            = (∑ C ∈ allC, (compSet C).card % 2) % 2 := Finset.sum_nat_mod _ _ _
          _ = (∑ C ∈ allC, if C ∈ oddC then 1 else 0) % 2 := by rw [sum_congr rfl hstep]
          _ = oddC.card % 2 := by rw [← card_filter]; congr 2; ext C; simp [allC]
      omega
    have hodd_ge : S.card + p + 2 ≤ oddC.card := by omega
    -- No K7 implies oddC.card ≤ 6!
    have hodd_le6 : oddC.card ≤ 6 := by
      by_contra hgt; push Not at hgt
      obtain ⟨O7, hO7sub, hO7card⟩ := exists_subset_card_eq (show 7 ≤ oddC.card by omega)
      have hrep : ∀ C ∈ O7, ∃ b ∈ compSet C, True := fun C hC => by
        obtain ⟨k, hk⟩ := hcomp_odd C (hO7sub hC)
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (compSet C).card); exact ⟨b, hb, trivial⟩
      let f : SimpleGraph.ConnectedComponent H.coe → Finset (Fin 13) := fun C =>
        if h : C ∈ O7 then (hrep C h).choose else ∅
      have hfinj : Set.InjOn f (O7 : Set _) := fun C1 h1 C2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        exact Finset.disjoint_left.mp (hcomp_disj C1 C2 hne) (hrep C1 h1').choose_spec.1 (heq ▸ (hrep C2 h2').choose_spec.1)
      let K7 := O7.image f
      have hK7_7 : K7.card = 7 := by rw [card_image_of_injOn hfinj, hO7card]
      have hK7_sub : K7 ⊆ L3 := fun b hb => by
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hb; dsimp only [f]; rw [dif_pos hC]
        exact (mem_sdiff.mp (hcomp_sub C (hrep C hC).choose_spec.1)).1
      exact hnoK7 K7 hK7_sub hK7_7 fun a ha b hb => by
        obtain ⟨C1, hC1, rfl⟩ := mem_image.mp ha; obtain ⟨C2, hC2, rfl⟩ := mem_image.mp hb
        dsimp only [f]; rw [dif_pos hC1, dif_pos hC2]
        by_cases h12 : C1 = C2
        · subst h12; rw [inter_self]
          exact card_pos.mp (by rw [hc3 _ (mem_sdiff.mp (hcomp_sub C1 (hrep C1 hC1).choose_spec.1)).1]; omega)
        · exact hcomp_hit C1 C2 h12 _ (hrep C1 hC1).choose_spec.1 _ (hrep C2 hC2).choose_spec.1
    -- Component size lower bound from deg_H(a) ≥ L3.card - 10 = 4 - p!
    have hcomp_lb : ∀ C ∈ oddC, (4 - p) - S.card + 1 ≤ (compSet C).card := fun C hC => by
      obtain ⟨k, hk⟩ := hcomp_odd C hC
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (compSet C).card)
      have haL : a ∈ L3 := (mem_sdiff.mp (hcomp_sub C ha)).1
      have hd := disj_cnt_ge L3 hc3 hd4 a haL
      have hdj_sub : (L3.filter fun b => Disjoint a b) \ S ⊆ (compSet C).erase a := fun b hb => by
        have hbL := (mem_filter.mp (mem_sdiff.mp hb).1).1
        have hba := (mem_filter.mp (mem_sdiff.mp hb).1).2
        have hbS := (mem_sdiff.mp hb).2
        have hbne : b ≠ a := fun h => by
          subst h; obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 b hbL]; omega : 0 < b.card)
          exact Finset.disjoint_left.mp hba hv hv
        refine mem_erase.mpr ⟨hbne, ?_⟩
        -- b ∈ L3 \ S is disjoint from a ∈ compSet C, so b is in the SAME component C!
        obtain ⟨x1, hx1, hxa⟩ := mem_image.mp ha
        have hnotu : (Sum.inl ⟨b, hbL⟩ : V) ∉ u := fun h => hbS (mem_filter.mpr ⟨hbL, hbL, h⟩)
        let x2 : H.verts := ⟨Sum.inl ⟨b, hbL⟩, ⟨trivial, hnotu⟩⟩
        have hadj : H.coe.Adj x1 x2 := by
          rw [SimpleGraph.Subgraph.coe_adj]
          refine ⟨x1.2, x2.2, ?_⟩
          change G.Adj x1.1 x2.1
          cases h1 : x1.1 with
          | inr i => exact absurd (hall_apex i) (h1 ▸ x1.2.2)
          | inl a1 => dsimp only [proj] at hxa; rw [h1] at hxa; dsimp only at hxa; dsimp only [G, x2]; rw [hxa]; exact hba
        have hC2 : H.coe.connectedComponentMk x2 = C :=
          (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans (by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hx1)
        exact mem_image.mpr ⟨x2, by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hC2, rfl⟩
      have hle := card_le_card hdj_sub
      rw [card_erase_of_mem ha] at hle
      have hsd := card_sdiff_add_card_inter (L3.filter fun b => Disjoint a b) S
      have hin : ((L3.filter fun b => Disjoint a b) ∩ S).card ≤ S.card := card_le_card inter_subset_right
      rcases hp with ⟨rfl, h12⟩ | ⟨rfl, h13⟩ <;> omega
    have hsum_odd_le : ∑ C ∈ oddC, (compSet C).card ≤ (L3 \ S).card := by
      rw [← card_biUnion (fun C1 _ C2 _ hne => hcomp_disj C1 C2 hne)]
      exact card_le_card (biUnion_subset.mpr fun C _ => hcomp_sub C)
    have hrem_eq : (L3 \ S).card = (14 - p) - S.card := by
      rw [card_sdiff_of_subset hSL]; rcases hp with ⟨rfl, h12⟩ | ⟨rfl, h13⟩ <;> omega
    -- Now S.card + p ≤ 4! Split on S.card + p ∈ {2, 3, 4} (remember p ∈ {1, 2}):
    have hSp_le4 : S.card + p ≤ 4 := by omega
    by_cases hSp2 : S.card + p = 2
    · -- Either (p=2, |S|=0) or (p=1, |S|=1): oddC.card ≥ 4 and every odd comp has size ≥ 3!
      -- Since 4 × 3 = 12 = |L3 \ S|, oddC.card = 4 and EVERY odd comp has size 3 (hence a K_3 in H = 3 disjoint triples)!
      have hge3 : ∀ C ∈ oddC, 3 ≤ (compSet C).card := fun C hC => by
        have h1 := hcomp_lb C hC; rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hsum_ge : 3 * oddC.card ≤ ∑ C ∈ oddC, (compSet C).card := by
        calc 3 * oddC.card = ∑ _C ∈ oddC, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ oddC, (compSet C).card := sum_le_sum hge3
      have hodd4 : oddC.card = 4 := by omega
      have hall3 : ∀ C ∈ oddC, (compSet C).card = 3 := fun C hC => by
        by_contra hne
        have hge4 : 4 ≤ (compSet C).card := by have := hge3 C hC; omega
        have hrest : 3 * (oddC.card - 1) ≤ ∑ C' ∈ oddC.erase C, (compSet C').card := by
          calc 3 * (oddC.card - 1) = ∑ _C' ∈ oddC.erase C, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hC, mul_comm]
            _ ≤ _ := sum_le_sum fun C' hC' => hge3 C' (mem_of_mem_erase hC')
        rw [← add_sum_erase oddC _ hC] at hsum_odd_le; omega
      -- Since every C ∈ oddC has size 3 and every a ∈ compSet C has ≥ 2 disjoint triples inside compSet C,
      -- ALL pairs in compSet C are disjoint!
      have hC_disj_all : ∀ C ∈ oddC, ∀ a ∈ compSet C, ∀ b ∈ compSet C, a ≠ b → Disjoint a b := fun C hC a ha b hb hne => by
        have haL := (mem_sdiff.mp (hcomp_sub C ha)).1
        have hd := disj_cnt_ge L3 hc3 hd4 a haL
        have hdj_sub : (L3.filter fun x => Disjoint a x) \ S ⊆ (compSet C).erase a := fun x hx => by
          have hxL := (mem_filter.mp (mem_sdiff.mp hx).1).1
          have hxa := (mem_filter.mp (mem_sdiff.mp hx).1).2
          have hxS := (mem_sdiff.mp hx).2
          have hxne : x ≠ a := fun h => by
            subst h; obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 x hxL]; omega : 0 < x.card)
            exact Finset.disjoint_left.mp hxa hv hv
          refine mem_erase.mpr ⟨hxne, ?_⟩
          obtain ⟨x1, hx1, hxa1⟩ := mem_image.mp ha
          have hnotu : (Sum.inl ⟨x, hxL⟩ : V) ∉ u := fun h => hxS (mem_filter.mpr ⟨hxL, hxL, h⟩)
          let x2 : H.verts := ⟨Sum.inl ⟨x, hxL⟩, ⟨trivial, hnotu⟩⟩
          have hadj : H.coe.Adj x1 x2 := by
            rw [SimpleGraph.Subgraph.coe_adj]
            refine ⟨x1.2, x2.2, ?_⟩
            change G.Adj x1.1 x2.1
            cases h1 : x1.1 with
            | inr i => exact absurd (hall_apex i) (h1 ▸ x1.2.2)
            | inl a1 => dsimp only [proj] at hxa1; rw [h1] at hxa1; dsimp only at hxa1; dsimp only [G, x2]; rw [hxa1]; exact hxa
          have hC2 : H.coe.connectedComponentMk x2 = C :=
            (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans (by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hx1)
          exact mem_image.mpr ⟨x2, by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hC2, rfl⟩
        have hsd := card_sdiff_add_card_inter (L3.filter fun x => Disjoint a x) S
        have hin : ((L3.filter fun x => Disjoint a x) ∩ S).card ≤ S.card := card_le_card inter_subset_right
        have h2 : 2 ≤ ((L3.filter fun x => Disjoint a x) \ S).card := by rcases hp with ⟨rfl, h12⟩ | ⟨rfl, h13⟩ <;> omega
        have heq : (L3.filter fun x => Disjoint a x) \ S = (compSet C).erase a :=
          eq_of_subset_of_card_le hdj_sub (by rw [card_erase_of_mem ha, hall3 C hC]; exact h2)
        have hbmem : b ∈ (L3.filter fun x => Disjoint a x) \ S := heq.symm ▸ mem_erase.mpr ⟨hne.symm, hb⟩
        exact (mem_filter.mp (mem_sdiff.mp hbmem).1).2
      let e4 := Finset.equivFinOfCardEq hodd4
      refine ⟨fun i => compSet (e4.symm i).1, fun i => (hcomp_sub _).trans sdiff_subset,
        fun i => hall3 _ (e4.symm i).2, fun i => hC_disj_all _ (e4.symm i).2,
        fun i j hij => hcomp_hit _ _ (fun h => hij (e4.symm.injective (Subtype.ext h)))⟩
    · by_cases hSp3 : S.card + p = 3
      · -- (p=2, |S|=1) or (p=1, |S|=2): oddC.card ≥ 5, every comp has size ≥ 2, hence every odd comp has size ≥ 3!
        -- 5 × 3 = 15 > 11 = |L3 \ S|! Contradiction!
        have hge3 : ∀ C ∈ oddC, 3 ≤ (compSet C).card := fun C hC => by
          have h1 := hcomp_lb C hC
          obtain ⟨k, hk⟩ := hcomp_odd C hC
          rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        have hsum_ge : 3 * oddC.card ≤ ∑ C ∈ oddC, (compSet C).card := by
          calc 3 * oddC.card = ∑ _C ∈ oddC, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum hge3
        omega
      · by_cases hSp1 : S.card + p = 1
        · -- (p=1, |S|=0): oddC.card ≥ 3, every comp has size ≥ 4, hence every odd comp has size ≥ 5!
          -- 3 × 5 = 15 > 13 = |L3 \ S|! Contradiction!
          have hge5 : ∀ C ∈ oddC, 5 ≤ (compSet C).card := fun C hC => by
            have h1 := hcomp_lb C hC
            obtain ⟨k, hk⟩ := hcomp_odd C hC
            rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          have hsum_ge : 5 * oddC.card ≤ ∑ C ∈ oddC, (compSet C).card := by
            calc 5 * oddC.card = ∑ _C ∈ oddC, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum hge5
          omega
        · -- S.card + p = 4: (p=2, |S|=2) or (p=1, |S|=3), |L3 \ S| = 10, oddC.card = 6!
          -- At least 4 odd components are singletons (if ≤ 3 singletons, ≥ 3 comps of size ≥ 3 -> 3 + 9 = 12 > 10)!
          have hSp4 : S.card + p = 4 := by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          have hSge2 : 2 ≤ S.card := by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          have hodd6 : oddC.card = 6 := by omega
          let singC := oddC.filter fun C => (compSet C).card = 1
          have hsingC_ge4 : 4 ≤ singC.card := by
            by_contra hlt; push Not at hlt
            have hge3 : ∀ C ∈ oddC \ singC, 3 ≤ (compSet C).card := fun C hC => by
              obtain ⟨k, hk⟩ := hcomp_odd C (mem_sdiff.mp hC).1
              have hne1 : (compSet C).card ≠ 1 := fun h => (mem_sdiff.mp hC).2 (mem_filter.mpr ⟨(mem_sdiff.mp hC).1, h⟩)
              omega
            have hsplit : ∑ C ∈ oddC, (compSet C).card =
                (∑ C ∈ singC, (compSet C).card) + ∑ C ∈ oddC \ singC, (compSet C).card :=
              (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
            have h1 : ∑ C ∈ singC, (compSet C).card = singC.card := by
              rw [sum_congr rfl fun C hC => (mem_filter.mp hC).2, sum_const, smul_eq_mul, mul_one]
            have h2 : 3 * (oddC \ singC).card ≤ ∑ C ∈ oddC \ singC, (compSet C).card := by
              calc 3 * (oddC \ singC).card = ∑ _C ∈ oddC \ singC, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ _ := sum_le_sum hge3
            have hsd : (oddC \ singC).card = 6 - singC.card := by rw [card_sdiff_of_subset (filter_subset _ _), hodd6]
            omega
          obtain ⟨O4, hO4sub, hO4card⟩ := exists_subset_card_eq hsingC_ge4
          have hrep : ∀ C ∈ O4, ∃ a, compSet C = {a} := fun C hC => card_eq_one.mp (mem_filter.mp (hO4sub hC)).2
          have hrep_mem : ∀ C (hC : C ∈ O4), (hrep C hC).choose ∈ compSet C := fun C hC =>
            (Finset.ext_iff.mp (hrep C hC).choose_spec _).mpr (mem_singleton_self _)
          let g : SimpleGraph.ConnectedComponent H.coe → Finset (Fin 13) := fun C =>
            if h : C ∈ O4 then (hrep C h).choose else ∅
          have hginj : Set.InjOn g (O4 : Set _) := fun C1 h1 C2 h2 heq => by
            have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
            dsimp only [g] at heq; rw [dif_pos h1', dif_pos h2'] at heq
            by_contra hne
            exact Finset.disjoint_left.mp (hcomp_disj C1 C2 hne) (hrep_mem C1 h1') (heq ▸ hrep_mem C2 h2')
          let A := O4.image g
          have hA4 : A.card = 4 := by rw [card_image_of_injOn hginj, hO4card]
          have hAsub : A ⊆ L3 \ S := fun a ha => by
            obtain ⟨C, hC, rfl⟩ := mem_image.mp ha; dsimp only [g]; rw [dif_pos hC]
            exact hcomp_sub C (hrep_mem C hC)
          -- Every a ∈ A is a singleton component of H - S, so a intersects every b ∈ L3 \ S (b ≠ a),
          -- AND since deg_H(a) ≥ 4 - p = |S|, a must be disjoint from EVERY s ∈ S!
          have hAhitR : ∀ a ∈ A, ∀ b ∈ L3 \ S, b ≠ a → (a ∩ b).Nonempty := fun a ha b hb hba => by
            obtain ⟨C, hC, rfl⟩ := mem_image.mp ha; dsimp only [g] at hba ⊢; rw [dif_pos hC] at hba ⊢
            have hCa : compSet C = {(hrep C hC).choose} := (hrep C hC).choose_spec
            have hbL := (mem_sdiff.mp hb).1; have hbS := (mem_sdiff.mp hb).2
            have hnotu : (Sum.inl ⟨b, hbL⟩ : V) ∉ u := fun h => hbS (mem_filter.mpr ⟨hbL, hbL, h⟩)
            let x2 : H.verts := ⟨Sum.inl ⟨b, hbL⟩, ⟨trivial, hnotu⟩⟩
            let C2 := H.coe.connectedComponentMk x2
            have hCne : C ≠ C2 := fun h => by
              have hbmem : b ∈ compSet C := h ▸ mem_image.mpr ⟨x2, by simp [SimpleGraph.ConnectedComponent.mem_supp_iff, C2], rfl⟩
              rw [hCa, mem_singleton] at hbmem; exact hba hbmem
            exact hcomp_hit C C2 hCne _ (hrep_mem C hC) b (mem_image.mpr ⟨x2, by simp [SimpleGraph.ConnectedComponent.mem_supp_iff, C2], rfl⟩)
          have hAdisjS : ∀ a ∈ A, ∀ s ∈ S, Disjoint a s := fun a ha s hs => by
            have haL := (mem_sdiff.mp (hAsub ha)).1
            have hd := disj_cnt_ge L3 hc3 hd4 a haL
            have hsubS : L3.filter (fun b => Disjoint a b) ⊆ S := fun b hb => by
              have hbL := (mem_filter.mp hb).1; have hba := (mem_filter.mp hb).2
              by_contra hbS
              have hbne : b ≠ a := fun h => by
                subst h; obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 b hbL]; omega : 0 < b.card)
                exact Finset.disjoint_left.mp hba hv hv
              obtain ⟨v, hv⟩ := hAhitR a ha b (mem_sdiff.mpr ⟨hbL, hbS⟩) hbne
              exact Finset.disjoint_left.mp hba (mem_inter.mp hv).1 (mem_inter.mp hv).2
            have hle : S.card ≤ (L3.filter fun b => Disjoint a b).card := by
              rcases hp with ⟨rfl, h12⟩ | ⟨rfl, h13⟩ <;> omega
            have heq : L3.filter (fun b => Disjoint a b) = S := eq_of_subset_of_card_le hsubS hle
            exact (mem_filter.mp (heq.symm ▸ hs)).2
          exact (four_singletons_impossible L3 hc3 hlin hd4 S A hSL hSge2 (by omega) hAsub hA4 hAdisjS hAhitR).elim

end

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 L L3 hsize hlin hcov hb3 hMcore hge12 hle13 hv4 hd4 hnoK7 _hno3s
  have hc3 : ∀ b ∈ L3, b.card = 3 := card3_of_L3 L hb3
  by_cases h12 : L3.card = 12
  · rcases tutte_matching_or_sts9 L3 hc3 (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
        hd4 hnoK7 2 (Or.inl ⟨rfl, h12⟩) with ⟨C, hCsub, hC3, hCdisj, hChit⟩ | ⟨c3, S, hc3p, hSiff, hScard⟩
    · exact close_sts9_k4 L hsize hlin hcov hb3 hMcore hle13 hd4 C hCsub hC3 hCdisj hChit
    · exact h1 L hsize hlin hcov hb3 hMcore h12 hv4 hd4 ⟨c3, S, hc3p, hSiff, hScard⟩
  · have h13 : L3.card = 13 := by omega
    rcases tutte_matching_or_sts9 L3 hc3 (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
        hd4 hnoK7 1 (Or.inr ⟨rfl, h13⟩) with ⟨C, hCsub, hC3, hCdisj, hChit⟩ | ⟨c3, S, hc3p, hSiff, hScard⟩
    · exact close_sts9_k4 L hsize hlin hcov hb3 hMcore hle13 hd4 C hCsub hC3 hCdisj hChit
    · by_cases hn0 : (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card = 0).card ≤ 2
      · exact h2 L hsize hlin hcov hb3 hMcore h13 hv4 hd4 hn0 ⟨c3, S, hc3p, hSiff, hScard⟩
      · have hn0' : 3 ≤ (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card = 0).card := by omega
        exact close_m13_n0_ge3 L hsize hlin hcov hb3 hMcore h13 hd4 hn0' c3 hc3p S hSiff hScard

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
