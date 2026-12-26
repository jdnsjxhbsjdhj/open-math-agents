import OMAReductions.R_Erdos1159_erdos_1159_R1

namespace OMA.R_Erdos1159_erdos_1159_R1_H2_R1

open scoped Classical

-- Allow a growing exceptional family of uncovered lines.
def H1 : Prop :=
  ∃ C : ℕ, 1 < C ∧
    ∀ (q : ℕ), 2 ≤ q →
      ∀ inc : Fin (q ^ 2 + q + 1) → Fin (q ^ 2 + q + 1) → Prop,
        (∀ l, (Finset.univ.filter fun p => inc p l).card = q + 1) →
        (∀ p, (Finset.univ.filter fun l => inc p l).card = q + 1) →
        (∀ p₁ p₂, p₁ ≠ p₂ → ∃! l, inc p₁ l ∧ inc p₂ l) →
        (∀ l₁ l₂, l₁ ≠ l₂ → ∃! p, inc p l₁ ∧ inc p l₂) →
        ∃ S : Finset (Fin (q ^ 2 + q + 1)),
          (∀ l, (S.filter fun p => inc p l).card ≤ C) ∧
          (Finset.univ.filter fun l => ¬ ∃ p ∈ S, inc p l).card ^ 2 ≤ q

-- Each secant of A forbids at most one point on the external line l.
-- There are at most |A|² secants, so one point remains available.
def H2 : Prop :=
  ∀ (q : ℕ) (inc : Fin (q ^ 2 + q + 1) → Fin (q ^ 2 + q + 1) → Prop),
    (∀ l, (Finset.univ.filter fun p => inc p l).card = q + 1) →
    (∀ p₁ p₂, p₁ ≠ p₂ → ∃! l, inc p₁ l ∧ inc p₂ l) →
    (∀ l₁ l₂, l₁ ≠ l₂ → ∃! p, inc p l₁ ∧ inc p l₂) →
    ∀ A : Finset (Fin (q ^ 2 + q + 1)), A.card ^ 2 ≤ q →
      (∀ m, (A.filter fun p => inc p m).card ≤ 2) →
      ∀ l, (¬ ∃ p ∈ A, inc p l) →
        ∃ x, inc x l ∧ ∀ m, ((insert x A).filter fun p => inc p m).card ≤ 2

theorem main : H1 → H2 → OMA.R_Erdos1159_erdos_1159_R1.H2 := by
  rintro ⟨C, hC, near⟩ extend
  refine ⟨C + 2, by omega, ?_⟩
  intro q hq inc hl hp hpp hll
  obtain ⟨S, cap, small⟩ := near q hq inc hl hp hpp hll
  let I := Fin (q ^ 2 + q + 1)
  have repair (T : Finset I) (ht : T.card ^ 2 ≤ q) :
      ∃ A : Finset I, A.card ≤ T.card ∧
        (∀ m, (A.filter fun p => inc p m).card ≤ 2) ∧
        ∀ l ∈ T, ∃ p ∈ A, inc p l := by
    induction T using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | @insert l T hn ih =>
      rw [Finset.card_insert_of_notMem hn] at ht ⊢
      have hs : T.card ^ 2 ≤ q := le_trans (Nat.pow_le_pow_left (Nat.le_succ _) 2) ht
      obtain ⟨A, ha, arc, hit⟩ := ih hs
      by_cases h : ∃ p ∈ A, inc p l
      · refine ⟨A, by omega, arc, ?_⟩
        intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact h
        exact hit m hm
      obtain ⟨x, hx, arc'⟩ := extend q inc hl hpp hll A
        (le_trans (Nat.pow_le_pow_left ha 2) hs) arc l h
      refine ⟨insert x A, le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ha),
        arc', ?_⟩
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact ⟨x, Finset.mem_insert_self _ _, hx⟩
      obtain ⟨p, hpa, hpm⟩ := hit m hm
      exact ⟨p, Finset.mem_insert_of_mem hpa, hpm⟩
  obtain ⟨A, _, arc, hit⟩ := repair _ small
  refine ⟨S ∪ A, fun l => ⟨?_, ?_⟩⟩
  · apply Finset.card_pos.mpr
    by_cases h : ∃ p ∈ S, inc p l
    · obtain ⟨p, hs, hi⟩ := h
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hs, hi⟩⟩
    obtain ⟨p, ha, hi⟩ := hit l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ha, hi⟩⟩
  · rw [Finset.filter_union]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (cap l) (arc l))

end OMA.R_Erdos1159_erdos_1159_R1_H2_R1
