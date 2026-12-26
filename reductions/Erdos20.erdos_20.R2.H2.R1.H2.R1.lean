import OMAReductions.R_Erdos20_erdos_20_R2_H2_R1

/-!
Choose a largest core whose degree exceeds the exponential budget for its
remaining rank. Every nonempty extension then satisfies an absolute degree
bound, even if the original family was much larger than the budget.
The remaining extremal question only concerns families with these bounds.
-/

namespace OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R1

/-- Passing to a link preserves extension counts and lifts sunflowers. -/
def H1 : Prop :=
  ∀ (n m k : ℕ) (G : Finset (Finset (Fin n))) (C : Finset (Fin n)),
    (∀ A ∈ G, A.card = m) →
    let L := (G.filter (fun A => C ⊆ A)).image (fun A => A \ C)
    (∀ B ∈ L, B.card = m - C.card ∧ Disjoint B C) ∧
    (∀ T : Finset (Fin n), Disjoint T C →
      (L.filter (fun B => T ⊆ B)).card =
        (G.filter (fun A => C ∪ T ⊆ A)).card) ∧
    ((∃ S ⊆ L, S.card = k ∧ ∃ K : Finset (Fin n),
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K) →
     ∃ S ⊆ G, S.card = k ∧ ∃ K : Finset (Fin n),
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K)

/-- Absolute codegree extremal bound. Only families satisfying the exponential
budget at every positive depth need to satisfy it at depth zero. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ r : ℕ, k ≤ r ∧
    ∀ (n d : ℕ) (L : Finset (Finset (Fin n))),
      2 ≤ d → (∀ B ∈ L, B.card = d) →
      (∀ T : Finset (Fin n), T.Nonempty →
        (L.filter (fun B => T ⊆ B)).card ≤ r ^ (d - T.card)) →
      (¬ ∃ S ⊆ L, S.card = k ∧ ∃ K : Finset (Fin n),
        ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K) →
      L.card ≤ r ^ d

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R2_H2_R1.H2 := by
  intro link bound k hk
  obtain ⟨r, hkr, hb⟩ := bound k hk
  refine ⟨r, by omega, ?_⟩
  intro n m G _ hu hg _
  let D := (Finset.univ : Finset (Finset (Fin n))).filter fun C =>
    r ^ (m - C.card) < (G.filter (fun A => C ⊆ A)).card
  have he : ∅ ∈ D := by simp [D, hg]
  obtain ⟨C, hc, hmax⟩ := Finset.exists_max_image D Finset.card ⟨∅, he⟩
  let L := (G.filter (fun A => C ⊆ A)).image (fun A => A \ C)
  obtain ⟨hl, hcount, liftS⟩ := link n m k G C hu
  have big : r ^ (m - C.card) < L.card := by
    have h := hcount ∅ (by simp)
    simp only [Finset.empty_subset, Finset.filter_true, Finset.union_empty] at h
    exact (Finset.mem_filter.mp hc).2.trans_eq h.symm
  apply liftS
  have uniform : ∀ B ∈ L, B.card = m - C.card := fun B hB => (hl B hB).1
  by_cases hd : 2 ≤ m - C.card
  · by_contra hf
    apply big.not_ge
    refine hb n _ L hd uniform ?_ hf
    intro T ht
    by_cases hp : (L.filter (fun B => T ⊆ B)).Nonempty
    · obtain ⟨B, hB⟩ := hp
      obtain ⟨hbL, htB⟩ := Finset.mem_filter.mp hB
      have dis := (hl B hbL).2.mono_left htB
      rw [hcount T dis, Nat.sub_sub, ← Finset.card_union_of_disjoint dis.symm]
      by_contra! hbad
      have hle := hmax (C ∪ T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
      rw [Finset.card_union_of_disjoint dis.symm] at hle
      have := Finset.card_pos.mpr ht
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hp]
      simp
  have hone : m - C.card = 1 := by
    by_contra h
    have hz : m - C.card = 0 := by omega
    have hs : L ⊆ {∅} := by
      intro B hB
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp ((uniform B hB).trans hz))
    have hle := Finset.card_le_card hs
    rw [hz, pow_zero] at big
    simp at hle
    omega
  rw [hone, pow_one] at big
  obtain ⟨S, hs, hsize⟩ := Finset.exists_subset_card_eq (hkr.trans big.le)
  refine ⟨S, hs, hsize, ∅, ?_⟩
  intro A ha B hB hne
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp ((uniform A (hs ha)).trans hone)
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp ((uniform B (hs hB)).trans hone)
  have hab : a ≠ b := fun h => hne (by rw [h])
  simp [hab]

end OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R1
