import OMAReductions.R_Erdos78_erdos_78_R2_H2_R2

-- Step Erdos78.erdos_78.R2.H2.R2.H1: hypothesis H1 of reduction Erdos78.erdos_78.R2.H2.R2
-- Credit: @wholien
-- H1 := ∀ (n k : ℕ) (A B : Finset (Fin n)), A.card = k → B.card = k → Disjoint A B →     ∃ X Y : Finset (Fin n), X.card = k / 2 ∧ Y.card = k / 2 ∧       (∀ x ∈ X, ∀ y ∈ Y, x < y) ∧       ((X ⊆ A ∧ Y ⊆ B) ∨ (X ⊆ B ∧ Y ⊆ A))

open Finset

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R2_H2_R2.H1 := by
  intro n k A B hA hB _
  by_cases hk : k = 0
  · exact ⟨∅, ∅, by simp [hk]⟩
  let m : Fin k := ⟨k / 2, by omega⟩
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (s := Ici m) (n := k / 2)
    (by rw [Fin.card_Ici]; change k / 2 ≤ k - k / 2; omega)
  -- Use the strict lower half on one side, so equality of medians is harmless.
  obtain ⟨a, b, hab, hs⟩ : ∃ a b : Fin k ↪o Fin n, a m ≤ b m ∧
      ((a = A.orderEmbOfFin hA ∧ b = B.orderEmbOfFin hB) ∨
       (a = B.orderEmbOfFin hB ∧ b = A.orderEmbOfFin hA)) := by
    rcases le_total (A.orderEmbOfFin hA m) (B.orderEmbOfFin hB m) with h | h
    · exact ⟨_, _, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h, Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨(Iio m).map a.toEmbedding, T.map b.toEmbedding, ?_, ?_, ?_, ?_⟩
  · rw [card_map, Fin.card_Iio]
  · rwa [card_map]
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact (a.strictMono (mem_Iio.mp hi)).trans_le (hab.trans (b.monotone (mem_Ici.mp (hT hj))))
  · have sub (s : Finset (Fin n)) (h : s.card = k) (U : Finset (Fin k)) :
        U.map (s.orderEmbOfFin h).toEmbedding ⊆ s := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact s.orderEmbOfFin_mem h i
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨sub A hA _, sub B hB _⟩
    · exact Or.inr ⟨sub B hB _, sub A hA _⟩
