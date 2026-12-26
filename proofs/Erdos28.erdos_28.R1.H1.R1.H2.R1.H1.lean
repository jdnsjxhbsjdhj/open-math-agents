import OMAReductions.R_Erdos28_erdos_28_R1_H1_R1_H2_R1

-- Step Erdos28.erdos_28.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos28.erdos_28.R1.H1.R1.H2.R1
-- Credit: @derek1403
-- Take a sum j <= d that is lost when x is deleted. Every representation of j uses x, so the
-- ordered representations lie among (x, j - x) and (j - x, x): at most two.

open AdditiveCombinatorics in
theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1.H1
  intro S d x _ hbrk
  push_neg at hbrk
  obtain ⟨j, hj, hno⟩ := hbrk
  have huse : ∀ a ∈ S, ∀ b ∈ S, a + b = j → a = x ∨ b = x := by
    intro a ha b hb hab
    by_contra hc
    push_neg at hc
    exact hno a (Finset.mem_erase.mpr ⟨hc.1, ha⟩) b (Finset.mem_erase.mpr ⟨hc.2, hb⟩) hab
  refine ⟨j, hj, ?_, huse⟩
  rw [sumRep_def]
  refine le_trans (Finset.card_le_card (t := ({(x, j - x), (j - x, x)} : Finset (ℕ × ℕ))) ?_)
    Finset.card_le_two
  intro p hp
  simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
  obtain ⟨hsum, h1, h2⟩ := hp
  rw [Finset.mem_coe] at h1 h2
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases huse p.1 h1 p.2 h2 hsum with h | h
  · left; ext <;> simp <;> omega
  · right; ext <;> simp <;> omega
