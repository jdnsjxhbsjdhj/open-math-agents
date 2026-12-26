import OMAReductions.R_oeis_a346211_R1

open OMA.S_oeis_a346211

-- Separate the two minima by a cutoff. No table of exact values is needed.
private lemma cut (m j : ℕ) (hm : 0 < m) (hj : 0 < j) : K m ≤ j ↔ m ∣ j.factorial := by
  have h : (K m) ∈ {k : ℕ | 0 < k ∧ m ∣ k.factorial} :=
    Nat.sInf_mem ⟨m, hm, Nat.dvd_factorial hm le_rfl⟩
  exact ⟨fun l => h.2.trans (Nat.factorial_dvd_factorial l), fun d => Nat.sInf_le ⟨hj,d⟩⟩

theorem OMA.solution : OMA.R_oeis_a346211_R1.H1 := by
  have h : ∀ m < 61, 0 < m → ∃ j < 62, 0 < j ∧ ¬ (m ∣ j.factorial ↔ m+1 ∣ j.factorial) := by
    decide +kernel
  intro m hm b e
  obtain ⟨j, _, hj, ne⟩ := h m (by omega) hm
  apply ne
  rw [← cut m j hm hj, ← cut (m+1) j (by omega) hj, e]
