import OMAReductions.R_oeis_a335250_R1_H2_R1

open OMA.S_oeis_a335250

theorem OMA.solution : OMA.R_oeis_a335250_R1_H2_R1.H1 := by
  intro m hm
  unfold G
  set S := (Finset.range (4 * m + 1)).filter
    (fun p => p.Prime ∧ p ≠ 2 ∧ (4 * m - p).Prime ∧ 4 * m - p ≠ 2)
  set A := (Finset.range (4 * m + 1)).filter
    (fun p => p.Prime ∧ p ≠ 2 ∧ (4 * m - p).Prime ∧ 4 * m - p ≠ 2 ∧ p ≤ 4 * m - p)
  set B := (Finset.range (4 * m + 1)).filter
    (fun p => p.Prime ∧ p ≠ 2 ∧ (4 * m - p).Prime ∧ 4 * m - p ≠ 2 ∧ 4 * m - p < p)
  have hnodup : ∀ p ∈ S, p ≠ 2 * m := by
    intro p hp hpm
    simp only [S, Finset.mem_filter] at hp
    rcases hp.2 with ⟨hpp, hp2, -, -⟩
    have heven : 2 ∣ p := ⟨m, hpm⟩
    rcases hpp.eq_one_or_self_of_dvd 2 heven with h | h
    · norm_num at h
    · exact hp2 h.symm
  have hunion : S = A ∪ B := by
    ext p
    simp only [S, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hr, h1, h2, h3, h4⟩
      by_cases hle : p ≤ 4 * m - p
      · exact Or.inl ⟨hr, h1, h2, h3, h4, hle⟩
      · exact Or.inr ⟨hr, h1, h2, h3, h4, by omega⟩
    · rintro (⟨hr, h1, h2, h3, h4, -⟩ | ⟨hr, h1, h2, h3, h4, -⟩) <;>
        exact ⟨hr, h1, h2, h3, h4⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB
    omega
  have hbij : B.card = A.card := by
    apply Finset.card_bij (fun p _ => 4 * m - p)
    · intro p hp
      have hpS : p ∈ S := by rw [hunion]; exact Finset.mem_union_right _ hp
      have hne := hnodup p hpS
      simp only [B, A, Finset.mem_filter, Finset.mem_range] at hp ⊢
      rcases hp with ⟨hr, h1, h2, h3, h4, hlt⟩
      have hsub : 4 * m - (4 * m - p) = p := by omega
      rw [hsub]
      exact ⟨by omega, h3, h4, h1, h2, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [B, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      omega
    · intro q hq
      have hqS : q ∈ S := by rw [hunion]; exact Finset.mem_union_left _ hq
      have hne := hnodup q hqS
      simp only [A, B, Finset.mem_filter, Finset.mem_range] at hq ⊢
      rcases hq with ⟨hr, h1, h2, h3, h4, hle⟩
      have hlt : q < 4 * m - q := by omega
      have hsub : 4 * m - (4 * m - q) = q := by omega
      refine ⟨4 * m - q, ?_, hsub⟩
      rw [hsub]
      exact ⟨by omega, h3, h4, h1, h2, hlt⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]
  omega
