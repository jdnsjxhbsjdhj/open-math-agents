import OMAReductions.R_oeis_a210452_R1_H2_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a210452

private def full (s : Finset ℕ) (b : ℕ) : Prop :=
  (∑ d ∈ s, d) = b ∧ ∀ k ≤ b, ∃ t ⊆ s, ∑ d ∈ t, d = k

private lemma extend {s : Finset ℕ} {b : ℕ} (h : full s b) (d : ℕ)
    (hd : d ∉ s) (hle : d ≤ b + 1) : full (insert d s) (d+b) := by
  refine ⟨by rw [Finset.sum_insert hd, h.1], ?_⟩
  intro k hk
  by_cases small : k ≤ b
  · obtain ⟨t, ht, he⟩ := h.2 k small
    exact ⟨t, ht.trans (Finset.subset_insert _ _), he⟩
  · obtain ⟨t, ht, he⟩ := h.2 (k-d) (by omega)
    refine ⟨insert d t, Finset.insert_subset_insert d ht, ?_⟩
    have hn : d ∉ t := fun a => hd (ht a)
    rw [Finset.sum_insert hn, he]
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem cover : full (Nat.divisors 660) 2016 := by
  have h0 : full ∅ 0 := by
    refine ⟨by simp, fun k hk => ⟨∅, by simp, by simp [show k = 0 by omega]⟩⟩
  have h1 := extend h0 1 (by decide) (by decide)
  have h2 := extend h1 2 (by decide) (by decide)
  have h3 := extend h2 3 (by decide) (by decide)
  have h4 := extend h3 4 (by decide) (by decide)
  have h5 := extend h4 5 (by decide) (by decide)
  have h6 := extend h5 6 (by decide) (by decide)
  have h7 := extend h6 10 (by decide) (by decide)
  have h8 := extend h7 11 (by decide) (by decide)
  have h9 := extend h8 12 (by decide) (by decide)
  have h10 := extend h9 15 (by decide) (by decide)
  have h11 := extend h10 20 (by decide) (by decide)
  have h12 := extend h11 22 (by decide) (by decide)
  have h13 := extend h12 30 (by decide) (by decide)
  have h14 := extend h13 33 (by decide) (by decide)
  have h15 := extend h14 44 (by decide) (by decide)
  have h16 := extend h15 55 (by decide) (by decide)
  have h17 := extend h16 60 (by decide) (by decide)
  have h18 := extend h17 66 (by decide) (by decide)
  have h19 := extend h18 110 (by decide) (by decide)
  have h20 := extend h19 132 (by decide) (by decide)
  have h21 := extend h20 165 (by decide) (by decide)
  have h22 := extend h21 220 (by decide) (by decide)
  have h23 := extend h22 330 (by decide) (by decide)
  have h24 := extend h23 660 (by decide) (by decide)
  have e : Nat.divisors 660 = ({660, 330, 220, 165, 132, 110, 66, 60, 55, 44, 33, 30, 22, 20, 15, 12, 11, 10, 6, 5, 4, 3, 2, 1} : Finset ℕ) := by decide
  rw [e]
  exact h24

theorem OMA.solution : OMA.R_oeis_a210452_R1_H2_R1_H2_R1.H1 := by
  intro p _ lo hi
  refine ⟨660, by omega, by norm_num, by norm_num, ⟨by decide, ?_⟩, ?_⟩
  · rw [cover.1]
    exact cover.2
  · rw [cover.1]
    omega
