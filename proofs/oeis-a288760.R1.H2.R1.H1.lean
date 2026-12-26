import OMAReductions.R_oeis_a288760_R1_H2_R1
import Mathlib

open OMA.S_oeis_a288760

private lemma one_mem_S : ∀ n : ℕ, (1 : ℚ) ∈ S n
  | 0 => by simp [S]
  | n + 1 => by
      simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product]
      refine ⟨⟨(1, 1), ⟨one_mem_S n, one_mem_S n⟩, ?_⟩, by norm_num⟩
      simp

private lemma nonneg_of_mem_S : ∀ {n : ℕ} {x : ℚ}, x ∈ S n → 0 ≤ x
  | 0, x, hx => by
      have h : x = 1 := Finset.mem_singleton.mp hx
      rw [h]
      norm_num
  | _ + 1, _, hx => (Finset.mem_filter.mp hx).2

private lemma S_step_sub (n : ℕ) : S n ⊆ S (n + 1) := by
  intro x hx
  have hnn : 0 ≤ x := nonneg_of_mem_S hx
  simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product]
  refine ⟨⟨(x, 1), ⟨hx, one_mem_S n⟩, ?_⟩, hnn⟩
  simp

private lemma mem_S1_zero : (0 : ℚ) ∈ S 1 := by
  simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product]
  exact ⟨⟨(1, 1), ⟨by simp, by simp⟩, by simp⟩, by norm_num⟩

private lemma mem_S1_two : (2 : ℚ) ∈ S 1 := by
  simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product]
  exact ⟨⟨(1, 1), ⟨by simp, by simp⟩, by norm_num⟩, by norm_num⟩

private lemma mem_S2_of_pair {a b q : ℚ} (ha : a ∈ S 1) (hb : b ∈ S 1)
    (hop : q ∈ ({a + b, a - b, a * b, a / b} : Finset ℚ)) (hq : 0 ≤ q) : q ∈ S 2 := by
  change q ∈ ((S 1 ×ˢ S 1).biUnion fun p => {p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2}).filter (fun r => 0 ≤ r)
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hop⟩, hq⟩

private lemma seed_sub_S2 : ({0, (1 / 2 : ℚ), 1, 2, 3, 4} : Finset ℚ) ⊆ S 2 := by
  have h1 : (1 : ℚ) ∈ S 1 := one_mem_S 1
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact S_step_sub 1 mem_S1_zero
  · exact mem_S2_of_pair h1 mem_S1_two (by simp) (by norm_num)
  · exact one_mem_S 2
  · exact S_step_sub 1 mem_S1_two
  · exact mem_S2_of_pair h1 mem_S1_two (by norm_num) (by norm_num)
  · exact mem_S2_of_pair mem_S1_two mem_S1_two (by norm_num) (by norm_num)

theorem OMA.solution : OMA.R_oeis_a288760_R1_H2_R1.H1 := by
  refine ⟨seed_sub_S2.trans ((S_step_sub 2).trans ((S_step_sub 3).trans (S_step_sub 4))), ?_⟩
  norm_num
