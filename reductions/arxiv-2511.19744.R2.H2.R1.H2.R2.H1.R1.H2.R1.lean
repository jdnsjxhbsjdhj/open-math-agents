import OMAReductions.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1
import Mathlib

/-! Threshold split for H2 of arxiv-2511.19744.R2.H2.R1.H2.R2.H1.R1 at B = 1486; witness p = 1487, generated via 3, 7, 13, 53, 743. -/

namespace OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1

private def sc (S : Set ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ 5 → ∀ F : Finset ℕ,
    (∀ q ∈ F, q ∈ S) → p - 1 ∣ 4 * (∏ q ∈ F, q) → p ∈ S

private def gen (p : ℕ) : Prop := ∀ S : Set ℕ, sc S → p ∈ S

private lemma gen_1093 : gen 1093 := by
  intro S hS
  have h3 : (3 : ℕ) ∈ S := hS 3 (by norm_num) ⟨1, by norm_num⟩ (by norm_num) ∅ (by simp) (by norm_num)
  have h7 : (7 : ℕ) ∈ S := hS 7 (by norm_num) ⟨3, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  have h13 : (13 : ℕ) ∈ S := hS 13 (by norm_num) ⟨6, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  refine hS 1093 (by norm_num) ⟨546, by norm_num⟩ (by norm_num) {3, 7, 13} ?_ ?_
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · decide

private lemma gen_1487 : gen 1487 := by
  intro S hS
  have h3 : (3 : ℕ) ∈ S := hS 3 (by norm_num) ⟨1, by norm_num⟩ (by norm_num) ∅ (by simp) (by norm_num)
  have h7 : (7 : ℕ) ∈ S := hS 7 (by norm_num) ⟨3, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  have h13 : (13 : ℕ) ∈ S := hS 13 (by norm_num) ⟨6, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  have h53 : (53 : ℕ) ∈ S := hS 53 (by norm_num) ⟨26, by norm_num⟩ (by norm_num) {13} (by simpa using h13) (by norm_num)
  have h743 : (743 : ℕ) ∈ S := by
    refine hS 743 (by norm_num) ⟨371, by norm_num⟩ (by norm_num) {7, 53} ?_ (by decide)
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  refine hS 1487 (by norm_num) ⟨743, by norm_num⟩ (by norm_num) {743} ?_ (by decide)
  intro q hq
  simp only [Finset.mem_singleton] at hq
  rcases hq with rfl
  assumption

def H1 : Prop := ∀ B : ℕ, 1092 < B → B ≤ 1486 → ∃ p : ℕ, B < p ∧ gen p

def H2 : Prop := ∀ B : ℕ, 1486 < B → ∃ p : ℕ, B < p ∧ gen p

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨1487, by omega, gen_1487⟩

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 1486
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1
