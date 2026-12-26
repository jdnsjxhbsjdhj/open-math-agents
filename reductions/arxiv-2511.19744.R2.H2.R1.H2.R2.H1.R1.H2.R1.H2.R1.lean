import OMAReductions.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of arxiv-2511.19744.R2.H2.R1.H2.R2.H1.R1.H2.R1 at B = 1498; witness p = 1499, generated via 3, 7, 13, 53, 107. -/

namespace OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

private def sc (S : Set ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ 5 → ∀ F : Finset ℕ,
    (∀ q ∈ F, q ∈ S) → p - 1 ∣ 4 * (∏ q ∈ F, q) → p ∈ S

private def gen (p : ℕ) : Prop := ∀ S : Set ℕ, sc S → p ∈ S

private lemma gen_1499 : gen 1499 := by
  intro S hS
  have h3 : (3 : ℕ) ∈ S := hS 3 (by norm_num) ⟨1, by norm_num⟩ (by norm_num) ∅ (by simp) (by norm_num)
  have h7 : (7 : ℕ) ∈ S := hS 7 (by norm_num) ⟨3, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  have h13 : (13 : ℕ) ∈ S := hS 13 (by norm_num) ⟨6, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  have h53 : (53 : ℕ) ∈ S := hS 53 (by norm_num) ⟨26, by norm_num⟩ (by norm_num) {13} (by simpa using h13) (by norm_num)
  have h107 : (107 : ℕ) ∈ S := hS 107 (by norm_num) ⟨53, by norm_num⟩ (by norm_num) {53} (by simpa using h53) (by norm_num)
  refine hS 1499 (by norm_num) ⟨749, by norm_num⟩ (by norm_num) {7, 107} ?_ (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> assumption

def H1 : Prop := ∀ B : ℕ, 1486 < B → B ≤ 1498 → ∃ p : ℕ, B < p ∧ gen p

def H2 : Prop := ∀ B : ℕ, 1498 < B → ∃ p : ℕ, B < p ∧ gen p

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨1499, by omega, gen_1499⟩

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 1498
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
