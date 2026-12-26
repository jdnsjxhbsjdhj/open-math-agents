import OMAReductions.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1


private def sc (S : Set ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ 5 → ∀ F : Finset ℕ,
    (∀ q ∈ F, q ∈ S) → p - 1 ∣ 4 * (∏ q ∈ F, q) → p ∈ S

private def gen (p : ℕ) : Prop := ∀ S : Set ℕ, sc S → p ∈ S

private lemma gen_2213 : gen 2213 := by
  intro S hS
  have h3 : (3 : ℕ) ∈ S := hS 3 (by norm_num) ⟨1, by norm_num⟩ (by norm_num) ∅ (by simp) (by norm_num)
  have h7 : (7 : ℕ) ∈ S := hS 7 (by norm_num) ⟨3, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  have h13 : (13 : ℕ) ∈ S := hS 13 (by norm_num) ⟨6, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  have h79 : (79 : ℕ) ∈ S := hS 79 (by norm_num) ⟨39, by norm_num⟩ (by norm_num) {3, 13} (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption) (by decide)
  refine hS 2213 (by norm_num) ⟨1106, by norm_num⟩ (by norm_num) {7, 79} ?_ (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> assumption

def H1 : Prop := ∀ B : ℕ, 2082 < B → B < 2213 → ∃ p : ℕ, B < p ∧ gen p

def H2 : Prop := ∀ B : ℕ, 2213 ≤ B → ∃ p : ℕ, B < p ∧ gen p

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨2213, hhi, gen_2213⟩

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hlt : B < 2213
  · exact h1 B hlo hlt
  · exact h2 B (by omega)

end OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
