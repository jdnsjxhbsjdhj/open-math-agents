import OMAReductions.R_arxiv_2611_17855_R1_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_arxiv_2611_17855_R1_H2_R2_H1_R1

open OMA.S_arxiv_2611_17855
open Finset

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 3 ≤ n → ∀ (A : Finset (Equiv.Perm (Fin n))), IsIndexOneArray A →
    (¬ ∃ k : ℕ, ∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k) →
    (∀ σ ∈ A, ∃ i : Fin n, n+4 < 4*(A.filter fun τ => τ i = σ i).card) →
    4*A.card ≤ n^2+8

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 3 ≤ n → ∀ (A : Finset (Equiv.Perm (Fin n))), IsIndexOneArray A →
    (¬ ∃ k : ℕ, ∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k) →
    (∀ σ ∈ A, ∃ i : Fin n, n+4 < 4*(A.filter fun τ => τ i = σ i).card) →
    4*A.card ≤ n^2+8

theorem main : H1 → H2 → OMA.R_arxiv_2611_17855_R1_H2_R2.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2611_17855_R1_H2_R2_H1_R1
