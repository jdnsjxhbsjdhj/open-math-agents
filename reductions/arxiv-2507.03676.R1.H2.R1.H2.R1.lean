import OMAReductions.R_arxiv_2507_03676_R1_H2_R1

/-!
Split tail 2 ≤ d at d = 302.
-/

namespace OMA.R_arxiv_2507_03676_R1_H2_R1_H2_R1

open Finset
open OMA.S_arxiv_2507_03676
open scoped Classical

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 302 → ∀ γ : ℝ, 0 < γ →
    ∃ α : ℝ, 0 < α ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G H : SimpleGraph (Fin n),
      H ≤ G →
      (∀ v, ((d : ℝ) / (d+1) + γ) * n ≤ ((G.neighborSet v).ncard : ℝ)) →
      (∀ v, (H.neighborSet v).ncard ≤ d) →
      n < (d+1)*((d-d/2)*(univ.filter fun v => d/2 < (H.neighborSet v).ncard).card) →
      (∃ v, n < (2*d+1)*(n - (G.neighborSet v).ncard)) →
      ∃ (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (k : ℕ), α*n ≤ k ∧
        (∀ x y, H.Adj x y → G.Adj (π x) (π y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, ¬ H.Adj x y) ∧
        (∀ L : Finset (Fin n), L.card ≤ d →
          k ≤ (U.filter (fun z => ∀ y ∈ L, G.Adj (π z) y)).card) ∧
        ∀ A ⊆ U, A.Nonempty →
          A.card + k ≤ (U.filter (fun z => ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj (π z) (π y))).card ∨
          ∀ b, ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj b (π y)

def H2 : Prop :=
  ∀ d : ℕ, 302 < d → ∀ γ : ℝ, 0 < γ →
    ∃ α : ℝ, 0 < α ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G H : SimpleGraph (Fin n),
      H ≤ G →
      (∀ v, ((d : ℝ) / (d+1) + γ) * n ≤ ((G.neighborSet v).ncard : ℝ)) →
      (∀ v, (H.neighborSet v).ncard ≤ d) →
      n < (d+1)*((d-d/2)*(univ.filter fun v => d/2 < (H.neighborSet v).ncard).card) →
      (∃ v, n < (2*d+1)*(n - (G.neighborSet v).ncard)) →
      ∃ (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (k : ℕ), α*n ≤ k ∧
        (∀ x y, H.Adj x y → G.Adj (π x) (π y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, ¬ H.Adj x y) ∧
        (∀ L : Finset (Fin n), L.card ≤ d →
          k ≤ (U.filter (fun z => ∀ y ∈ L, G.Adj (π z) y)).card) ∧
        ∀ A ⊆ U, A.Nonempty →
          A.card + k ≤ (U.filter (fun z => ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj (π z) (π y))).card ∨
          ∀ b, ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj b (π y)

theorem main : H1 → H2 → OMA.R_arxiv_2507_03676_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 302
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_arxiv_2507_03676_R1_H2_R1_H2_R1
