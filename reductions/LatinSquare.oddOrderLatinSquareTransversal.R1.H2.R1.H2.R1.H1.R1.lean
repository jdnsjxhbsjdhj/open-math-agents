import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H2_R1_H1_R1

open LatinSquare

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n),
      ∀ i j, L.mat i j = γ (α i * β j)) →
    (¬ ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)) →
    (¬ ∃ M : LatinSquare n, L.Orthogonal M) → (∃ ρ σ, IsNearTransversal L ρ σ) →
    (∀ M : LatinSquare n, (∃ N : LatinSquare n, M.Orthogonal N) →
      n ≤ (Finset.univ.filter (fun p : Fin n × Fin n => L.mat p.1 p.2 ≠ M.mat p.1 p.2)).card) →
    (∃ M : LatinSquare n, (∃ N : LatinSquare n, M.Orthogonal N) ∧
      (Finset.univ.filter (fun p : Fin n × Fin n => L.mat p.1 p.2 ≠ M.mat p.1 p.2)).card = n) →
    ∃ (ρ σ : Fin (n - 1) → Fin n) (row col : Fin n), IsNearTransversal L ρ σ ∧
      (∀ i, ρ i ≠ row) ∧ (∀ i, σ i ≠ col) ∧
      ∀ i, L.mat (ρ i) (σ i) ≠ L.mat row col

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n),
      ∀ i j, L.mat i j = γ (α i * β j)) →
    (¬ ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)) →
    (¬ ∃ M : LatinSquare n, L.Orthogonal M) → (∃ ρ σ, IsNearTransversal L ρ σ) →
    (∀ M : LatinSquare n, (∃ N : LatinSquare n, M.Orthogonal N) →
      n ≤ (Finset.univ.filter (fun p : Fin n × Fin n => L.mat p.1 p.2 ≠ M.mat p.1 p.2)).card) →
    (∃ M : LatinSquare n, (∃ N : LatinSquare n, M.Orthogonal N) ∧
      (Finset.univ.filter (fun p : Fin n × Fin n => L.mat p.1 p.2 ≠ M.mat p.1 p.2)).card = n) →
    ∃ (ρ σ : Fin (n - 1) → Fin n) (row col : Fin n), IsNearTransversal L ρ σ ∧
      (∀ i, ρ i ≠ row) ∧ (∀ i, σ i ≠ col) ∧
      ∀ i, L.mat (ρ i) (σ i) ≠ L.mat row col

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H2_R1_H1_R1
