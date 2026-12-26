import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → Odd (k + 1) → ∀ L : LatinSquare (k + 1),
    ¬ (∃ a b : ℕ, a < (k + 1) ∧ b < (k + 1) ∧ (k + 1) = a * b ∧
      ∃ (R C S : (Fin a × Fin b) ≃ Fin (k + 1)) (Q : LatinSquare a)
        (B : Fin a → Fin a → LatinSquare b),
        ∀ i j u v, L.mat (R (i,u)) (C (j,v)) = S (Q.mat i j, (B i j).mat u v)) →
    (∀ i : Fin k, L.mat i.castSucc i.castSucc = i.castSucc) →
    L.mat (Fin.last k) (Fin.last k) ≠ Fin.last k →
    (¬ ∃ σ, IsTransversal L σ) →
    ∀ (E : Finset (Fin (k+1) × Fin (k+1))) (A B : Finset (Fin (k+1))),
      100 * E.card ≤ (k+1)^2 → k+1 ≤ 20 * A.card → k+1 ≤ 20 * B.card →
      Disjoint A B →
      ∃ i j l x y z : Fin (k+1),
        (i,x) ∉ E ∧ (j,y) ∉ E ∧ (l,z) ∉ E ∧
        (i,y) ∉ E ∧ (j,z) ∉ E ∧ (l,x) ∉ E ∧
        L.mat i x ∈ A ∧ L.mat j z ∈ B ∧
        L.mat j y = L.mat l x ∧ L.mat l z = L.mat i y

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → Odd (k + 1) → ∀ L : LatinSquare (k + 1),
    ¬ (∃ a b : ℕ, a < (k + 1) ∧ b < (k + 1) ∧ (k + 1) = a * b ∧
      ∃ (R C S : (Fin a × Fin b) ≃ Fin (k + 1)) (Q : LatinSquare a)
        (B : Fin a → Fin a → LatinSquare b),
        ∀ i j u v, L.mat (R (i,u)) (C (j,v)) = S (Q.mat i j, (B i j).mat u v)) →
    (∀ i : Fin k, L.mat i.castSucc i.castSucc = i.castSucc) →
    L.mat (Fin.last k) (Fin.last k) ≠ Fin.last k →
    (¬ ∃ σ, IsTransversal L σ) →
    ∀ (E : Finset (Fin (k+1) × Fin (k+1))) (A B : Finset (Fin (k+1))),
      100 * E.card ≤ (k+1)^2 → k+1 ≤ 20 * A.card → k+1 ≤ 20 * B.card →
      Disjoint A B →
      ∃ i j l x y z : Fin (k+1),
        (i,x) ∉ E ∧ (j,y) ∉ E ∧ (l,z) ∉ E ∧
        (i,y) ∉ E ∧ (j,z) ∉ E ∧ (l,x) ∉ E ∧
        L.mat i x ∈ A ∧ L.mat j z ∈ B ∧
        L.mat j y = L.mat l x ∧ L.mat l z = L.mat i y

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H2_R1_H2_R1
