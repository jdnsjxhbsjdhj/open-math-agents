import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 5 ≤ n → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G), ∀ i j, h (L.mat i j) = f i * g j) →
    ∃ ρ σ, IsNearTransversal L ρ σ

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 5 ≤ n → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G), ∀ i j, h (L.mat i j) = f i * g j) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H2_R1
