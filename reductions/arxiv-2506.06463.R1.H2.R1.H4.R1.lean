import OMAReductions.R_arxiv_2506_06463_R1_H2_R1

/-!
Split H4 interval 4 ≤ n at n = 304.
-/

namespace OMA.R_arxiv_2506_06463_R1_H2_R1_H4_R1

open OMA.S_arxiv_2506_06463 OMA.R_arxiv_2506_06463_R1 Polynomial
open Classical in
open Classical in

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧
          Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
          ¬ IsSquare A.charpoly.discr ∧
          Exceptional A} : ℝ) ≤
          C * scale n T

/-! ### Part 1: Rational-root integrality, Gershgorin bound, and shift surjection -/

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧
          Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
          ¬ IsSquare A.charpoly.discr ∧
          Exceptional A} : ℝ) ≤
          C * scale n T

/-! ### Part 1: Rational-root integrality, Gershgorin bound, and shift surjection -/

theorem main : H1 → H2 → OMA.R_arxiv_2506_06463_R1_H2_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2506_06463_R1_H2_R1_H4_R1
