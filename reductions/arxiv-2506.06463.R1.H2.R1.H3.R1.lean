import OMAReductions.R_arxiv_2506_06463_R1_H2_R1

/-!
Split H3 interval 3 ≤ n at n = 303.
-/

namespace OMA.R_arxiv_2506_06463_R1_H2_R1_H3_R1

open OMA.S_arxiv_2506_06463 OMA.R_arxiv_2506_06463_R1 Polynomial
open Classical in
open Classical in

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧
          Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
          IsSquare A.charpoly.discr} : ℝ) ≤
          C * scale n T

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧
          Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
          IsSquare A.charpoly.discr} : ℝ) ≤
          C * scale n T

theorem main : H1 → H2 → OMA.R_arxiv_2506_06463_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2506_06463_R1_H2_R1_H3_R1
