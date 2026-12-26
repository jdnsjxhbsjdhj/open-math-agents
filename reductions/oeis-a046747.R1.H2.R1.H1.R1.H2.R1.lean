import OMAReductions.R_oeis_a046747_R1_H2_R1_H1_R1

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_oeis_a046747_R1_H2_R1_H1_R1_H2_R1

open Finset Filter
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let Row := Fin (n+1) → Bool
    let embed (r : Row) : Fin (n+1) → ℝ := fun j => if r j then 1 else 0
    let dependent := univ.filter fun B : Fin n → Row =>
      (Function.Injective B ∧ ∀ i, B i ≠ fun _ => false) ∧
        ¬ LinearIndependent ℝ (fun i => embed (B i))
    k * (dependent.card * 2^(n+1)) ≤ 2 * (n+2).choose 2 * 2^((n+1)*n)

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let Row := Fin (n+1) → Bool
    let embed (r : Row) : Fin (n+1) → ℝ := fun j => if r j then 1 else 0
    let dependent := univ.filter fun B : Fin n → Row =>
      (Function.Injective B ∧ ∀ i, B i ≠ fun _ => false) ∧
        ¬ LinearIndependent ℝ (fun i => embed (B i))
    k * (dependent.card * 2^(n+1)) ≤ 2 * (n+2).choose 2 * 2^((n+1)*n)

theorem main : H1 → H2 → OMA.R_oeis_a046747_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a046747_R1_H2_R1_H1_R1_H2_R1
