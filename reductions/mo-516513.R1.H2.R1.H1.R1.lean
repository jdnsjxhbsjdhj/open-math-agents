import OMAReductions.R_mo_516513_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_mo_516513_R1_H2_R1_H1_R1

open OMA.R_mo_516513_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Odd m → Squarefree m → ¬ 3 ∣ m → ¬ m.Abundant →
    3*(2*m-ArithmeticFunction.sigma 1 m) < ArithmeticFunction.sigma 1 m →
    (∀ d ∈ (m*3).properDivisors, ¬ d.Abundant) →
    (¬ ∃ a ⊆ m.divisors, ∑ d ∈ a, d = (m+1)/2) →
    (¬ ∃ (b v : ℕ) (ps : List ℕ), ((b = 35 ∧ v = 51) ∨ (b = 55 ∧ v = 29)) ∧
      ps.Pairwise (· < ·) ∧ (∀ q ∈ ps, q.Prime ∧ ¬ q ∣ 3*b) ∧
      (ps.foldr (fun (q : ℕ) rest w => q ≤ v*w+1 ∧ rest (w*(q+1)))
        (fun _ : ℕ => True) 1) ∧ m = b*ps.prod) →
    ∃ t ≤ m, Odd t ∧ (∃ a ⊆ m.divisors, ∑ d ∈ a, d = (3*t+1)/2) ∧
      (∃ b ⊆ m.divisors, ∑ d ∈ b, d = (m-t)/2)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Odd m → Squarefree m → ¬ 3 ∣ m → ¬ m.Abundant →
    3*(2*m-ArithmeticFunction.sigma 1 m) < ArithmeticFunction.sigma 1 m →
    (∀ d ∈ (m*3).properDivisors, ¬ d.Abundant) →
    (¬ ∃ a ⊆ m.divisors, ∑ d ∈ a, d = (m+1)/2) →
    (¬ ∃ (b v : ℕ) (ps : List ℕ), ((b = 35 ∧ v = 51) ∨ (b = 55 ∧ v = 29)) ∧
      ps.Pairwise (· < ·) ∧ (∀ q ∈ ps, q.Prime ∧ ¬ q ∣ 3*b) ∧
      (ps.foldr (fun (q : ℕ) rest w => q ≤ v*w+1 ∧ rest (w*(q+1)))
        (fun _ : ℕ => True) 1) ∧ m = b*ps.prod) →
    ∃ t ≤ m, Odd t ∧ (∃ a ⊆ m.divisors, ∑ d ∈ a, d = (3*t+1)/2) ∧
      (∃ b ⊆ m.divisors, ∑ d ∈ b, d = (m-t)/2)

theorem main : H1 → H2 → OMA.R_mo_516513_R1_H2_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_mo_516513_R1_H2_R1_H1_R1
