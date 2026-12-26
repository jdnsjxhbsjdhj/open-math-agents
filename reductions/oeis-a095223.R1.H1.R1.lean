import OMAReductions.R_oeis_a095223_R1

/-!
Split H1 interval 7 ≤ i at i = 307.
-/

namespace OMA.R_oeis_a095223_R1_H1_R1

def H1 : Prop :=
  ∀ i : ℕ, 7 ≤ i → i ≤ 307 → 3 ∣ i →
    Relation.ReflTransGen
      (fun x y : ℕ => IsLeast {F : ℕ | (∃ k, Nat.fib k = F) ∧ (F-x).Prime} y)
      1 (Nat.fib i) →
    (∀ d ∈ ([1,2,4] : List ℕ), ¬ (Nat.fib (i+d) - Nat.fib i).Prime) →
    ∃ j : ℕ, i+3 ≤ j ∧ ¬ 2 ∣ j-i ∧ ¬ 3 ∣ j ∧ Nat.gcd i j ≤ 2 ∧ (Nat.fib j - Nat.fib i).Prime

def H2 : Prop :=
  ∀ i : ℕ, 307 < i → 3 ∣ i →
    Relation.ReflTransGen
      (fun x y : ℕ => IsLeast {F : ℕ | (∃ k, Nat.fib k = F) ∧ (F-x).Prime} y)
      1 (Nat.fib i) →
    (∀ d ∈ ([1,2,4] : List ℕ), ¬ (Nat.fib (i+d) - Nat.fib i).Prime) →
    ∃ j : ℕ, i+3 ≤ j ∧ ¬ 2 ∣ j-i ∧ ¬ 3 ∣ j ∧ Nat.gcd i j ≤ 2 ∧ (Nat.fib j - Nat.fib i).Prime

theorem main : H1 → H2 → OMA.R_oeis_a095223_R1.H1 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 307
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a095223_R1_H1_R1
