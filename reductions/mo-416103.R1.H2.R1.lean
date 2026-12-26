import OMAReductions.R_mo_416103_R1

/-!
Split tail 3 ≤ q at q = 303.
-/

namespace OMA.R_mo_416103_R1_H2_R1

open Filter Topology
open scoped Asymptotics

def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → q ≤ 303 → ∀ a b : ℕ, a.Coprime q → b.Coprime q → a % q ≠ b % q →
    (fun N : ℕ =>
      (((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
        Nat.nth Nat.Prime n ≡ b [MOD q])).card : ℝ))
    ~[atTop] (fun N : ℕ => (N : ℝ) / (q.totient : ℝ) ^ 2)

def H2 : Prop :=
  ∀ q : ℕ, 303 < q → ∀ a b : ℕ, a.Coprime q → b.Coprime q → a % q ≠ b % q →
    (fun N : ℕ =>
      (((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
        Nat.nth Nat.Prime n ≡ b [MOD q])).card : ℝ))
    ~[atTop] (fun N : ℕ => (N : ℝ) / (q.totient : ℝ) ^ 2)

theorem main : H1 → H2 → OMA.R_mo_416103_R1.H2 := by
  intro h1 h2 q hlo
  by_cases hle : q ≤ 303
  · exact h1 q hlo hle
  · exact h2 q (by omega)

end OMA.R_mo_416103_R1_H2_R1
