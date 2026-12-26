import OMAReductions.R_oeis_a397619_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a397619_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 5000 < 2*n+1 → ∀ a b : ℕ, a < n → b < n → a ≠ b →
    ∃ (v : ℕ) (l : List ℕ), (v=2*a+1 ∨ v=2*b+1) ∧
      (l++[v]).Perm (List.range (2*n)) ∧ (l++[v]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 5000 < 2*n+1 → ∀ a b : ℕ, a < n → b < n → a ≠ b →
    ∃ (v : ℕ) (l : List ℕ), (v=2*a+1 ∨ v=2*b+1) ∧
      (l++[v]).Perm (List.range (2*n)) ∧ (l++[v]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1))

theorem main : H1 → H2 → OMA.R_oeis_a397619_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a397619_R1_H2_R1_H1_R1
