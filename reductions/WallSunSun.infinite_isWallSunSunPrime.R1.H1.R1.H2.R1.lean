import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1

/-!
Split H2 at B = 300.
-/

namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧ ∃ p : ℕ, n < p ∧ p.Prime ∧
    (p ^ 2 ∣ Nat.fib (n.factorial / 2) ∨
      p ^ 2 ∣ Nat.fib (n.factorial / 2 - 1) + Nat.fib (n.factorial / 2 + 1))

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧ ∃ p : ℕ, n < p ∧ p.Prime ∧
    (p ^ 2 ∣ Nat.fib (n.factorial / 2) ∨
      p ^ 2 ∣ Nat.fib (n.factorial / 2 - 1) + Nat.fib (n.factorial / 2 + 1))

theorem main : H1 → H2 → OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1.H2 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1_H2_R1
