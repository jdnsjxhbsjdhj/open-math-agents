import OMAReductions.R_OeisA81091_conjectureA81091_R1_H2_R1

/-!
Split H1 at N = 300.
-/

namespace OMA.R_OeisA81091_conjectureA81091_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ n : ℕ, N ≤ n ∧ ∃ s : Finset ℕ, n.sqrt < s.card ∧
    ∀ p ∈ s, 2 ^ n ≤ p ∧ p < 2 ^ (2 * n) ∧ p.bits.count true = 3 ∧
      ∀ q : ℕ, q.Prime → q ∣ p → p < 4 * q ^ 2

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ n : ℕ, N ≤ n ∧ ∃ s : Finset ℕ, n.sqrt < s.card ∧
    ∀ p ∈ s, 2 ^ n ≤ p ∧ p < 2 ^ (2 * n) ∧ p.bits.count true = 3 ∧
      ∀ q : ℕ, q.Prime → q ∣ p → p < 4 * q ^ 2

theorem main : H1 → H2 → OMA.R_OeisA81091_conjectureA81091_R1_H2_R1.H1 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_OeisA81091_conjectureA81091_R1_H2_R1_H1_R1
