import OMAReductions.R_oeis_a234308_R1_H3_R1

/-!
Split tail 60 < n at n = 360.
-/

namespace OMA.R_oeis_a234308_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 360 → n ≠ 14 →
  (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧
      (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 360 < n → n ≠ 14 →
  (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧
      (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 360
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a234308_R1_H3_R1_H2_R1
