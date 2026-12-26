import OMAReductions.R_oeis_a241206_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a241206_R2_H1_R1

open OMA.S_oeis_a241206

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 300 → 1 ≤ n → IsCandidate n p →
    (Nat.digits 10 p).count 9 < n - 1 →
    (Nat.digits 10 p).getLast? ≠ some 9 →
    ∃ q, p < q ∧ IsCandidate n q

def H2 : Prop :=
  ∀ n p : ℕ, 300 < n → 1 ≤ n → IsCandidate n p →
    (Nat.digits 10 p).count 9 < n - 1 →
    (Nat.digits 10 p).getLast? ≠ some 9 →
    ∃ q, p < q ∧ IsCandidate n q

theorem main : H1 → H2 → OMA.R_oeis_a241206_R2.H1 := by
  intro h1 h2 n p
  by_cases hle : n ≤ 300
  · exact h1 n p hle
  · exact h2 n p (by omega)

end OMA.R_oeis_a241206_R2_H1_R1
