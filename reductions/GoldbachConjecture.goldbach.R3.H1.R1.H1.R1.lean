import OMAReductions.R_GoldbachConjecture_goldbach_R3_H1_R1

/-!
Split H1 interval 50000 < n at n = 51000.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R3_H1_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 51000 → Even n →
    (4 : ℝ) / 5 * n <
      -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
          ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 51000 < n → Even n →
    (4 : ℝ) / 5 * n <
      -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
          ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R3_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 51000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_GoldbachConjecture_goldbach_R3_H1_R1_H1_R1
