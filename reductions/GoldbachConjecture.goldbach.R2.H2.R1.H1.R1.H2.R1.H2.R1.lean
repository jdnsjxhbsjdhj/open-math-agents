import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1

/-!
Split tail 25000 < m at m = 26000.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 25000 < m → m ≤ 26000 → let D := Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))
    58 ≤ D →
      (1 : ℝ) <
        ∑ p ∈ (Finset.Icc 2 D).filter (fun p => p.Prime ∧ Nat.Coprime p (2 * m)),
          (Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
            ∑ k ∈ (Finset.Icc 1 (D / p)).filter (fun k => Nat.Coprime k (2 * m * p) ∧ Squarefree k),
              ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k / (Nat.totient k : ℝ))

def H2 : Prop :=
  ∀ m : ℕ, 26000 < m → let D := Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))
    58 ≤ D →
      (1 : ℝ) <
        ∑ p ∈ (Finset.Icc 2 D).filter (fun p => p.Prime ∧ Nat.Coprime p (2 * m)),
          (Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
            ∑ k ∈ (Finset.Icc 1 (D / p)).filter (fun k => Nat.Coprime k (2 * m * p) ∧ Squarefree k),
              ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k / (Nat.totient k : ℝ))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 26000
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1
