import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k h : ℕ, k ≤ 300 → 2 ≤ k → 2 ≤ h →
    ({n : ℕ | (∃ x : ℕ, (∃ j : ℕ, x = 16^j) ∧ n = 1 + 2*x*(x-1)) ∧
      ∃ d last : ℕ, ∃ w : ℚ, d ∣ 19^k * 181^h ∧ w ≤ 5/4 ∧
      Relation.ReflTransGen
      (fun (a b : ℕ × ℕ × ℚ) => ∃ p : ℕ,
        p.Prime ∧ p % 3 = 1 ∧ p ≠ 19 ∧ p ≠ 181 ∧
        (a.2.1 = 0 ∨ p < a.2.1) ∧ p ∣ a.1 ∧
        b = (a.1 / p * ordCompl[2] (p+1), p, a.2.2 * (1 + 1 / (p : ℚ))))
      (n, 0, 1) (d, last, w)}).Finite

def H2 : Prop :=
  ∀ k h : ℕ, 300 < k → 2 ≤ k → 2 ≤ h →
    ({n : ℕ | (∃ x : ℕ, (∃ j : ℕ, x = 16^j) ∧ n = 1 + 2*x*(x-1)) ∧
      ∃ d last : ℕ, ∃ w : ℚ, d ∣ 19^k * 181^h ∧ w ≤ 5/4 ∧
      Relation.ReflTransGen
      (fun (a b : ℕ × ℕ × ℚ) => ∃ p : ℕ,
        p.Prime ∧ p % 3 = 1 ∧ p ≠ 19 ∧ p ≠ 181 ∧
        (a.2.1 = 0 ∨ p < a.2.1) ∧ p ∣ a.1 ∧
        b = (a.1 / p * ordCompl[2] (p+1), p, a.2.2 * (1 + 1 / (p : ℚ))))
      (n, 0, 1) (d, last, w)}).Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k h
  by_cases hle : k ≤ 300
  · exact h1 k h hle
  · exact h2 k h (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1_H2_R1_H2_R1
