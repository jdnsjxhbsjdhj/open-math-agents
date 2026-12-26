import OMAReductions.R_oeis_a093600_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a093600_R1_H1_R1

def H1 : Prop :=
  ∀ n e : ℕ, n ≤ 300 → 3 ≤ n → 4 ≤ e → (n : ℤ) ^ e ∣ OMA.S_oeis_a093600.a n →
    (n : ℤ) ^ (e - 3) ∣
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n),
        (1 : ℚ) / (((k : ℚ) * ((n : ℚ) - k)) ^ 2)).num

def H2 : Prop :=
  ∀ n e : ℕ, 300 < n → 3 ≤ n → 4 ≤ e → (n : ℤ) ^ e ∣ OMA.S_oeis_a093600.a n →
    (n : ℤ) ^ (e - 3) ∣
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n),
        (1 : ℚ) / (((k : ℚ) * ((n : ℚ) - k)) ^ 2)).num

theorem main : H1 → H2 → OMA.R_oeis_a093600_R1.H1 := by
  intro h1 h2 n e
  by_cases hle : n ≤ 300
  · exact h1 n e hle
  · exact h2 n e (by omega)

end OMA.R_oeis_a093600_R1_H1_R1
