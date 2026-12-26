import OMAReductions.R_oeis_a229857_R2

/-!
Split tail 6 ≤ n at n = 306.
-/

namespace OMA.R_oeis_a229857_R2_H2_R1

open Finset OMA.S_oeis_a229857

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 306 → ((m n : ℝ)*Real.log 2 - 1.05) * 2^(m n-n-2) ≤
    3*((m n : ℝ)*Real.log 2) *
      ∑ p ∈ (Icc (2^(n+2)+1) ((2^(2^n)+1)/(3*2^(n+2)+1))).filter
        (fun p : ℕ => p.Prime ∧ 2^(n+2) ∣ p-1 ∧ Odd ((p-1)/2^(n+2))), Real.log p

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → ((m n : ℝ)*Real.log 2 - 1.05) * 2^(m n-n-2) ≤
    3*((m n : ℝ)*Real.log 2) *
      ∑ p ∈ (Icc (2^(n+2)+1) ((2^(2^n)+1)/(3*2^(n+2)+1))).filter
        (fun p : ℕ => p.Prime ∧ 2^(n+2) ∣ p-1 ∧ Odd ((p-1)/2^(n+2))), Real.log p

theorem main : H1 → H2 → OMA.R_oeis_a229857_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 306
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a229857_R2_H2_R1
