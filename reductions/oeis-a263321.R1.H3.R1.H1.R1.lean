import OMAReductions.R_oeis_a263321_R1_H3_R1

/-!
Split H1 interval 10 < n at n = 310.
-/

namespace OMA.R_oeis_a263321_R1_H3_R1_H1_R1

open OMA.S_oeis_a263321

def H1 : Prop :=
  ∀ n : ℕ, 10 < n → n ≤ 310 → 4 * ((Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card ≤ a n →
    a n % 8 = 4 →
    False

def H2 : Prop :=
  ∀ n : ℕ, 310 < n → 4 * ((Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card ≤ a n →
    a n % 8 = 4 →
    False

theorem main : H1 → H2 → OMA.R_oeis_a263321_R1_H3_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 310
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a263321_R1_H3_R1_H1_R1
