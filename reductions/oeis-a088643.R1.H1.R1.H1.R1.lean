import OMAReductions.R_oeis_a088643_R1_H1_R1

/-!
Split H1 interval 2 ≤ m at m = 302.
-/

namespace OMA.R_oeis_a088643_R1_H1_R1_H1_R1

open OMA.S_oeis_a088643 (next build row)

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 302 → Even m → ¬ (2 * m - 1).Prime →
    ¬ (Nat.findGreatest Nat.Prime (2 * m - 1) - 2).Prime →
    (∀ c : ℕ, 2 ≤ c → c < m → Even c → ¬ (2 * c - 1).Prime →
      (row c).toFinset = Finset.Icc 1 c) →
    (row m).toFinset = Finset.Icc 1 m

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → Even m → ¬ (2 * m - 1).Prime →
    ¬ (Nat.findGreatest Nat.Prime (2 * m - 1) - 2).Prime →
    (∀ c : ℕ, 2 ≤ c → c < m → Even c → ¬ (2 * c - 1).Prime →
      (row c).toFinset = Finset.Icc 1 c) →
    (row m).toFinset = Finset.Icc 1 m

theorem main : H1 → H2 → OMA.R_oeis_a088643_R1_H1_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 302
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a088643_R1_H1_R1_H1_R1
