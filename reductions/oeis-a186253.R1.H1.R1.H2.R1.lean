import OMAReductions.R_oeis_a186253_R1_H1_R1

/-!
Split H2 at i = 300.
-/

namespace OMA.R_oeis_a186253_R1_H1_R1_H2_R1

open OMA.S_oeis_a186253 (v)
open OMA.R_oeis_a186253_R1 (after_positive after_zero gcd_dvd_landing)

def H1 : Prop :=
  ∀ i d : ℕ, i ≤ 300 → 0 < v i → 1 < Nat.gcd (v i) (i + 1) → 9 ≤ d → ¬d.Prime → Odd d →
    Odd (i + 2 + v (i + 1)) → Nat.gcd (Nat.gcd (v i) (i + 1)) d = 1 →
    d < v (i + 1) → v (i + 1) < d + d.minFac → d ∣ i + 2 + v (i + 1) →
    (∀ x, d < x → x ≤ v (i + 1) → Nat.gcd x (i + 2 + v (i + 1)) = 1) →
    (i + 2 + v (i + 1) - d + 1).Prime

def H2 : Prop :=
  ∀ i d : ℕ, 300 < i → 0 < v i → 1 < Nat.gcd (v i) (i + 1) → 9 ≤ d → ¬d.Prime → Odd d →
    Odd (i + 2 + v (i + 1)) → Nat.gcd (Nat.gcd (v i) (i + 1)) d = 1 →
    d < v (i + 1) → v (i + 1) < d + d.minFac → d ∣ i + 2 + v (i + 1) →
    (∀ x, d < x → x ≤ v (i + 1) → Nat.gcd x (i + 2 + v (i + 1)) = 1) →
    (i + 2 + v (i + 1) - d + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a186253_R1_H1_R1.H2 := by
  intro h1 h2 i d
  by_cases hle : i ≤ 300
  · exact h1 i d hle
  · exact h2 i d (by omega)

end OMA.R_oeis_a186253_R1_H1_R1_H2_R1
