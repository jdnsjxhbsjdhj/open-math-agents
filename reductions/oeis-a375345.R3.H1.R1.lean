import OMAReductions.R_oeis_a375345_R3

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a375345_R3_H1_R1

open OMA.S_oeis_a375345

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → Odd k →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k)).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → Odd k →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a375345_R3.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a375345_R3_H1_R1
