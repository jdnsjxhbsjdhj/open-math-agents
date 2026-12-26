import OMAReductions.R_oeis_a375345_R3

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a375345_R3_H2_R1

open OMA.S_oeis_a375345

def H1 : Prop :=
  ∀ k c : ℕ, k ≤ 300 → 1 ≤ k → (c = 1 ∨ c = 2) → Odd (3 * k + c) →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + c)).Prime

def H2 : Prop :=
  ∀ k c : ℕ, 300 < k → 1 ≤ k → (c = 1 ∨ c = 2) → Odd (3 * k + c) →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + c)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a375345_R3.H2 := by
  intro h1 h2 k c
  by_cases hle : k ≤ 300
  · exact h1 k c hle
  · exact h2 k c (by omega)

end OMA.R_oeis_a375345_R3_H2_R1
