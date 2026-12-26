import OMAReductions.R_oeis_a374140_R1

/-!
Split tail 5 < n at n = 305.
-/

namespace OMA.R_oeis_a374140_R1_H2_R1

open OMA.S_oeis_a374140

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 305 → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) → a n ≤ (toep n t).permanent

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) → a n ≤ (toep n t).permanent

theorem main : H1 → H2 → OMA.R_oeis_a374140_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a374140_R1_H2_R1
