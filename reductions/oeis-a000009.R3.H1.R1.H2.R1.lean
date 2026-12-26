import OMAReductions.R_oeis_a000009_R3_H1_R1

/-!
Split tail 379172 ≤ x at x = 380172.
-/

namespace OMA.R_oeis_a000009_R3_H1_R1_H2_R1

open OMA.S_oeis_a000009

def H1 : Prop :=
  ∀ x : ℕ, 379172 ≤ x → x ≤ 380172 → ∃ a : ℕ,
      (∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m) ∧
        (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s → 2 * s ≤ a → ¬ s ∣ a) ∧
        x < a ∧ a ≤ 2 * x

/-! ## Glue

The chain is `a 0` = the `H1` seed and `a (i + 1)` = the `H2` successor of `a i`.  Since
every `a i ≥ 379172 > 0`, the strict increase gives injectivity, and cleanliness gives
both the pairing non-divisibility and the incomparability with R3's seed. -/

def H2 : Prop :=
  ∀ x : ℕ, 380172 < x → ∃ a : ℕ,
      (∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m) ∧
        (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s → 2 * s ≤ a → ¬ s ∣ a) ∧
        x < a ∧ a ≤ 2 * x

/-! ## Glue

The chain is `a 0` = the `H1` seed and `a (i + 1)` = the `H2` successor of `a i`.  Since
every `a i ≥ 379172 > 0`, the strict increase gives injectivity, and cleanliness gives
both the pairing non-divisibility and the incomparability with R3's seed. -/

theorem main : H1 → H2 → OMA.R_oeis_a000009_R3_H1_R1.H2 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 380172
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_oeis_a000009_R3_H1_R1_H2_R1
