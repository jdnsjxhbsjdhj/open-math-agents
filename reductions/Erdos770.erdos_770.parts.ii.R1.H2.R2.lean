import OMAReductions.R_Erdos770_erdos_770_parts_ii_R1

/-!
# Monotonicity in `M`, Dyadic Bound Reduction (`M = 2^r`), and `M = 2` vs. `3 ≤ M` Split for `Erdos770.erdos_770.parts.ii.R1.H2`

Unconditionally proves that the prime witness condition `M < p ∧ ∀ i ∈ [2, M], i ^ n % p = 1`
is downward monotone in `M`: any witness for `2 ^ M` is also a witness for `M` (since `M ≤ 2 ^ M`).

Splits `Erdos770.erdos_770.parts.ii.R1.H2` cleanly into:
- `H1`: base case `M = 2` (for all large `n`, some odd prime `p > 2` divides `2 ^ n - 1`, i.e., `2 ^ n % p = 1`);
- `H2`: dyadic cutoffs `M = 2 ^ r` (`2 ≤ r`: `4, 8, 16, ...`).
-/

namespace OMA.R_Erdos770_erdos_770_parts_ii_R1_H2_R2

/-- Base case `M = 2`: eventually some prime `p > 2` satisfies `2 ^ n % p = 1`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ 2 < p ∧ 2 ^ n % p = 1

/-- Dyadic cutoffs `M = 2 ^ r` (`2 ≤ r`). -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ p : ℕ, p.Prime ∧ 2 ^ r < p ∧ ∀ i : ℕ, 2 ≤ i → i ≤ 2 ^ r → i ^ n % p = 1

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_ii_R1.H2 := by
  intro h2 hdyad M hM
  by_cases hM2 : M = 2
  · subst hM2
    obtain ⟨N, hN⟩ := h2
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨p, hp, h2p, hmod⟩ := hN n hn
    refine ⟨p, hp, h2p, fun i hi1 hi2 => ?_⟩
    have hi : i = 2 := by omega
    subst hi
    exact hmod
  · obtain ⟨N, hN⟩ := hdyad M (by omega)
    have hle : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨p, hp, hMp, hmod⟩ := hN n hn
    exact ⟨p, hp, lt_of_le_of_lt hle hMp, fun i hi1 hi2 => hmod i hi1 (le_trans hi2 hle)⟩

end OMA.R_Erdos770_erdos_770_parts_ii_R1_H2_R2
