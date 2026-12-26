import OMAReductions.R_Erdos955_erdos_955_R1_H2_R1

/-!
# Exact `m = 1` Discharge, Dyadic Density-Multiplier Reduction (`m = 2^r`), and `m = 2` vs. `3 ≤ m` Split for `Erdos955.erdos_955.R1.H2.R1.H2`

Unconditionally proves:
1. `m = 1`: `1 * ((Finset.range N).filter _).card ≤ (Finset.range N).card = N` holds for all `N`.
2. For every `m ≥ 3`, `m ≤ 2 ^ m` implies `m * card ≤ 2 ^ m * card ≤ N`, reducing all target
   multipliers `m ≥ 3` to dyadic powers `2 ^ r` (`2 ≤ r`).

Splits the remaining `m ≥ 2` regime cleanly into:
- `H1`: half-density bound `m = 2`;
- `H2`: dyadic density bounds `2 ^ r` (`2 ≤ r`).
-/

namespace OMA.R_Erdos955_erdos_955_R1_H2_R1_H2_R2

open scoped Classical

/-- Half-density bound (`m = 2`) for large-image nonprime aliquot preimages of sparse sets. -/
def H1 : Prop :=
  ∀ A : Set ℕ,
    (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((Finset.range N).filter (fun n => n ∈ A)).card ≤ N) →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 * ((Finset.range N).filter (fun x => ¬ x.Prime ∧ N < (∑ d ∈ x.properDivisors, d) ^ 3 ∧
        (∑ d ∈ x.properDivisors, d) ∈ A)).card ≤ N

/-- Dyadic density bounds (`m = 2 ^ r`, `2 ≤ r`) for large-image nonprime aliquot preimages of
sparse sets. -/
def H2 : Prop :=
  ∀ A : Set ℕ,
    (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((Finset.range N).filter (fun n => n ∈ A)).card ≤ N) →
    ∀ r : ℕ, 2 ≤ r → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 ^ r * ((Finset.range N).filter (fun x => ¬ x.Prime ∧ N < (∑ d ∈ x.properDivisors, d) ^ 3 ∧
        (∑ d ∈ x.properDivisors, d) ∈ A)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos955_erdos_955_R1_H2_R1.H2 := by
  intro h2 hdyad A hA m hm
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨0, fun N _ => ?_⟩
    rw [one_mul]
    calc ((Finset.range N).filter _).card ≤ (Finset.range N).card := Finset.card_filter_le _ _
      _ = N := Finset.card_range N
  · by_cases hm2 : m = 2
    · subst hm2
      exact h2 A hA
    · obtain ⟨N₀, hN₀⟩ := hdyad A hA m (by omega)
      have hle : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      exact ⟨N₀, fun N hN => le_trans (Nat.mul_le_mul_right _ hle) (hN₀ N hN)⟩

end OMA.R_Erdos955_erdos_955_R1_H2_R1_H2_R2
