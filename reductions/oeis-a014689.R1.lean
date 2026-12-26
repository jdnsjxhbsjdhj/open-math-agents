import OMAStatements.S_oeis_a014689

/-!
Reduction `oeis-a014689.R1` of Zhi-Wei Sun's conjecture on OEIS A014689.

We prove directly:
1. Residue normalization: `Int.ModEq m x r ↔ Int.ModEq m x (r % m)`, reducing
   arbitrary integer residues `r` to canonical representatives `0 ≤ r' < m`.
2. Index shift: for `n ≥ 1`, `primeAt n = (Nat.nth Nat.Prime (n - 1) : ℤ)`.
3. For `m = 1`, both sets are immediately infinite (proved via `Set.infinite_Ioi`).

This splits the remaining conjecture cleanly by sign and modulus into:
* `H1`: the minus sequence `Nat.nth Nat.Prime j - (j + 1) ≡ r (mod m)` for `2 ≤ m` and `0 ≤ r < m`;
* `H2`: the plus sequence `Nat.nth Nat.Prime j + (j + 1) ≡ r (mod m)` for `2 ≤ m` and `0 ≤ r < m`.
-/

namespace OMA.R_oeis_a014689_R1

open OMA.S_oeis_a014689

private lemma modEq_iff_emod {m x r : ℤ} :
    Int.ModEq m x r ↔ Int.ModEq m x (r % m) := by
  simp [Int.ModEq]

private lemma mod_one_infinite_sub (r : ℤ) :
    {n : ℕ | 0 < n ∧ Int.ModEq 1 (primeAt n - (n : ℤ)) r}.Infinite := by
  refine (Set.Ioi_infinite (0 : ℕ)).mono ?_
  intro n hn
  exact ⟨hn, by simp [Int.ModEq, Int.emod_one]⟩

private lemma mod_one_infinite_add (r : ℤ) :
    {n : ℕ | 0 < n ∧ Int.ModEq 1 (primeAt n + (n : ℤ)) r}.Infinite := by
  refine (Set.Ioi_infinite (0 : ℕ)).mono ?_
  intro n hn
  exact ⟨hn, by simp [Int.ModEq, Int.emod_one]⟩

/-- Minus branch for `m ≥ 2` and canonical residue `0 ≤ r < m`, zero-indexed. -/
def H1 : Prop :=
  ∀ m : ℤ, 2 ≤ m → ∀ r : ℤ, 0 ≤ r → r < m →
    {j : ℕ | Int.ModEq m ((Nat.nth Nat.Prime j : ℤ) - ((j + 1 : ℕ) : ℤ)) r}.Infinite

/-- Plus branch for `m ≥ 2` and canonical residue `0 ≤ r < m`, zero-indexed. -/
def H2 : Prop :=
  ∀ m : ℤ, 2 ≤ m → ∀ r : ℤ, 0 ≤ r → r < m →
    {j : ℕ | Int.ModEq m ((Nat.nth Nat.Prime j : ℤ) + ((j + 1 : ℕ) : ℤ)) r}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014689.main := by
  intro h1 h2 m hm r
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨mod_one_infinite_sub r, mod_one_infinite_add r⟩
  · have hm2 : 2 ≤ m := by omega
    have hr0 : 0 ≤ r % m := Int.emod_nonneg r (by omega)
    have hrm : r % m < m := Int.emod_lt_of_pos r (by omega)
    constructor
    · rw [Set.infinite_iff_exists_gt]
      intro M
      rcases (Set.infinite_iff_exists_gt.mp (h1 m hm2 (r % m) hr0 hrm)) M with ⟨j, hj, hMj⟩
      refine ⟨j + 1, ⟨by omega, ?_⟩, by omega⟩
      rw [modEq_iff_emod]
      simpa [primeAt] using hj
    · rw [Set.infinite_iff_exists_gt]
      intro M
      rcases (Set.infinite_iff_exists_gt.mp (h2 m hm2 (r % m) hr0 hrm)) M with ⟨j, hj, hMj⟩
      refine ⟨j + 1, ⟨by omega, ?_⟩, by omega⟩
      rw [modEq_iff_emod]
      simpa [primeAt] using hj

end OMA.R_oeis_a014689_R1
