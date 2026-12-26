import OMAReductions.R_oeis_a389852_R1_H2_R1_H1_R1

/-!
# Reduction oeis-a389852.R1.H2.R1.H1.R1.H2.R1: four new linear polynomial families for n % 6 = 4

We eliminate four new residue classes among remaining even cube-free `n > 1000` with
`n % 6 = 4` (none subsumed by `n % 8 = 0` or any of the seven parent exclusions) via
explicit positive linear polynomial identities solving `n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3`:

1. `n % 2394 = 1456` (`n = 2394 * t + 1456`):
   `d = 29 * t + 14`, `x = 11 * t + 5`, `y = 15 * t + 14`, `z = 27 * t + 11`
2. `n % 2826 = 1792` (`n = 2826 * t + 1792`):
   `d = 29 * t + 21`, `x = 11 * t + 12`, `y = 15 * t + 4`, `z = 27 * t + 21`
3. `n % 4914 = 3718` (`n = 4914 * t + 3718`):
   `d = 28 * t + 21`, `x = 18 * t + 7`, `y = 19 * t + 21`, `z = 21 * t + 15`
4. `n % 5922 = 3724` (`n = 5922 * t + 3724`):
   `d = 28 * t + 17`, `x = 18 * t + 5`, `y = 19 * t + 8`, `z = 21 * t + 20`

The remaining `n % 6 = 4` classes are then partitioned mod 12 into `H1` (`n % 12 = 4`,
equivalently `n % 8 = 4` given `n % 8 ≠ 0`) and `H2` (`n % 12 = 10`).
-/

namespace OMA.R_oeis_a389852_R1_H2_R1_H1_R1_H2_R1

/-- Remaining even cube-free `n > 1000` with `n % 12 = 4` (and `n % 8 = 4`). -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 12 = 4 → n % 8 = 4 →
    n % 90 ≠ 64 → n % 234 ≠ 124 → n % 234 ≠ 136 → n % 378 ≠ 28 →
    n % 486 ≠ 334 → n % 666 ≠ 664 → n % 1188 ≠ 1072 →
    n % 2394 ≠ 1456 → n % 2826 ≠ 1792 → n % 4914 ≠ 3718 → n % 5922 ≠ 3724 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d ^ 3 ≡ x ^ 3 + y ^ 3 + z ^ 3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- Remaining even cube-free `n > 1000` with `n % 12 = 10`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 12 = 10 →
    n % 90 ≠ 64 → n % 234 ≠ 124 → n % 234 ≠ 136 → n % 378 ≠ 28 →
    n % 486 ≠ 334 → n % 666 ≠ 664 → n % 1188 ≠ 1072 →
    n % 2394 ≠ 1456 → n % 2826 ≠ 1792 → n % 4914 ≠ 3718 → n % 5922 ≠ 3724 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d ^ 3 ≡ x ^ 3 + y ^ 3 + z ^ 3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a389852_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn hcf hm6 h8 h90 h234a h234b h378 h486 h666 h1188 hloc
  by_cases c2394 : n % 2394 = 1456
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2394 * t + 1456 := ⟨(n - 1456) / 2394, by omega⟩
    exact ⟨29 * t + 14, 11 * t + 5, 15 * t + 14, 27 * t + 11,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c2826 : n % 2826 = 1792
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2826 * t + 1792 := ⟨(n - 1792) / 2826, by omega⟩
    exact ⟨29 * t + 21, 11 * t + 12, 15 * t + 4, 27 * t + 21,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c4914 : n % 4914 = 3718
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4914 * t + 3718 := ⟨(n - 3718) / 4914, by omega⟩
    exact ⟨28 * t + 21, 18 * t + 7, 19 * t + 21, 21 * t + 15,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c5922 : n % 5922 = 3724
  · obtain ⟨t, rfl⟩ : ∃ t, n = 5922 * t + 3724 := ⟨(n - 3724) / 5922, by omega⟩
    exact ⟨28 * t + 17, 18 * t + 5, 19 * t + 8, 21 * t + 20,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases hm12 : n % 12 = 4
  · have h8_4 : n % 8 = 4 := by
      clear h1 h2 hn hcf h90 h234a h234b h378 h486 h666 h1188 c2394 c2826 c4914 c5922 hloc
      omega
    exact h1 n hn hcf hm12 h8_4 h90 h234a h234b h378 h486 h666 h1188
      c2394 c2826 c4914 c5922 hloc
  · have hm12_10 : n % 12 = 10 := by
      clear h1 h2 hn hcf h8 h90 h234a h234b h378 h486 h666 h1188 c2394 c2826 c4914 c5922 hloc
      omega
    exact h2 n hn hcf hm12_10 h90 h234a h234b h378 h486 h666 h1188
      c2394 c2826 c4914 c5922 hloc

end OMA.R_oeis_a389852_R1_H2_R1_H1_R1_H2_R1
