import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → p.Prime → Odd p → ∀ (j : ℕ), 1 < j → 2 * j < p → ∀ (a b : ℤ),
    (∑ l ∈ Finset.range (j + 1), if l % 2 = 0 then (j.choose l : ℤ) * 2 ^ (l / 2) else 0) *
        (∑ k ∈ Finset.range (p + 1),
          if k % 2 = 1 then (p.choose k : ℤ) * a ^ (p - k) * b ^ k * 2 ^ (k / 2) else 0) +
      (∑ l ∈ Finset.range (j + 1), if l % 2 = 1 then (j.choose l : ℤ) * 2 ^ (l / 2) else 0) *
        (∑ k ∈ Finset.range (p + 1),
          if k % 2 = 0 then (p.choose k : ℤ) * a ^ (p - k) * b ^ k * 2 ^ (k / 2) else 0) = 1 →
      False

open Finset

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → p.Prime → Odd p → ∀ (j : ℕ), 1 < j → 2 * j < p → ∀ (a b : ℤ),
    (∑ l ∈ Finset.range (j + 1), if l % 2 = 0 then (j.choose l : ℤ) * 2 ^ (l / 2) else 0) *
        (∑ k ∈ Finset.range (p + 1),
          if k % 2 = 1 then (p.choose k : ℤ) * a ^ (p - k) * b ^ k * 2 ^ (k / 2) else 0) +
      (∑ l ∈ Finset.range (j + 1), if l % 2 = 1 then (j.choose l : ℤ) * 2 ^ (l / 2) else 0) *
        (∑ k ∈ Finset.range (p + 1),
          if k % 2 = 0 then (p.choose k : ℤ) * a ^ (p - k) * b ^ k * 2 ^ (k / 2) else 0) = 1 →
      False

open Finset

theorem main : H1 → H2 → OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H2_R1
