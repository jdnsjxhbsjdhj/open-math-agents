import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Four-prime (octuple) lattice-rank sieve refinement of the open higher-moment
dyadic decay window H2 (m >= 3) at m = 4:

- H1 (octuple-sieve and sextuple/CRT strip at m = 4): pushes the unconditional
  cutoff at m = 4 from exponent 28 / 3 down to the sharp exponent 9 (up to
  (k + 1)^24 in floor x), matching the sextuple-sieve barrier at m = 4.
- H2 (sharpened open higher-moment window, all m >= 3): strictly below
  2^(9 * k) * (k + 1)^24 at m = 4, and unchanged at m = 3 and m >= 5.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Unconditional octuple-sieve, sextuple-sieve, and CRT strip at m = 4 down to exponent 9. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    2 ^ (9 * k) * (k + 1) ^ 24 ≤ ⌊x⌋₊ →
    ⌊x⌋₊ ^ 3 < 2 ^ (28 * k) →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ 4 * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ 4) ^ k * (smoothBad.card : ℝ) ≤ C * x

/-- Remaining open higher-moment dyadic decay window with m = 4 sharpened to exponent 9. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    (m = 3 → ⌊x⌋₊ ^ 3 < 2 ^ (19 * k) * (k + 1) ^ 45) →
    (m = 4 → ⌊x⌋₊ < 2 ^ (9 * k) * (k + 1) ^ 24) →
    (5 ≤ m → ⌊x⌋₊ < 2 ^ ((3 * m - 3) * k) * (k + 1) ^ 21) →
    ⌊x⌋₊ < 2 ^ ((3 * m - 2) * k) →
    (2 ^ k / 2 - 1) ^ 5 < (2 * ⌊x⌋₊ + 5) * (Nat.log 2 (2 * ⌊x⌋₊ + 5) + 1) ^ 6 →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

theorem main :
    H1 → H2 → OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 m hm
  by_cases hm4 : m = 4
  · subst hm4
    obtain ⟨C1, hC1, hev1⟩ := h1
    obtain ⟨C2, hC2, hev2⟩ := h2 4 (by decide)
    refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), ?_⟩
    filter_upwards [hev1, hev2, eventually_ge_atTop (0 : ℝ)] with x hx1 hx2 hx0 k _h3 h4 _h5 hhi hfifth
    dsimp only
    by_cases hcut : 2 ^ (9 * k) * (k + 1) ^ 24 ≤ ⌊x⌋₊
    · have h1 := (hx1 k hcut (h4 rfl)).trans (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hx0)
      refine (le_of_eq ?_).trans h1
      apply congrArg (fun n : ℕ => ((2 : ℝ) ^ 4) ^ k * (n : ℝ))
      apply congrArg Finset.card
      ext v
      simp only [Finset.mem_filter]
    · have h2 := (hx2 k (fun h => by omega) (fun _ => Nat.lt_of_not_le hcut) (fun h => by omega)
        hhi hfifth).trans (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hx0)
      refine (le_of_eq ?_).trans h2
      apply congrArg (fun n : ℕ => ((2 : ℝ) ^ 4) ^ k * (n : ℝ))
      apply congrArg Finset.card
      ext v
      simp only [Finset.mem_filter]
  · obtain ⟨C2, hC2, hev2⟩ := h2 m hm
    refine ⟨C2, hC2, ?_⟩
    filter_upwards [hev2] with x hx2 k h3 _h4 h5 hhi hfifth
    exact hx2 k h3 (fun h => by omega) h5 hhi hfifth

end OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
