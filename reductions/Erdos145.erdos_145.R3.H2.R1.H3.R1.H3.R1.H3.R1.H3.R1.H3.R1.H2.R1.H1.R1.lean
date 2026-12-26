import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Bucket decomposition of the m = 4 sharp strip H1 (2^(9*k)*(k+1)^24 <= floor x < 2^(28*k/3))
into two independent prime-scale regimes:
- H1 (octuple-sieve strip): intervals where primes in [2^(5*k/4), 2^s3(k)) cover at least
  (2^k / 2 - 1) / 16 of the interior integers, bounded via the 4-prime (octuple) lattice-rank sieve.
- H2 (complementary buckets): intervals where those primes cover fewer than (2^k / 2 - 1) / 16
  of the interior integers, handled by small-prime covering, r = 4 CRT below 2^(5*k/4),
  the 3-prime (sextuple) lattice-rank sieve on [2^s3(k), 2^(4*k)), and r = 1 above 2^(4*k).
-/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Octuple-sieve bucket at m = 4 for primes in [2^(5*k/4), 2^s3(k)). -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    2 ^ (9 * k) * (k + 1) ^ 24 ≤ ⌊x⌋₊ →
    ⌊x⌋₊ ^ 3 < 2 ^ (28 * k) →
    let octBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      2 ^ k / 2 - 1 ≤ 16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
        ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
          p < 2 ^ ((4 * k + 2) / 3 + 2 * (Nat.log 2 (k + 1) + 1) + 18) ∧
          p ^ 2 ∣ v + j).card
    ((2 : ℝ) ^ 4) ^ k * (octBad.card : ℝ) ≤ C * x

/-- Complementary buckets at m = 4: r = 4 CRT below 2^(5*k/4), sextuple above 2^s3(k), and r = 1 above 2^(4*k). -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    2 ^ (9 * k) * (k + 1) ^ 24 ≤ ⌊x⌋₊ →
    ⌊x⌋₊ ^ 3 < 2 ^ (28 * k) →
    let restBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      (∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ 4 * (Nat.log 2 p + 1)) ∧
      16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
        ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
          p < 2 ^ ((4 * k + 2) / 3 + 2 * (Nat.log 2 (k + 1) + 1) + 18) ∧
          p ^ 2 ∣ v + j).card < 2 ^ k / 2 - 1
    ((2 : ℝ) ^ 4) ^ k * (restBad.card : ℝ) ≤ C * x

theorem main :
    H1 → H2 → OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨C1, hC1, hev1⟩ ⟨C2, hC2, hev2⟩
  refine ⟨C1 + C2, add_nonneg hC1 hC2, ?_⟩
  filter_upwards [hev1, hev2] with x hx1 hx2 k hlo hhi
  dsimp only
  let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2 ^ k / 2),
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ 4 * (Nat.log 2 p + 1)
  let octBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    2 ^ k / 2 - 1 ≤ 16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
      ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
        p < 2 ^ ((4 * k + 2) / 3 + 2 * (Nat.log 2 (k + 1) + 1) + 18) ∧
        p ^ 2 ∣ v + j).card
  let restBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    (∀ j ∈ Ioo 0 (2 ^ k / 2),
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ 4 * (Nat.log 2 p + 1)) ∧
    16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
      ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
        p < 2 ^ ((4 * k + 2) / 3 + 2 * (Nat.log 2 (k + 1) + 1) + 18) ∧
        p ^ 2 ∣ v + j).card < 2 ^ k / 2 - 1
  have hsub : smoothBad ⊆ octBad ∪ restBad := by
    intro v hv
    rcases mem_filter.mp hv with ⟨hvR, hvP⟩
    by_cases hcond : 2 ^ k / 2 - 1 ≤ 16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
        ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
          p < 2 ^ ((4 * k + 2) / 3 + 2 * (Nat.log 2 (k + 1) + 1) + 18) ∧
          p ^ 2 ∣ v + j).card
    · exact mem_union_left _ (mem_filter.mpr ⟨hvR, hcond⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hvR, hvP, Nat.lt_of_not_le hcond⟩)
  have hcard_nat : smoothBad.card ≤ octBad.card + restBad.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hcard_r : (smoothBad.card : ℝ) ≤ (octBad.card : ℝ) + (restBad.card : ℝ) := by
    exact_mod_cast hcard_nat
  have h1 : ((2 : ℝ) ^ 4) ^ k * (octBad.card : ℝ) ≤ C1 * x := by
    convert hx1 k hlo hhi
  have h2 : ((2 : ℝ) ^ 4) ^ k * (restBad.card : ℝ) ≤ C2 * x := by
    convert hx2 k hlo hhi
  have hmul := mul_le_mul_of_nonneg_left hcard_r (show (0 : ℝ) ≤ ((2 : ℝ) ^ 4) ^ k by positivity)
  have hfin : ((2 : ℝ) ^ 4) ^ k * (smoothBad.card : ℝ) ≤ (C1 + C2) * x := by
    linarith only [hmul, h1, h2]
  convert hfin

end OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
