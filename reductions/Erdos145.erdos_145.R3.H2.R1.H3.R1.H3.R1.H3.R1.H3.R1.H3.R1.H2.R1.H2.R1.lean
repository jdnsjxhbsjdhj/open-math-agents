import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Elimination of the polylogarithmic slack factors at the exact sextuple/octuple
barriers for all m >= 3 via pinned-weight dyadic shell decompositions and an
unaveraged rank-1 sextuple estimate:

- H1 (exact polylog-free strip for m = 3 and m >= 5): removes (k + 1)^45 at m = 3
  and (k + 1)^21 at m >= 5, down to exact 2^(19 * k) <= floor x ^ 3 and
  2^((3 * m - 3) * k) <= floor x.
- H2 (exact polylog-free octuple bucket at m = 4): removes (k + 1)^24 at m = 4
  for primes in [2^(5 * k / 4), 2^((4 * k + 2) / 3)).
- H3 (exact polylog-free complementary buckets at m = 4): handles small primes,
  r = 4 CRT below 2^(5 * k / 4), pinned-weight sextuple on [2^((4 * k + 2) / 3), 2^(4 * k)),
  and r = 1 above 2^(4 * k) down to exact 2^(9 * k) <= floor x.
- H4 (exact polylog-free open higher-moment window, all m >= 3): strictly below
  2^(19 * k) in floor x ^ 3 at m = 3, 2^(9 * k) at m = 4, and 2^((3 * m - 3) * k)
  at m >= 5.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Unconditional polylog-free sextuple/CRT strip at m = 3 and m >= 5. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → m ≠ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    (m = 3 → 2 ^ (19 * k) ≤ ⌊x⌋₊ ^ 3) →
    (m = 3 → ⌊x⌋₊ ^ 3 < 2 ^ (19 * k) * (k + 1) ^ 45) →
    (5 ≤ m → 2 ^ ((3 * m - 3) * k) ≤ ⌊x⌋₊) →
    (5 ≤ m → ⌊x⌋₊ < 2 ^ ((3 * m - 3) * k) * (k + 1) ^ 21) →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

/-- Unconditional polylog-free octuple-sieve bucket at m = 4 down to exact 2^(9 * k). -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    2 ^ (9 * k) ≤ ⌊x⌋₊ →
    ⌊x⌋₊ < 2 ^ (9 * k) * (k + 1) ^ 24 →
    let octBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      2 ^ k / 2 - 1 ≤ 16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
        ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
          p < 2 ^ ((4 * k + 2) / 3) ∧
          p ^ 2 ∣ v + j).card
    ((2 : ℝ) ^ 4) ^ k * (octBad.card : ℝ) ≤ C * x

/-- Unconditional polylog-free complementary buckets at m = 4 down to exact 2^(9 * k). -/
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    2 ^ (9 * k) ≤ ⌊x⌋₊ →
    ⌊x⌋₊ < 2 ^ (9 * k) * (k + 1) ^ 24 →
    let restBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      (∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ 4 * (Nat.log 2 p + 1)) ∧
      16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
        ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
          p < 2 ^ ((4 * k + 2) / 3) ∧
          p ^ 2 ∣ v + j).card < 2 ^ k / 2 - 1
    ((2 : ℝ) ^ 4) ^ k * (restBad.card : ℝ) ≤ C * x

/-- Remaining open higher-moment dyadic decay window with exact polylog-free cutoffs. -/
def H4 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    (m = 3 → ⌊x⌋₊ ^ 3 < 2 ^ (19 * k)) →
    (m = 4 → ⌊x⌋₊ < 2 ^ (9 * k)) →
    (5 ≤ m → ⌊x⌋₊ < 2 ^ ((3 * m - 3) * k)) →
    ⌊x⌋₊ < 2 ^ ((3 * m - 2) * k) →
    (2 ^ k / 2 - 1) ^ 5 < (2 * ⌊x⌋₊ + 5) * (Nat.log 2 (2 * ⌊x⌋₊ + 5) + 1) ^ 6 →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 m hm
  by_cases hm4 : m = 4
  · subst hm4
    obtain ⟨C2, hC2, hev2⟩ := h2
    obtain ⟨C3, hC3, hev3⟩ := h3
    obtain ⟨C4, hC4, hev4⟩ := h4 4 (by decide)
    refine ⟨max (C2 + C3) C4, le_trans (add_nonneg hC2 hC3) (le_max_left _ _), ?_⟩
    filter_upwards [hev2, hev3, hev4, eventually_ge_atTop (0 : ℝ)] with
      x hx2 hx3 hx4 hx0 k _h3 h4hi _h5 hhi hfifth
    dsimp only
    by_cases hcut : 2 ^ (9 * k) ≤ ⌊x⌋₊
    · let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        ∀ j ∈ Ioo 0 (2 ^ k / 2),
          ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ 4 * (Nat.log 2 p + 1)
      let octBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        2 ^ k / 2 - 1 ≤ 16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
          ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
            p < 2 ^ ((4 * k + 2) / 3) ∧
            p ^ 2 ∣ v + j).card
      let restBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        (∀ j ∈ Ioo 0 (2 ^ k / 2),
          ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ 4 * (Nat.log 2 p + 1)) ∧
        16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
          ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
            p < 2 ^ ((4 * k + 2) / 3) ∧
            p ^ 2 ∣ v + j).card < 2 ^ k / 2 - 1
      have hsub : smoothBad ⊆ octBad ∪ restBad := by
        intro v hv
        rcases mem_filter.mp hv with ⟨hvR, hvP⟩
        by_cases hcond : 2 ^ k / 2 - 1 ≤ 16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
            ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
              p < 2 ^ ((4 * k + 2) / 3) ∧
              p ^ 2 ∣ v + j).card
        · exact mem_union_left _ (mem_filter.mpr ⟨hvR, hcond⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hvR, hvP, Nat.lt_of_not_le hcond⟩)
      have hcard_r : (smoothBad.card : ℝ) ≤ (octBad.card : ℝ) + (restBad.card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      have hb2 : ((2 : ℝ) ^ 4) ^ k * (octBad.card : ℝ) ≤ C2 * x := by
        refine (le_of_eq ?_).trans (hx2 k hcut (h4hi rfl))
        apply congrArg (fun n : ℕ => ((2 : ℝ) ^ 4) ^ k * (n : ℝ))
        apply congrArg Finset.card
        ext v
        simp only [octBad, Finset.mem_filter]
      have hb3 : ((2 : ℝ) ^ 4) ^ k * (restBad.card : ℝ) ≤ C3 * x := by
        refine (le_of_eq ?_).trans (hx3 k hcut (h4hi rfl))
        apply congrArg (fun n : ℕ => ((2 : ℝ) ^ 4) ^ k * (n : ℝ))
        apply congrArg Finset.card
        ext v
        simp only [restBad, Finset.mem_filter]
      have hmul := mul_le_mul_of_nonneg_left hcard_r (show (0 : ℝ) ≤ ((2 : ℝ) ^ 4) ^ k by positivity)
      have hsum : ((2 : ℝ) ^ 4) ^ k * (smoothBad.card : ℝ) ≤ (C2 + C3) * x := by
        linarith only [hmul, hb2, hb3]
      have hfin := hsum.trans (mul_le_mul_of_nonneg_right (le_max_left (C2 + C3) C4) hx0)
      refine (le_of_eq ?_).trans hfin
      apply congrArg (fun n : ℕ => ((2 : ℝ) ^ 4) ^ k * (n : ℝ))
      apply congrArg Finset.card
      ext v
      simp only [smoothBad, Finset.mem_filter]
    · have hb4 := (hx4 k (fun h => by omega) (fun _ => Nat.lt_of_not_le hcut) (fun h => by omega)
        hhi hfifth).trans (mul_le_mul_of_nonneg_right (le_max_right (C2 + C3) C4) hx0)
      refine (le_of_eq ?_).trans hb4
      apply congrArg (fun n : ℕ => ((2 : ℝ) ^ 4) ^ k * (n : ℝ))
      apply congrArg Finset.card
      ext v
      simp only [Finset.mem_filter]
  · obtain ⟨C1, hC1, hev1⟩ := h1 m hm hm4
    obtain ⟨C4, hC4, hev4⟩ := h4 m hm
    refine ⟨max C1 C4, le_trans hC1 (le_max_left _ _), ?_⟩
    filter_upwards [hev1, hev4, eventually_ge_atTop (0 : ℝ)] with
      x hx1 hx4 hx0 k h3hi _h4 h5hi hhi hfifth
    dsimp only
    by_cases hm3 : m = 3
    · by_cases hcut : 2 ^ (19 * k) ≤ ⌊x⌋₊ ^ 3
      · exact (hx1 k (fun _ => hcut) (fun _ => h3hi hm3) (fun h => by omega) (fun h => by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_left C1 C4) hx0)
      · exact (hx4 k (fun _ => Nat.lt_of_not_le hcut) (fun h => by omega) (fun h => by omega)
          hhi hfifth).trans (mul_le_mul_of_nonneg_right (le_max_right C1 C4) hx0)
    · have hm5 : 5 ≤ m := by omega
      by_cases hcut : 2 ^ ((3 * m - 3) * k) ≤ ⌊x⌋₊
      · exact (hx1 k (fun h => by omega) (fun h => by omega) (fun _ => hcut) (fun _ => h5hi hm5)).trans
          (mul_le_mul_of_nonneg_right (le_max_left C1 C4) hx0)
      · exact (hx4 k (fun h => by omega) (fun h => by omega) (fun _ => Nat.lt_of_not_le hcut)
          hhi hfifth).trans (mul_le_mul_of_nonneg_right (le_max_right C1 C4) hx0)

end OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
