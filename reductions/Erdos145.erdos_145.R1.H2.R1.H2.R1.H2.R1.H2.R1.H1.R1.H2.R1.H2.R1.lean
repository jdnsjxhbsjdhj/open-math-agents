import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Split the linear-to-cubic range ((2^n)^k) <= x < ((2^n)^k)^3 at the scale
x^5 = ((2^n)^k)^14 (exponent 14/5 = 2.8). Above this scale, decompose bad x k
by whether a start has at least (n*k/100)/10 distinct primes in the narrow band
(2^(9*n*k/10), 2^(n*k)] square-dividing shifts in Icc 1 (n*k/100). The
complement H1 is closed by the elementary Chebyshev and 3/2-geometric level
sieve; the narrow-band collision core H2 sits inside the x^(7/11) Heath-Brown
square-sieve regime since 9/14 > 7/11; H3 is the remaining lower range. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset Filter
open scoped Topology

/-- Exponent 14/5 to 3, low-and-huge-prime runs: fewer than (n*k/100)/10 primes
in (2^(9*n*k/10), 2^(n*k)] square-dividing some v+j for j in Icc 1 (n*k/100). -/
def H1 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  let highCount (n k v : ℕ) : ℕ :=
    ((Ioc (2 ^ (9 * (n * k) / 10)) (2 ^ (n * k))).filter fun p =>
      p.Prime ∧ ∃ j ∈ Icc 1 (n * k / 100), p ^ 2 ∣ v + j).card
  ∀ n : ℕ, 4 ≤ n → ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, K ≤ k →
    (((2:ℝ)^n)^k)^14 ≤ x^5 → x < (((2:ℝ)^n)^k)^3 →
    ((2:ℝ)^n)^k * (((bad x k).filter fun v => ¬ (n * k / 100) / 10 ≤ highCount n k v).card : ℝ) ≤ C*x

/-- Exponent 14/5 to 3, narrow-band high-prime runs: at least (n*k/100)/10 primes
in (2^(9*n*k/10), 2^(n*k)] square-dividing some v+j for j in Icc 1 (n*k/100). -/
def H2 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  let highCount (n k v : ℕ) : ℕ :=
    ((Ioc (2 ^ (9 * (n * k) / 10)) (2 ^ (n * k))).filter fun p =>
      p.Prime ∧ ∃ j ∈ Icc 1 (n * k / 100), p ^ 2 ∣ v + j).card
  ∀ n : ℕ, 4 ≤ n → ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, K ≤ k →
    (((2:ℝ)^n)^k)^14 ≤ x^5 → x < (((2:ℝ)^n)^k)^3 →
    ((2:ℝ)^n)^k * (((bad x k).filter fun v => (n * k / 100) / 10 ≤ highCount n k v).card : ℝ) ≤ C*x

/-- Lower range: ((2^n)^k) at most x, with x^5 below ((2^n)^k)^14. -/
def H3 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ n : ℕ, 4 ≤ n → ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, K ≤ k →
    ((2:ℝ)^n)^k ≤ x → x^5 < (((2:ℝ)^n)^k)^14 → ((2:ℝ)^n)^k * ((bad x k).card : ℝ) ≤ C*x

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro low high lower n hn
  obtain ⟨K1, C1, hC1, hb1⟩ := low n hn
  obtain ⟨K2, C2, hC2, hb2⟩ := high n hn
  obtain ⟨K3, C3, hC3, hb3⟩ := lower n hn
  refine ⟨max (max K1 K2) K3, max (C1 + C2) C3, lt_max_of_lt_left (add_pos hC1 hC2), ?_⟩
  filter_upwards [hb1, hb2, hb3, eventually_ge_atTop (0:ℝ)] with x h1 h2 h3 x0
  intro k hk hkx hkx3
  by_cases h : (((2:ℝ)^n)^k)^14 ≤ x^5
  · have hk1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have hk2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have b1 := h1 k hk1 h hkx3
    have b2 := h2 k hk2 h hkx3
    have hsplit : (((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)).card : ℝ) =
      ((((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)).filter fun v =>
          (n * k / 100) / 10 ≤ ((Ioc (2 ^ (9 * (n * k) / 10)) (2 ^ (n * k))).filter fun p =>
            p.Prime ∧ ∃ j ∈ Icc 1 (n * k / 100), p ^ 2 ∣ v + j).card).card : ℝ) +
      ((((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)).filter fun v =>
          ¬ (n * k / 100) / 10 ≤ ((Ioc (2 ^ (9 * (n * k) / 10)) (2 ^ (n * k))).filter fun p =>
            p.Prime ∧ ∃ j ∈ Icc 1 (n * k / 100), p ^ 2 ∣ v + j).card).card : ℝ) := by
      exact_mod_cast (card_filter_add_card_filter_not _).symm
    have hsum : ((2:ℝ)^n)^k * (((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)).card : ℝ) ≤ (C1 + C2) * x := by
      rw [hsplit, mul_add]
      linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right (le_max_left _ _) x0)
  · have hk3 : K3 ≤ k := le_trans (le_max_right _ _) hk
    exact le_trans (h3 k hk3 hkx (lt_of_not_ge h))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) x0)

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
