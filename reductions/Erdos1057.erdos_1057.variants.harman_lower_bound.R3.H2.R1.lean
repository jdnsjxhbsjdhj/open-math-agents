import OMAReductions.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3
import Mathlib

-- Reduction Erdos1057.erdos_1057.variants.harman_lower_bound.R3.H2.R1 of step
-- Erdos1057.erdos_1057.variants.harman_lower_bound.R3.H2
-- Credit: @bigdegenenergy

/-!
# Separating the binomial count from the analytic prime reservoir

The parent step asks for a prime reservoir `P` together with the binomial ratio
`2 ^ (0.3389 * m) * C(|P|, n) ≤ C(|P|, t)`.  In the method of Alford, Granville and
Pomerance (Annals of Math. 139, 1994, Section 3) this ratio is bounded from below by
the elementary estimate `C(N, t) / C(N, n) ≥ ((N - t) / t) ^ (t - n)`, so the analytic
input only has to supply a reservoir that is large compared with `t`.

* `H1` is the elementary estimate: for `n ≤ t ≤ N` with `0 < t`,
  `((N - t) / t) ^ (t - n) * C(N, n) ≤ C(N, t)`.
* `H2` is the analytic reservoir (Harman 2005 / 2008, Lichtman 2022) with the binomial
  ratio replaced by the power `((|P| - t) / t) ^ (t - n)`.

The loss between the two forms is a factor of at most `e` for each of the `t - n`
factors, which is `o(1)` in the exponent when `|P| / t` grows.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3_H2_R1

open Finset Filter Real

/-- Elementary lower bound for a ratio of binomial coefficients. -/
def H1 : Prop :=
  ∀ N n t : ℕ, n ≤ t → t ≤ N → 0 < t →
    (((N : ℝ) - t) / t) ^ (t - n) * (N.choose n : ℝ) ≤ (N.choose t : ℝ)

/-- Analytic prime reservoir at dyadic scales with a power in place of the binomial ratio. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ (k L b n t : ℕ) (P : Finset ℕ),
    0 < L ∧ 0 < b ∧ Nat.Coprime k L ∧
    n + 2 ≤ t ∧ t ≤ P.card ∧ ((b ^ t : ℕ) : ℝ) ≤ (2 : ℝ) ^ m ∧
    (∀ p ∈ P, p.Prime ∧ p ≤ b ∧ ¬ p ∣ k * L ∧ k ∣ p - 1 ∧ p - 1 ∣ k * L) ∧
    (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤ (n + 1 : ℝ) ∧
    (2 : ℝ) ^ ((m : ℝ) * 0.3389) ≤ (((P.card : ℝ) - t) / t) ^ (t - n)

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3.H2 := by
  intro h1 h2
  filter_upwards [h2] with m hm
  obtain ⟨k, L, b, n, t, P, hL, hb, hkL, hnt, htP, cap, hP, hdav, ratio⟩ := hm
  refine ⟨k, L, b, n, t, P, hL, hb, hkL, hnt, htP, cap, hP, hdav, ?_⟩
  have hc : (0 : ℝ) ≤ (P.card.choose n : ℝ) := by positivity
  calc (2 : ℝ) ^ ((m : ℝ) * 0.3389) * (P.card.choose n : ℝ)
      ≤ (((P.card : ℝ) - t) / t) ^ (t - n) * (P.card.choose n : ℝ) :=
        mul_le_mul_of_nonneg_right ratio hc
    _ ≤ (P.card.choose t : ℝ) := h1 P.card n t (by omega) htP (by omega)

end OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3_H2_R1
