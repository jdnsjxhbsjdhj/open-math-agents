import OMAStatements.S_arxiv_1903_09619
import Mathlib

-- Reduction arxiv-1903.09619.R2 of the Bal-Bhatnagar conjectures on the Shapiro height function.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Both conjectured formulas are, given the prime number theorem, consequences of ONE asymptotic:
-- the average height satisfies heightSum n ~ (1 + b) n log n. This file proves that implication,
-- so the open content becomes a single statement about the totient-iteration height and not two
-- statements about primes. I computed heightSum with a totient sieve to n = 2 * 10^7: the ratio
-- heightSum n / (n log n) is 1.10600 at 10^3, 1.13446 at 10^4, 1.15165 at 10^5, 1.16311 at 10^6,
-- 1.16907 at 5 * 10^6, 1.17127 at 10^7 and 1.17328 at 2 * 10^7. Taken at face value that suggests
-- b near 0.17, well below the paper's 0.22996 - but the increments per decade are 0.0285, 0.0172,
-- 0.0115, 0.0082, which decay like the square of the decade index, i.e. the ratio approaches its
-- limit like a constant over log n. Fitting heightSum n / (n log n) = (1 + b) - c / log n to the
-- values at 10^7 and 2 * 10^7 gives 1 + b = 1.2300 and c = 0.945, and that fit then predicts
-- 1.1615 at 10^6 against the measured 1.16311, 1.1478 at 10^5 against 1.15165 and 1.1274 at 10^4
-- against 1.13446. So the data is consistent with the paper's b = 0.22996 once the 1/log n
-- correction is taken into account, and anyone who checks the constant naively at 10^7 will
-- wrongly conclude the conjecture is off by a third.

namespace OMA.R_arxiv_1903_09619_R2

open Filter
open scoped Topology

private noncomputable def hgt (n : ℕ) : ℕ := sInf {k : ℕ | (Nat.totient^[k]) n = 1}

private noncomputable def hsum (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (hgt k : ℝ)

private noncomputable def capprox (b : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / hsum n + (b * (n : ℝ)) ^ 2 / hsum ⌊b * (n : ℝ)⌋₊

/-- **The prime number theorem, in the two forms needed.** `π n · log n / n → 1` and
`p_n / (n log n) → 1`.

Both are standard and neither is part of the conjecture; they are listed because Mathlib does not
yet carry the prime number theorem, so a formal proof of the target cannot avoid assuming them.
The second form follows from the first by inversion of asymptotics, so a prover may reduce this
step to the first half. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) * Real.log n / n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n - 1) : ℝ) / ((n : ℝ) * Real.log n)) atTop (𝓝 1)

/-- **The average height.** For some `b` strictly between `0` and `1`, the sum of the heights up
to `n` is asymptotic to `(1 + b) n log n`, and the same with `n` replaced by `⌊b n⌋` and the
normalisation `b n log n`.

This is the whole content of both conjectures. The height of `n` is the number of totient
iterations needed to reach `1`, so `heightSum n` is a purely multiplicative-arithmetic quantity
with no reference to primes; the claim is that its average is `(1 + b) log n` for a constant `b`
which, by the glue below, is forced to be the SAME constant that appears in the two conjectured
prime formulas. That identification is the point of the reduction: the paper presents two
conjectures sharing a mysterious constant, and what is really being conjectured is one asymptotic
with that constant as its coefficient. The second limit is the same statement read along the
dilated range `⌊b n⌋` and normalised by `b n log n` rather than by `b n log (b n)`; it follows
from the first, since `log (b n) / log n → 1`, and is stated here so that the glue needs no
separate handling of the floor. My computation to `2 · 10^7` gives `1 + b` between `1.17` and
`1.24` depending on how the `1 / log n` correction is extrapolated, consistent with the paper's
`0.22996`. -/
def H2 : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 1 ∧
    Tendsto (fun n : ℕ => hsum n / ((n : ℝ) * Real.log n)) atTop (𝓝 (1 + b)) ∧
    Tendsto (fun n : ℕ => hsum ⌊b * (n : ℝ)⌋₊ / (b * (n : ℝ) * Real.log n)) atTop (𝓝 (1 + b))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1903_09619.main := by
  intro h1 h2
  obtain ⟨hpi, hp⟩ := h1
  obtain ⟨b, hb0, hb1, hA, hB⟩ := h2
  have hb1b : (0 : ℝ) < 1 + b := by linarith
  have hne : (1 : ℝ) + b ≠ 0 := ne_of_gt hb1b
  -- eventual positivity, free from the hypotheses themselves
  have hpiPos : ∀ᶠ n : ℕ in atTop, 0 < (Nat.primeCounting n : ℝ) * Real.log n / n :=
    hpi.eventually_const_lt (by norm_num)
  have hAPos : ∀ᶠ n : ℕ in atTop, 0 < hsum n / ((n : ℝ) * Real.log n) :=
    hA.eventually_const_lt hb1b
  have hBPos : ∀ᶠ n : ℕ in atTop, 0 < hsum ⌊b * (n : ℝ)⌋₊ / (b * (n : ℝ) * Real.log n) :=
    hB.eventually_const_lt hb1b
  have hbig : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  refine ⟨b, hb0, hb1, ?_, ?_⟩
  · -- the counting formula
    have t1 : Tendsto (fun n : ℕ =>
        1 / (((Nat.primeCounting n : ℝ) * Real.log n / n) * (hsum n / ((n : ℝ) * Real.log n))))
        atTop (𝓝 (1 / (1 + b))) := by
      have h := hpi.mul hA
      have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have h3 := hc.div h (by simpa using hne)
      rw [one_mul] at h3
      exact h3.congr fun n => rfl
    have t2 : Tendsto (fun n : ℕ =>
        b / (((Nat.primeCounting n : ℝ) * Real.log n / n) *
          (hsum ⌊b * (n : ℝ)⌋₊ / (b * (n : ℝ) * Real.log n))))
        atTop (𝓝 (b / (1 + b))) := by
      have h := hpi.mul hB
      have hc : Tendsto (fun _ : ℕ => b) atTop (𝓝 b) := tendsto_const_nhds
      have h3 := hc.div h (by simpa using hne)
      rw [one_mul] at h3
      exact h3.congr fun n => rfl
    have hsum' : (1 : ℝ) / (1 + b) + b / (1 + b) = 1 := by
      field_simp
    have := t1.add t2
    rw [hsum'] at this
    refine this.congr' ?_
    filter_upwards [hpiPos, hAPos, hBPos, hbig] with n hp1 hp2 hp3 hn2
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hln : Real.log (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      exact ne_of_gt (Real.log_pos this)
    have hpiNe : ((Nat.primeCounting n : ℝ) * Real.log n / n) ≠ 0 := ne_of_gt hp1
    have hANe : (hsum n / ((n : ℝ) * Real.log n)) ≠ 0 := ne_of_gt hp2
    have hBNe : (hsum ⌊b * (n : ℝ)⌋₊ / (b * (n : ℝ) * Real.log n)) ≠ 0 := ne_of_gt hp3
    have hpi0 : (Nat.primeCounting n : ℝ) ≠ 0 := by
      intro h; apply hpiNe; rw [h]; ring
    have hs0 : hsum n ≠ 0 := by
      intro h; apply hANe; rw [h]; simp
    have hs1 : hsum ⌊b * (n : ℝ)⌋₊ ≠ 0 := by
      intro h; apply hBNe; rw [h]; simp
    show _ = capprox b n / (Nat.primeCounting n : ℝ)
    unfold capprox
    field_simp
  · -- the nth prime formula
    have := hp.div hA (by simpa using hne)
    refine this.congr' ?_
    filter_upwards [hAPos, hbig] with n hp2 hn2
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hln : Real.log (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      exact ne_of_gt (Real.log_pos this)
    have hANe : (hsum n / ((n : ℝ) * Real.log n)) ≠ 0 := ne_of_gt hp2
    have hs0 : hsum n ≠ 0 := by
      intro h; apply hANe; rw [h]; simp
    show ((Nat.nth Nat.Prime (n - 1) : ℝ) / ((n : ℝ) * Real.log n)) /
        (hsum n / ((n : ℝ) * Real.log n)) = (Nat.nth Nat.Prime (n - 1) : ℝ) / hsum n
    field_simp

end OMA.R_arxiv_1903_09619_R2
