import Mathlib

/-!
# A072564: Numbers m such that the absolute values of the real and imaginary part of zeta(1/2 + m*i) are both < 1.

Source: https://oeis.org/A072564
Credit: @jswiergo

The sequence (offset 1, data 1, 2, 3, 4, 5, 6, 13, 14, 15, 21, ...) lists, in increasing order, the
positive integers `m` with `|Re ζ(1/2 + m i)| < 1` and `|Im ζ(1/2 + m i)| < 1`.

The OEIS comment states: "Conjecture: lim_{n->infinity} a(n)/n = C exists, with 5 < C < 6."
An editorial note appended to it (Kotesovec, 2021) says that the conjecture was based on erroneous
terms and that C is about 2.05. This file states the conjecture exactly as recorded, including the
range `5 < C < 6`; by the editorial note it is expected to be false.

Translation choices:
* `ζ` is Mathlib's `riemannZeta`, the meromorphic continuation of the Riemann zeta function; on the
  critical line `Re s = 1/2` it is the usual analytic continuation.
* `a(n)` (1-indexed) is `Nat.nth IsTerm (n - 1)`, the `(n-1)`-st (0-indexed) element of the set of
  terms. If that set were finite, `Nat.nth` returns `0` past its end, the ratio tends to `0`, and the
  statement is false, matching the fact that the conjecture presupposes an infinite sequence.
* The value at `n = 0` (where the ratio is `0 / 0 = 0` in Lean) does not affect the limit.
-/

namespace OMA.S_oeis_a072564

open Filter Topology

/-- `m` is a term of A072564: `m` is a positive integer and both the real and the imaginary part
of `ζ(1/2 + m i)` have absolute value less than `1`. -/
def IsTerm (m : ℕ) : Prop :=
  0 < m ∧ |(riemannZeta ((1 / 2 : ℂ) + (m : ℂ) * Complex.I)).re| < 1 ∧
    |(riemannZeta ((1 / 2 : ℂ) + (m : ℂ) * Complex.I)).im| < 1

/-- `a(n)` for `n ≥ 1`: the `n`-th term of A072564 in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- The OEIS conjecture: `lim_{n → ∞} a(n)/n = C` exists, with `5 < C < 6`. -/
theorem main :
    ∃ C : ℝ, 5 < C ∧ C < 6 ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 C) := by
  sorry

end OMA.S_oeis_a072564
