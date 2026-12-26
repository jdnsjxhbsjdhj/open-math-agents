import Mathlib

/-!
# Dobbertin's conjecture: every APN power function is Gold, Kasami, Welch, Niho, inverse or Dobbertin

Source: https://eprint.iacr.org/2020/1359
Credit: @lucchs

For `n ≥ 1` and an exponent `d`, the map `x → x^d` on `GF(2^n)` is almost perfect
nonlinear (APN) when `x^d + (x + a)^d = b` has at most two solutions for every
`a ≠ 0` and every `b`.

Dobbertin's conjecture (2000) says that if `x^d` is APN on `GF(2^n)`, then after
cyclotomic equivalence (`d ~ 2^i d mod (2^n - 1)`) and inversion when invertible
(`d ~ d⁻¹`), `d` is the exponent of one of the six known infinite families:
Gold, Kasami, Welch, Niho, inverse, or Dobbertin.

Formalization notes:
- `GF(2^n)` is Mathlib's `GaloisField 2 n`.
- Exponents are taken in `1 ≤ d < 2^n - 1`; the residue class `0 mod (2^n - 1)` is
  excluded, as usual (the functions `x^0` and `x^(2^n - 1)` differ at `0`).
- In the Gold and Kasami families the index `i` is taken with `1 ≤ i < n`,
  because `2^i` (and both exponents) only depend on `i mod n`.
- A counterexample is a pair `(n, d)` with `1 ≤ n`, `1 ≤ d < 2^n - 1`, `x^d` APN,
  and `d` not equivalent to any of the six families; it is the negation of `main`.
-/

namespace OMA.S_dobbertin_apn_power_conjecture

noncomputable instance (n : ℕ) : Fintype (GaloisField 2 n) := Fintype.ofFinite _

/-- `x → x^d` on `GF(2^n)` is almost perfect nonlinear (APN): for every `a ≠ 0`
and every `b`, the equation `x^d + (x + a)^d = b` has at most two solutions. -/
noncomputable def IsAPNPow (n d : ℕ) : Prop :=
  by
    classical
    exact ∀ a b : GaloisField 2 n, a ≠ 0 →
      (Finset.univ.filter (fun x : GaloisField 2 n =>
        (x + a) ^ d + x ^ d = b)).card ≤ 2

/-- Cyclotomic equivalence of exponents modulo `2^n - 1`:
`d ≡ 2^i e (mod 2^n - 1)` for some `0 ≤ i < n`. -/
def cycEq (n d e : ℕ) : Prop :=
  ∃ i < n, d % (2 ^ n - 1) = (2 ^ i * e) % (2 ^ n - 1)

/-- The exponent of one of the six known APN power families on `GF(2^n)`:
Gold, Kasami, Welch, Niho, inverse, and Dobbertin. -/
def knownFamily (n e : ℕ) : Prop :=
  -- Gold and Kasami
  (∃ i, 1 ≤ i ∧ i < n ∧ Nat.Coprime i n ∧
    (e = 2 ^ i + 1 ∨ e = 2 ^ (2 * i) - 2 ^ i + 1)) ∨
  -- Welch, Niho and inverse
  (∃ t, n = 2 * t + 1 ∧
    (e = 2 ^ t + 3 ∨
     e = 2 ^ (2 * t) - 1 ∨
     (Even t ∧ e = 2 ^ t + 2 ^ (t / 2) - 1) ∨
     (Odd t ∧ e = 2 ^ t + 2 ^ ((3 * t + 1) / 2) - 1))) ∨
  -- Dobbertin
  (∃ i, 1 ≤ i ∧ n = 5 * i ∧
    e = 2 ^ (4 * i) + 2 ^ (3 * i) + 2 ^ (2 * i) + 2 ^ i - 1)

/-- `d` is equivalent, up to cyclotomic equivalence and inversion, to the
exponent of one of the six known APN power families. -/
def KnownAPNExp (n d : ℕ) : Prop :=
  ∃ e, knownFamily n e ∧
    (cycEq n d e ∨
      ∃ d', (d * d') % (2 ^ n - 1) = 1 % (2 ^ n - 1) ∧ cycEq n d' e)

/-- Dobbertin's conjecture: every APN power exponent on `GF(2^n)` is equivalent
to an exponent of one of the six known families. -/
theorem main :
    ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → d < 2 ^ n - 1 →
      IsAPNPow n d → KnownAPNExp n d := by
  sorry

end OMA.S_dobbertin_apn_power_conjecture
