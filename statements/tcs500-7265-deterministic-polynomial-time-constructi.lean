import Mathlib

/-!
# Deterministic polynomial-time construction of a prime of a given bit length

Source: https://vaclavrozhon.github.io/TCS500/ (catalog entry TCS-7265,
https://vaclavrozhon.github.io/TCS500/catalog.csv, and its Lean declaration
TCS500.Full.D.primeByLength,
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupD/Arithmetic.lean#L64)

Is there a uniform deterministic algorithm that constructs a prime of every requested bit length
in polynomial bit time? The input is the unary string `1^n` (`n` copies of the symbol one; its
length `n`, not the binary length of `n`, is the input size), for any integer `n ≥ 2`; other input
strings impose no requirements. The output must be the binary expansion of some prime `p` with
`2^(n-1) ≤ p < 2^n`; any prime of this interval will do. That is, the output is a string
`y = y_0 y_1 … y_(n-1)` of length exactly `n` with first bit `y_0 = 1` whose value
`y_0 * 2^(n-1) + y_1 * 2^(n-2) + … + y_(n-1)` is prime, with no leading zeros, extra bits or
certificate.

An algorithm `A` is a deterministic multitape Turing machine with one read-only input tape,
finitely many work tapes and a binary output stream; its finite control, finite tape alphabets
and number of tapes do not depend on the input. Each transition reads the symbols under the
heads, changes the finite control, writes at most one symbol on each work tape, moves each head
by at most one cell (cells have addresses `0, 1, 2, …`, and a left move from cell `0` stays
there) and appends at most one bit to the output; a halt state ends the computation. One
transition costs one step, and there are no random bits, oracles or advice. The assertion is:
there are one such `A` and constants `C, k ≥ 1` such that for every `n ≥ 2`, on input `1^n`,
`A` reaches its halt state after at most `C * n^k` transitions having output exactly the binary
expansion of a prime `p` with `2^(n-1) ≤ p < 2^n`. A negative answer must show that every
program and every such bound fail at some length `n ≥ 2`.

Conventions:
- Machine model: Mathlib's multi-stack Turing machines `Turing.FinTM2` (finitely many stacks,
  function labels and internal states). `Turing.TM2ComputableInPolyTime ea eb f` provides one
  machine and one polynomial `q : Polynomial ℕ` such that, started with `ea a` on its input
  stack (all other stacks empty), the machine reaches within `q.eval (ea a).length` applications
  of its step function the halting configuration whose output stack holds `eb (f a)` (all other
  stacks empty, internal state back at its initial value; clearing the stacks takes time linear
  in the input length plus the running time). The source's finite tape alphabets are imposed as
  `∀ k, Finite (M.tm.Γ k)`, as in the merged statement e-det-exact-matching. One TM2 step runs
  one statement of bounded size, and multi-stack machines and the source's multitape machines
  simulate each other with constant-factor overhead plus linear time to copy the input and
  write the output (a tape is a pair of stacks, a stack is a tape), so polynomial time here is
  the source's.
- Input: `Computability.unaryEncodeNat n`, the list of `n` copies of `true`, that is the unary
  string `1^n` of length `n`. Only these inputs are constrained, as in the source.
- Output: `Computability.encodeNat p`, Mathlib's binary encoding of `p` without leading zeros,
  listing the bits from the least significant one (top of the output stack) to the most
  significant one (bottom). It is the source's output stream `y_0 … y_(n-1)` with each emitted
  bit pushed onto the stack; any fixed bit order is equivalent anyway, since reversing a stack
  takes linear time. For `2^(n-1) ≤ p < 2^n` it has exactly `n` bits and ends with `true`, so
  the source's output condition becomes `(f n).Prime ∧ 2 ^ (n - 1) ≤ f n ∧ f n < 2 ^ n`, the
  equivalent form the source itself states and its Lean declaration uses.
- `f n` is the prime output on input `1^n`. Mathlib's notion also asks the machine to halt
  within the polynomial bound on `1^0` and `1^1`, with an arbitrary output `f 0`, `f 1`: no
  restriction, since a machine can test whether `n < 2` in a constant number of steps. A
  polynomial `q` with natural coefficients and the source's bound `C * n^k` with `C, k ≥ 1`
  define the same notion, because `q.eval n ≤ q.eval 1 * n ^ q.natDegree` for `n ≥ 1`.
- `ℕ` includes `0`; for `n ≥ 2` the subtraction `n - 1` is exact. Prime means `Nat.Prime`.
- `main` states the positive answer (such an algorithm exists); a proof of its negation answers
  the question negatively.

Credit: @cenyejinxi
-/

namespace OMA.S_tcs500_7265_deterministic_polynomial_time_constructi

/-- `f : ℕ → ℕ` is computed in deterministic polynomial time by a finite-alphabet multi-stack
Turing machine that reads `n` in unary (`n` copies of `true`) and writes `f n` in binary
(`Computability.encodeNat`). -/
def UnaryToBinaryPolyTime (f : ℕ → ℕ) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime Computability.unaryEncodeNat Computability.encodeNat f,
    ∀ k, Finite (M.tm.Γ k)

/-- One deterministic polynomial-time algorithm outputs, on input `1^n` for every `n ≥ 2`, the
binary expansion of a prime `p` with `2^(n-1) ≤ p < 2^n`. -/
theorem main :
    ∃ f : ℕ → ℕ, UnaryToBinaryPolyTime f ∧
      ∀ n : ℕ, 2 ≤ n → (f n).Prime ∧ 2 ^ (n - 1) ≤ f n ∧ f n < 2 ^ n := by
  sorry

end OMA.S_tcs500_7265_deterministic_polynomial_time_constructi
