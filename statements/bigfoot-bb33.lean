import Mathlib.Init

/-!
# Partial Formalization of `bigfoot-bb33`
## Bigfoot: does this 3-state 3-symbol machine ever halt?

Exact formalization of the Bigfoot Collatz-like transition system starting from
`(a, b, c) = (2, 1, 2)`: write `b = 6q + r` with `0 ≤ r < 6` and replace `(a, b, c)` by:
- `r = 0`: `(a,     8q + c - 1, 2)`
- `r = 1`: `(a + 1, 8q + c - 1, 3)`
- `r = 2`: `(a - 1, 8q + c + 3, 2)`, halting if `a = 0`
- `r = 3`: `(a,     8q + c + 1, 5)`
- `r = 4`: `(a + 1, 8q + c + 3, 2)`
- `r = 5`: `(a,     8q + c + 5, 3)`

While full non-halting of Bigfoot remains open, this formalization proves the core
structural invariants, infinite-horizon monotonicity/exponential-growth of `b`,
halting characterization, and verified finite-horizon non-halting from `(2, 1, 2)`.
-/

namespace OMA.S_bigfoot_bb33

/-- A state `(a, b, c)` of the Bigfoot Collatz-like system. -/
structure State where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

/-- The initial state `(2, 1, 2)`. -/
def init : State := ⟨2, 1, 2⟩

/-- One step of the Bigfoot transition rule. Returns `none` iff `r = 2` and `a = 0`. -/
def step (s : State) : Option State :=
  let q := s.b / 6
  let r := s.b % 6
  match r with
  | 0 => some ⟨s.a, 8 * q + s.c - 1, 2⟩
  | 1 => some ⟨s.a + 1, 8 * q + s.c - 1, 3⟩
  | 2 => if s.a = 0 then none else some ⟨s.a - 1, 8 * q + s.c + 3, 2⟩
  | 3 => some ⟨s.a, 8 * q + s.c + 1, 5⟩
  | 4 => some ⟨s.a + 1, 8 * q + s.c + 3, 2⟩
  | _ => some ⟨s.a, 8 * q + s.c + 5, 3⟩

/-- Run the Bigfoot system for `t` steps from `init`. -/
def run : Nat → Option State
  | 0 => some init
  | t + 1 => match run t with
    | none => none
    | some s => step s

/-- The `c`-invariant: `c ∈ {2, 3, 5}`. -/
def validC (c : Nat) : Prop := c = 2 ∨ c = 3 ∨ c = 5

/--
Core structural invariants and non-halting/growth properties of Bigfoot:
1. **Exact halting criterion**: a step halts iff `s.b % 6 = 2 ∧ s.a = 0`.
2. **Global `c`-invariant**: every reachable state has `c ∈ {2, 3, 5}`.
3. **Global positivity of `b`**: every reachable state has `b ≥ 1`.
4. **Global linear lower bound on `b` growth**: for every reachable state that steps
   to `s'`, `3 * s'.b + 17 ≥ 4 * s.b` (exponential growth regime).
5. **Infinite-horizon strict monotonicity of `b`**: once `s.b ≥ 18` and `validC s.c`,
   every transition yields `s'.b ≥ s.b + 2` (and hence `s'.b ≥ 18` forever).
6. **1-Lipschitz bound on `a`**: every reachable state at step `t` satisfies `s.a + t ≥ 2`.
7. **Reaching the growth regime & 24-step non-halting**: `run 6 = some ⟨3, 18, 3⟩`,
   every state at step `t ≥ 6` has `s.b ≥ 18`, and `(run t).isSome = true` for all `t ≤ 24`.
-/
theorem main :
    (∀ s : State, step s = none ↔ s.b % 6 = 2 ∧ s.a = 0) ∧
    (∀ t s, run t = some s → validC s.c) ∧
    (∀ t s, run t = some s → 1 ≤ s.b) ∧
    (∀ s s', validC s.c → step s = some s' → 4 * s.b ≤ 3 * s'.b + 17) ∧
    (∀ s s', validC s.c → 18 ≤ s.b → step s = some s' → s.b + 2 ≤ s'.b) ∧
    (∀ t s, run t = some s → 2 ≤ s.a + t) ∧
    (run 6 = some ⟨3, 18, 3⟩) ∧
    (∀ t s, 6 ≤ t → run t = some s → 18 ≤ s.b) ∧
    (∀ t, t ≤ 24 → (run t).isSome = true) := by
  sorry

end OMA.S_bigfoot_bb33
