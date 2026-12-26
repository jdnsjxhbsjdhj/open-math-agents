import Mathlib

namespace OMA.S_g_agnostic_mq_learning_acc0

/-- Boolean inputs of length `n`. -/
abbrev Input (n : ℕ) : Type := Fin n → Bool

/-- Constant-depth `ACC⁰` circuit syntax with `AND`, `OR`, `NOT`, and `MOD_m` gates. -/
inductive ACC0Circuit (n : ℕ) : Type where
  | input : Fin n → ACC0Circuit n
  | const : Bool → ACC0Circuit n
  | not : ACC0Circuit n → ACC0Circuit n
  | and : List (ACC0Circuit n) → ACC0Circuit n
  | or : List (ACC0Circuit n) → ACC0Circuit n
  | mod : ℕ → ℕ → List (ACC0Circuit n) → ACC0Circuit n

/-- Semantics of an `ACC⁰` circuit on an input `x : Input n`. -/
def ACC0Circuit.eval {n : ℕ} : ACC0Circuit n → Input n → Bool
  | .input i, x => x i
  | .const b, _ => b
  | .not c, x => !c.eval x
  | .and cs, x => cs.attach.all (fun ⟨c, _⟩ => c.eval x)
  | .or cs, x => cs.attach.any (fun ⟨c, _⟩ => c.eval x)
  | .mod m r cs, x =>
      if m = 0 then false
      else ((cs.attach.map (fun ⟨c, _⟩ => c.eval x)).count true) % m == r % m

/-- Depth of an `ACC⁰` circuit (inputs and constants have depth `0`). -/
def ACC0Circuit.depth {n : ℕ} : ACC0Circuit n → ℕ
  | .input _ => 0
  | .const _ => 0
  | .not c => c.depth + 1
  | .and cs => 1 + (cs.map ACC0Circuit.depth).foldl max 0
  | .or cs => 1 + (cs.map ACC0Circuit.depth).foldl max 0
  | .mod _ _ cs => 1 + (cs.map ACC0Circuit.depth).foldl max 0

/-- Parity / negated-parity function (`MOD_2` gate on a subset `S` of input variables). -/
def parityFunc {n : ℕ} (S : Input n) (neg : Bool) (x : Input n) : Bool :=
  let odd := ((Finset.univ.filter (fun i : Fin n => S i && x i)).card % 2 == 1)
  xor neg odd

/-- A deterministic membership-query decision tree querying an unknown Boolean function
`f : Input n → Bool` and outputting a value of type `α`. -/
inductive MQAlg (n : ℕ) (α : Type) : Type where
  | output : α → MQAlg n α
  | query : Input n → (Bool → MQAlg n α) → MQAlg n α

/-- Execute a membership-query algorithm with oracle access to `f`. -/
def MQAlg.run {n : ℕ} {α : Type} (f : Input n → Bool) : MQAlg n α → α
  | .output a => a
  | .query x k => (k (f x)).run f

/-- Worst-case number of membership queries made by an `MQAlg`. -/
def MQAlg.queries {n : ℕ} {α : Type} : MQAlg n α → ℕ
  | .output _ => 0
  | .query _ k => 1 + max (k false).queries (k true).queries

/-- Uniform disagreement error between two Boolean functions on `{0, 1}^n`. -/
noncomputable def err {n : ℕ} (h f : Input n → Bool) : ℝ :=
  ((Finset.univ.filter (fun x : Input n => h x ≠ f x)).card : ℝ) / ((2 : ℝ) ^ n)

open Classical in
/-- Nontrivial (polynomial-query) agnostic membership-query learning for depth-1 `ACC⁰[2]`
(`MOD_2` parity gates, a class of size `2^{n+1}`):
there exists a universal constant `C` such that for all `n` and accuracy/confidence parameters
`ε, δ ∈ (0, 1]`, there is a randomized membership-query learner making at most
`C * (n + 1)^2 / (ε^8 * δ)` queries (beating brute force `2^n` exponentially) that, given oracle
access to ANY target Boolean function `f : Input n → Bool`, outputs a depth-1 `ACC⁰` circuit `h`
whose disagreement error satisfies `err h.eval f ≤ err (parityFunc S b) f + ε` simultaneously for
all `MOD_2` gates `(S, b)` with probability at least `1 - δ`. -/
theorem main :
    ∃ C : ℕ,
      ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
        ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
          (alg : Ω → MQAlg n (ACC0Circuit n)),
          (∀ ω : Ω, ((alg ω).queries : ℝ) ≤ (C : ℝ) * (((n : ℝ) + 1) ^ 2 / (ε ^ 8 * δ))) ∧
          ∀ f : Input n → Bool,
            (∀ ω : Ω, ((alg ω).run f).depth ≤ 1) ∧
            1 - δ ≤
              ((Finset.univ.filter (fun ω : Ω =>
                ∀ (S : Input n) (b : Bool),
                  err (((alg ω).run f).eval) f ≤ err (parityFunc S b) f + ε)).card : ℝ) /
              (Fintype.card Ω : ℝ) := by
  sorry

end OMA.S_g_agnostic_mq_learning_acc0
