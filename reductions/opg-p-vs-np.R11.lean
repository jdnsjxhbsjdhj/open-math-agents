import OMAStatements.S_opg_p_vs_np

/-!
# Oblivious Single-Tape Turing Machine → `P/poly` Reduction for `P vs. NP`

This reduction factors `PClass ≠ NPClass` through single-tape and head-oblivious single-tape
Turing machines into non-uniform NAND circuit complexity (`P/poly`):

1. **`H1` (true, tape simulation)**: every multi-stack polynomial-time decider (`PClass`) can be
   simulated in polynomial time on a deterministic single-tape Turing machine over an alphabet of
   size `a + 3` (`0` = blank, `1` = `false`, `2` = `true`, `3 .. a + 2` = work symbols), using the
   standard encoding of `k` stacks onto one tape (cf. Hennie–Stearns 1966; Sipser Theorem 3.13).
2. **`H2` (true, head-obliviousness)**: every deterministic single-tape polynomial-time decider
   can be simulated in polynomial time by a **head-oblivious** single-tape Turing machine whose
   head position at step `t` depends only on `t` and the input length `|x|` (cf. Pippenger–Fischer
   1979; expanding-sweep virtual-head-marker simulation in `O(p(n)^2 + n · p(n))` steps, and
   modern block-respecting oblivious tape models such as Williams STOC 2025).
3. **`H3` (true, circuit compilation)**: every oblivious single-tape polynomial-time decider
   admits polynomial-size NAND circuits (`P/poly`), by unrolling the fixed head schedule into a
   one-hot state-and-tape circuit of size `O(n + p(n))`.
4. **`H4` (open core)**: `NP ⊄ P/poly` — some language in `NPClass` has no polynomial-size family
   of NAND circuits.

## Proof of `main`
Assume `PClass = NPClass`. Given `L ∈ NPClass` resisting all polynomial-size NAND circuit families
(`H4`), rewrite `L ∈ PClass`, simulate `L` on a single-tape TM (`H1`), make the head schedule
oblivious (`H2`), and compile the oblivious machine to polynomial-size NAND circuits (`H3`),
contradicting `H4`.
-/

namespace OMA.R_opg_p_vs_np_R11

open OMA.S_opg_p_vs_np

/-- Every language in `PClass` is decidable in polynomial time by a deterministic single-tape
Turing machine over `Fin (a + 3)` (`0` = blank, `1` = `false`, `2` = `true`). -/
def H1 : Prop :=
  ∀ L : List Bool → Bool, L ∈ PClass →
    ∃ (s a : ℕ) (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
      (acc : Fin (s + 1) → Bool) (p : Polynomial ℕ),
      let init (x : List Bool) : ℤ → Fin (a + 3) := fun i =>
        match i with
        | Int.ofNat k => match x[k]? with | some false => 1 | some true => 2 | none => 0
        | Int.negSucc _ => 0
      let step (c : Fin (s + 1) × (ℤ → Fin (a + 3)) × ℤ) :=
        let r := δ c.1 (c.2.1 c.2.2)
        (r.1, Function.update c.2.1 c.2.2 r.2.1, c.2.2 + (r.2.2.val : ℤ) - 1)
      ∀ x : List Bool, acc (step^[p.eval x.length] (0, init x, 0)).1 = L x

/-- Every deterministic single-tape polynomial-time decider can be simulated in polynomial time by
a head-oblivious single-tape Turing machine whose head position at step `t` depends only on `t`
and the input length `|x|`. -/
def H2 : Prop :=
  ∀ L : List Bool → Bool,
    (∃ (s a : ℕ) (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
      (acc : Fin (s + 1) → Bool) (p : Polynomial ℕ),
      let init (x : List Bool) : ℤ → Fin (a + 3) := fun i =>
        match i with
        | Int.ofNat k => match x[k]? with | some false => 1 | some true => 2 | none => 0
        | Int.negSucc _ => 0
      let step (c : Fin (s + 1) × (ℤ → Fin (a + 3)) × ℤ) :=
        let r := δ c.1 (c.2.1 c.2.2)
        (r.1, Function.update c.2.1 c.2.2 r.2.1, c.2.2 + (r.2.2.val : ℤ) - 1)
      ∀ x : List Bool, acc (step^[p.eval x.length] (0, init x, 0)).1 = L x) →
    ∃ (s a : ℕ) (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
      (acc : Fin (s + 1) → Bool) (p : Polynomial ℕ),
      let init (x : List Bool) : ℤ → Fin (a + 3) := fun i =>
        match i with
        | Int.ofNat k => match x[k]? with | some false => 1 | some true => 2 | none => 0
        | Int.negSucc _ => 0
      let step (c : Fin (s + 1) × (ℤ → Fin (a + 3)) × ℤ) :=
        let r := δ c.1 (c.2.1 c.2.2)
        (r.1, Function.update c.2.1 c.2.2 r.2.1, c.2.2 + (r.2.2.val : ℤ) - 1)
      (∀ (t : ℕ) (x y : List Bool), x.length = y.length →
        (step^[t] (0, init x, 0)).2.2 = (step^[t] (0, init y, 0)).2.2) ∧
      ∀ x : List Bool, acc (step^[p.eval x.length] (0, init x, 0)).1 = L x

/-- Every head-oblivious single-tape polynomial-time decider has polynomial-size NAND circuits
(`P/poly`). -/
def H3 : Prop :=
  ∀ L : List Bool → Bool,
    (∃ (s a : ℕ) (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
      (acc : Fin (s + 1) → Bool) (p : Polynomial ℕ),
      let init (x : List Bool) : ℤ → Fin (a + 3) := fun i =>
        match i with
        | Int.ofNat k => match x[k]? with | some false => 1 | some true => 2 | none => 0
        | Int.negSucc _ => 0
      let step (c : Fin (s + 1) × (ℤ → Fin (a + 3)) × ℤ) :=
        let r := δ c.1 (c.2.1 c.2.2)
        (r.1, Function.update c.2.1 c.2.2 r.2.1, c.2.2 + (r.2.2.val : ℤ) - 1)
      (∀ (t : ℕ) (x y : List Bool), x.length = y.length →
        (step^[t] (0, init x, 0)).2.2 = (step^[t] (0, init y, 0)).2.2) ∧
      ∀ x : List Bool, acc (step^[p.eval x.length] (0, init x, 0)).1 = L x) →
    let run (g : List (ℕ × ℕ) × ℕ) (x : List Bool) : Bool :=
      let w := g.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])
        (false :: true :: x)
      w[g.2]?.getD false
    ∃ d : ℕ, ∀ n : ℕ, ∃ g : List (ℕ × ℕ) × ℕ,
      g.1.length ≤ n ^ d + d ∧ ∀ x : List Bool, x.length = n → run g x = L x

/-- `NP ⊄ P/poly`: some language in `NPClass` has no polynomial-size family of NAND circuits. -/
def H4 : Prop :=
  ∃ L : List Bool → Bool, L ∈ NPClass ∧
    ¬ (let run (g : List (ℕ × ℕ) × ℕ) (x : List Bool) : Bool :=
        let w := g.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])
          (false :: true :: x)
        w[g.2]?.getD false
      ∃ d : ℕ, ∀ n : ℕ, ∃ g : List (ℕ × ℕ) × ℕ,
        g.1.length ≤ n ^ d + d ∧ ∀ x : List Bool, x.length = n → run g x = L x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_p_vs_np.main := by
  rintro h1 h2 h3 ⟨L, hLNP, hLhard⟩ hEq
  exact hLhard (h3 L (h2 L (h1 L (hEq ▸ hLNP))))

end OMA.R_opg_p_vs_np_R11
