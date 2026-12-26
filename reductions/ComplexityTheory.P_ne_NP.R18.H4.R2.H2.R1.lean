import OMAReductions.R_ComplexityTheory_P_ne_NP_R18_H4_R2
import Mathlib

-- Credit: @Zauberio

/-!
# Krentel's Reduction (1988): `Circuit-SAT ∉ P` implies `Max-Circuit-Value ∉ FP`

This reduction formalizes Krentel's classical reduction from the canonical `NP`-complete decision
problem `Circuit-SAT` (deciding satisfiability of a 1-output unary-encoded NAND circuit) to the
`OptP` / `TFΣ₂` search optimization problem `Max-Circuit-Value`
(`OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2.H2`).

A `Circuit-SAT` instance `x : List Bool` encodes `(n, (gs, o))` in unary: input bit-length `n ≥ 1`,
gate count `g`, `g` pairs of NAND-gate input wire indices `gs`, and a single output wire index `o`.
The language `CSAT x` accepts iff `x` parses with `n ≥ 1` and there exists `y ∈ {0,1}^n` such that
evaluating `(gs, [o])` on `y` outputs `[true]`.

## Proof of `main`

Suppose `f : List Bool → List Bool` solves `Max-Circuit-Value` in polynomial time.
1. Define `repOut x`, which replicates the single output wire `o` into `n` identical output wires
   `List.replicate n o` (returning `[]` on malformed or `n = 0` inputs).
2. For any `n`-bit input `y`, the replicated circuit evaluates to `List.replicate n b` where
   `b = (gs.foldl step y)[o]?.getD false`. Its binary value `val` is `0` when `b = false` and
   strictly positive (`≥ 1`) when `b = true`.
3. Hence any global maximizer `w := f (repOut x)` of length `n` evaluates to `true` on wire `o`
   if and only if some `y ∈ {0,1}^n` satisfies the circuit, so `evalCSAT (x, f (repOut x)) = CSAT x`.
4. Applying `H1` (`repOut` composition) and `H2` (`evalCSAT` composition) places `CSAT ∈ P`,
   contradicting `H3` (`Circuit-SAT ∉ P`).

* `H1` (true, TM closure): composing a polynomial-time function `f` with `repOut` preserves
  `IsPolyTime`.
* `H2` (true, TM closure): composing a polynomial-time candidate generator `g` with the 1-output
  NAND-circuit evaluator `evalCSAT (x, g x)` preserves `IsPolyTime`.
* `H3` (open core, `Circuit-SAT ∉ P`): no polynomial-time algorithm decides satisfiability of
  1-output NAND circuits.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1

open ComplexityTheory

/-- Polynomial-time closure of the `Circuit-SAT → Max-Circuit-Value` output-replication map:
for every polynomial-time function `f`, composing `f` with `repOut` (replacing a 1-output NAND
circuit `(n, (gs, o))` with the `n`-output circuit `(n, (gs, replicate n o))`) preserves
`IsPolyTime`. -/
def H1 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
  let circ1 := fun (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (o, bs) ← unary bs; some ((gs, o), bs)
  let encUnary : ℕ → List Bool := fun k => List.replicate k true ++ [false]
  let encNats : List ℕ → List Bool := fun ns => ns.flatMap encUnary
  let encGates : List (ℕ × ℕ) → List Bool :=
    fun gs => gs.flatMap (fun p => encUnary p.1 ++ encUnary p.2)
  let repOut : List Bool → List Bool := fun x =>
    match do let (n, bs) ← unary x; let (c, _) ← circ1 bs; some (n, c) with
    | none => []
    | some (n, (gs, o)) =>
      if n = 0 then []
      else encUnary n ++ encUnary gs.length ++ encGates gs ++ encNats (List.replicate n o)
  ∀ f : List Bool → List Bool, IsPolyTime f → IsPolyTime (fun x => f (repOut x))

/-- Polynomial-time closure of 1-output NAND-circuit evaluation on a polynomial-time witness
generator `g`: parsing `x` as `(n, (gs, o))`, checking `n ≠ 0` and `(g x).length = n`, and
evaluating wire `o` of `gs` on input `g x` preserves `IsPolyTime`. -/
def H2 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
  let circ1 := fun (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (o, bs) ← unary bs; some ((gs, o), bs)
  let evalCSAT : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← unary xw.1; let (c, _) ← circ1 bs; some (n, c) with
    | none => false
    | some (n, (gs, o)) =>
      if n = 0 then false
      else
        decide (xw.2.length = n) &&
          (gs.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) xw.2)[o]?.getD false
  ∀ g : List Bool → List Bool, IsPolyTime g → IsPolyTime (fun x => evalCSAT (x, g x))

/-- `Circuit-SAT ∉ P`: the decision problem of satisfiability for 1-output unary-encoded NAND
circuits does not lie in `P`. -/
def H3 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
  let circ1 := fun (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (o, bs) ← unary bs; some ((gs, o), bs)
  ∀ L : DecisionProblem,
    (∀ x : List Bool, L x = true ↔
      match do let (n, bs) ← unary x; let (c, _) ← circ1 bs; some (n, c) with
      | none => False
      | some (n, (gs, o)) =>
        n ≠ 0 ∧ ∃ y : List Bool, y.length = n ∧
          (gs.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) y)[o]?.getD false = true) →
    L ∉ P

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2.H2 := by
  intro hRep hEval hCSAT
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let nats : ℕ → List Bool → Option (List ℕ × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (as, bs) ← prev bs; some (a :: as, bs))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
  let circ := fun (n : ℕ) (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (os, bs) ← nats n bs; some ((gs, os), bs)
  let circ1 := fun (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (o, bs) ← unary bs; some ((gs, o), bs)
  let eval := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
    let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
    c.2.map (fun i => ws[i]?.getD false)
  let val : List Bool → ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0
  let encUnary : ℕ → List Bool := fun k => List.replicate k true ++ [false]
  let encNats : List ℕ → List Bool := fun ns => ns.flatMap encUnary
  let encGates : List (ℕ × ℕ) → List Bool :=
    fun gs => gs.flatMap (fun p => encUnary p.1 ++ encUnary p.2)
  let repOut : List Bool → List Bool := fun x =>
    match do let (n, bs) ← unary x; let (c, _) ← circ1 bs; some (n, c) with
    | none => []
    | some (n, (gs, o)) =>
      if n = 0 then []
      else encUnary n ++ encUnary gs.length ++ encGates gs ++ encNats (List.replicate n o)
  let evalCSAT : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← unary xw.1; let (c, _) ← circ1 bs; some (n, c) with
    | none => false
    | some (n, (gs, o)) =>
      if n = 0 then false
      else
        decide (xw.2.length = n) &&
          (gs.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) xw.2)[o]?.getD false
  have hunary_enc : ∀ k rest, unary (encUnary k ++ rest) = some (k, rest) := by
    intro k; induction k with
    | zero => intro rest; rfl
    | succ k ih =>
      intro rest
      change (unary (encUnary k ++ rest)).map (fun p => (p.1 + 1, p.2)) = some (k + 1, rest)
      rw [ih rest]; rfl
  have hnats_enc : ∀ ns rest, nats ns.length (encNats ns ++ rest) = some (ns, rest) := by
    intro ns; induction ns with
    | nil => intro rest; rfl
    | cons a as ih =>
      intro rest
      have hflat : encNats (a :: as) ++ rest = encUnary a ++ (encNats as ++ rest) := by
        dsimp only [encNats]; rw [List.flatMap_cons, List.append_assoc]
      rw [hflat]
      change (do let (a', bs) ← unary (encUnary a ++ (encNats as ++ rest))
                 let (as', bs) ← nats as.length bs
                 some (a' :: as', bs)) = some (a :: as, rest)
      rw [hunary_enc]; simp only [Option.bind_eq_bind, Option.bind_some, ih rest]
  have hgates_enc : ∀ gs rest, gates gs.length (encGates gs ++ rest) = some (gs, rest) := by
    intro gs; induction gs with
    | nil => intro rest; rfl
    | cons p ps ih =>
      intro rest
      have hflat : encGates (p :: ps) ++ rest =
          encUnary p.1 ++ (encUnary p.2 ++ (encGates ps ++ rest)) := by
        dsimp only [encGates]; rw [List.flatMap_cons, List.append_assoc, List.append_assoc]
      rw [hflat]
      change (do let (a', bs) ← unary (encUnary p.1 ++ (encUnary p.2 ++ (encGates ps ++ rest)))
                 let (b', bs) ← unary bs
                 let (gs', bs) ← gates ps.length bs
                 some ((a', b') :: gs', bs)) = some (p :: ps, rest)
      rw [hunary_enc]; simp only [Option.bind_eq_bind, Option.bind_some]
      rw [hunary_enc]; simp only [Option.bind_some, ih rest]
  have hparse_rep : ∀ (n : ℕ) (gs : List (ℕ × ℕ)) (o : ℕ),
      (do let (m, bs) ← unary (encUnary n ++ encUnary gs.length ++ encGates gs ++ encNats (List.replicate n o))
          let (c, _) ← circ m bs
          some (m, c)) = some (n, (gs, List.replicate n o)) := by
    intro n gs o
    have hflat : encUnary n ++ encUnary gs.length ++ encGates gs ++ encNats (List.replicate n o) =
        encUnary n ++ (encUnary gs.length ++ (encGates gs ++ (encNats (List.replicate n o) ++ []))) := by
      simp only [List.append_assoc, List.append_nil]
    have hcirc_rep :
        circ n (encUnary gs.length ++ (encGates gs ++ (encNats (List.replicate n o) ++ []))) =
        some ((gs, List.replicate n o), []) := by
      change (do let (g, bs1) ← unary (encUnary gs.length ++ (encGates gs ++ (encNats (List.replicate n o) ++ [])))
                 let (gs1, bs2) ← gates g bs1
                 let (os1, bs3) ← nats n bs2
                 some ((gs1, os1), bs3)) = some ((gs, List.replicate n o), [])
      rw [hunary_enc]; simp only [Option.bind_eq_bind, Option.bind_some]
      rw [hgates_enc]; simp only [Option.bind_some]
      have hns := hnats_enc (List.replicate n o) []
      rw [List.length_replicate] at hns
      rw [hns]; rfl
    rw [hflat, hunary_enc]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hcirc_rep]; rfl
  have hval_false : ∀ n : ℕ, val (List.replicate n false) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, val, List.foldr_cons] at ih ⊢
      rw [ih]; rfl
  have hval_true_pos : ∀ n : ℕ, n ≠ 0 → 0 < val (List.replicate n true) := by
    intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      simp only [List.replicate_succ, val, List.foldr_cons, Bool.toNat_true]
      omega
  intro f hf
  by_contra hAll
  push Not at hAll
  have hAllOpt : ∀ z : List Bool,
      match do let (n, bs) ← unary z; let (c, _) ← circ n bs; some (n, c) with
      | none => f z = []
      | some (n, c) =>
        if n = 0 then f z = []
        else (f z).length = n ∧ ∀ y : List Bool, y.length = n → val (eval c y) ≤ val (eval c (f z)) := by
    intro z
    have hz := hAll z
    change ¬ (match do let (n, bs) ← unary z; let (c, _) ← circ n bs; some (n, c) with
      | none => f z ≠ []
      | some (n, c) =>
        if n = 0 then f z ≠ []
        else (f z).length ≠ n ∨ ∃ y : List Bool, y.length = n ∧ val (eval c (f z)) < val (eval c y)) at hz
    cases hp : (do let (n, bs) ← unary z; let (c, _) ← circ n bs; some (n, c)) with
    | none =>
      rw [hp] at hz; dsimp only at hz ⊢; exact Classical.not_not.mp hz
    | some nc =>
      rcases nc with ⟨n, c⟩
      rw [hp] at hz; dsimp only at hz ⊢
      by_cases hn0 : n = 0
      · rw [if_pos hn0] at hz ⊢; exact Classical.not_not.mp hz
      · rw [if_neg hn0] at hz ⊢
        push Not at hz
        rcases hz with ⟨hlen, hmax⟩
        refine ⟨hlen, fun y hy => hmax y hy⟩
  have hDecPoly : IsPolyTime (fun x => evalCSAT (x, f (repOut x))) :=
    hEval (fun x => f (repOut x)) (hRep f hf)
  refine hCSAT (fun x => evalCSAT (x, f (repOut x))) (fun x => ?_) hDecPoly
  change evalCSAT (x, f (repOut x)) = true ↔
      match do let (n, bs) ← unary x; let (c, _) ← circ1 bs; some (n, c) with
      | none => False
      | some (n, (gs, o)) =>
        n ≠ 0 ∧ ∃ y : List Bool, y.length = n ∧
          (gs.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) y)[o]?.getD false = true
  dsimp only [evalCSAT, repOut]
  cases hp : (do let (n, bs) ← unary x; let (c, _) ← circ1 bs; some (n, c)) with
  | none => simp
  | some nc =>
    rcases nc with ⟨n, gs, o⟩
    dsimp only
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ite_false]
      set z := encUnary n ++ encUnary gs.length ++ encGates gs ++ encNats (List.replicate n o)
      have hopt := hAllOpt z
      rw [hparse_rep n gs o] at hopt
      dsimp only at hopt
      rw [if_neg hn0] at hopt
      rcases hopt with ⟨hw_len, hw_max⟩
      rw [decide_eq_true hw_len, Bool.true_and]
      cases hwb : (gs.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) (f z))[o]?.getD false with
      | true =>
        simp only [true_iff]
        exact ⟨hn0, f z, hw_len, hwb⟩
      | false =>
        simp only [Bool.false_eq_true, false_iff, not_and, not_exists]
        intro _ y hy hyb
        have hle := hw_max y hy
        have heval_w : eval (gs, List.replicate n o) (f z) = List.replicate n false := by
          dsimp only [eval]; rw [List.map_replicate, hwb]
        have heval_y : eval (gs, List.replicate n o) y = List.replicate n true := by
          dsimp only [eval]; rw [List.map_replicate, hyb]
        rw [heval_w, heval_y, hval_false] at hle
        have hpos := hval_true_pos n hn0
        omega

end OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1
