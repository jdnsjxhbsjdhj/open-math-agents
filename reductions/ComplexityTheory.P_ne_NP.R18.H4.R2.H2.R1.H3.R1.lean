import OMAReductions.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1
import Mathlib

-- Credit: @Zauberio

/-!
# Karp's Reduction (1972): `3-SAT ∉ P` implies `Circuit-SAT ∉ P`

This reduction formalizes the classical Karp polynomial-time many-one reduction from `3-SAT`
(satisfiability of unary-encoded 3-CNF formulas) to `Circuit-SAT` (satisfiability of 1-output
unary-encoded NAND circuits, `OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1.H3`).

A `3-SAT` instance `x : List Bool` encodes `(n, cs)` in unary:
- `n` (number of Boolean variables, `n ≥ 1`), encoded in unary (`true^n ++ [false]`),
- `m = cs.length` (number of 3-clauses), encoded in unary,
- `m` clauses `(l₁, l₂, l₃)`, where each literal `l = (sign, var)` is encoded as
  `sign :: (true^var ++ [false])` with `var < n`.

## Construction (`cnfToCircuit`)

Given a valid `3-SAT` instance `(n, cs)` with `n ≥ 1` and every variable index `< n`:
1. Emit `n` negation gates `notGates n = [(0, 0), (1, 1), ..., (n - 1, n - 1)]`, placing
   `!y[v]` on wire `n + v` for every `v < n`. Thus for any literal `l = (s, v)`, wire
   `negWire n l := if s then n + v else v` carries `!(y[v] == s)`.
2. Emit 1 constant-`true` gate `(0, n)` on wire `2 * n` (`!(y[0] && !y[0]) = true`), serving as
   the initial clause-conjunction accumulator.
3. For each clause `(l₁, l₂, l₃)` with current accumulator wire `a`, emit 5 NAND gates:
   - `a + 1`: `NAND(negWire n l₁, negWire n l₂) = l₁ ∨ l₂`,
   - `a + 2`: `NAND(a + 1, a + 1) = ¬(l₁ ∨ l₂)`,
   - `a + 3`: `NAND(a + 2, negWire n l₃) = (l₁ ∨ l₂) ∨ l₃`,
   - `a + 4`: `NAND(a, a + 3) = ¬(acc ∧ clause)`,
   - `a + 5`: `NAND(a + 4, a + 4) = acc ∧ clause`,
   and advance `a` to `a + 5`.
4. Output wire `o = 2 * n + 5 * cs.length` carries the conjunction of all clauses. Malformed
   instances (or `n = 0` or out-of-range variable indices) map to `[]`.

## Subgoals

* `H1` (true, TM construction): `cnfToCircuit` is computable in polynomial time (`IsPolyTime`).
* `H2` (true, TM closure): `IsPolyTime` is closed under precomposition (`IsPolyTime f →
  IsPolyTime L → IsPolyTime (fun x => L (f x))`).
* `H3` (open core, `3-SAT ∉ P`): no polynomial-time algorithm decides unary-encoded `3-SAT`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1

open ComplexityTheory

/-- The `3-SAT → Circuit-SAT` compiler `cnfToCircuit` runs in polynomial time. -/
def H1 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
    match bs with
    | [] => none
    | s :: r => (unary r).map (fun p => ((s, p.1), p.2))
  let clauses : ℕ → List Bool → Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do
        let (l1, bs) ← lit bs; let (l2, bs) ← lit bs; let (l3, bs) ← lit bs
        let (cs, bs) ← prev bs; some ((l1, l2, l3) :: cs, bs))
  let encUnary : ℕ → List Bool := fun k => List.replicate k true ++ [false]
  let encGates : List (ℕ × ℕ) → List Bool :=
    fun gs => gs.flatMap (fun p => encUnary p.1 ++ encUnary p.2)
  let negWire : ℕ → Bool × ℕ → ℕ := fun n l => if l.1 then n + l.2 else l.2
  let notGates : ℕ → List (ℕ × ℕ) := fun n => (List.range n).map (fun i => (i, i))
  let clauseGates : ℕ → List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) → ℕ → List (ℕ × ℕ) :=
    fun n cs =>
      List.rec (fun _ => [])
        (fun c _ ih a =>
          (negWire n c.1, negWire n c.2.1) ::
          (a + 1, a + 1) ::
          (a + 2, negWire n c.2.2) ::
          (a, a + 3) ::
          (a + 4, a + 4) ::
          ih (a + 5)) cs
  let cnfToCircuit : List Bool → List Bool := fun x =>
    match do let (n, bs) ← unary x; let (m, bs) ← unary bs; let (cs, _) ← clauses m bs; some (n, cs) with
    | none => []
    | some (n, cs) =>
      if n = 0 then []
      else if cs.all (fun c => decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n)) then
        let gs := notGates n ++ [(0, n)] ++ clauseGates n cs (2 * n)
        encUnary n ++ encUnary gs.length ++ encGates gs ++ encUnary (2 * n + 5 * cs.length)
      else []
  IsPolyTime cnfToCircuit

/-- Polynomial-time decidability is closed under polynomial-time many-one precomposition. -/
def H2 : Prop :=
  ∀ (f : List Bool → List Bool) (L : DecisionProblem),
    IsPolyTime f → IsPolyTime L → IsPolyTime (fun x => L (f x))

/-- `3-SAT ∉ P`: satisfiability of unary-encoded 3-CNF formulas does not lie in `P`. -/
def H3 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
    match bs with
    | [] => none
    | s :: r => (unary r).map (fun p => ((s, p.1), p.2))
  let clauses : ℕ → List Bool → Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do
        let (l1, bs) ← lit bs; let (l2, bs) ← lit bs; let (l3, bs) ← lit bs
        let (cs, bs) ← prev bs; some ((l1, l2, l3) :: cs, bs))
  ∀ L : DecisionProblem,
    (∀ x : List Bool, L x = true ↔
      match do let (n, bs) ← unary x; let (m, bs) ← unary bs; let (cs, _) ← clauses m bs; some (n, cs) with
      | none => False
      | some (n, cs) =>
        n ≠ 0 ∧
        (∀ c ∈ cs, c.1.2 < n ∧ c.2.1.2 < n ∧ c.2.2.2 < n) ∧
        ∃ y : List Bool, y.length = n ∧
          ∀ c ∈ cs,
            ((y[c.1.2]?.getD false == c.1.1) ||
             (y[c.2.1.2]?.getD false == c.2.1.1) ||
             (y[c.2.2.2]?.getD false == c.2.2.1)) = true) →
    L ∉ P

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1.H3 := by
  intro hCompile hComp h3SAT L hL hLP
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
  let circ1 := fun (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (o, bs) ← unary bs; some ((gs, o), bs)
  let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
    match bs with
    | [] => none
    | s :: r => (unary r).map (fun p => ((s, p.1), p.2))
  let clauses : ℕ → List Bool → Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do
        let (l1, bs) ← lit bs; let (l2, bs) ← lit bs; let (l3, bs) ← lit bs
        let (cs, bs) ← prev bs; some ((l1, l2, l3) :: cs, bs))
  let encUnary : ℕ → List Bool := fun k => List.replicate k true ++ [false]
  let encGates : List (ℕ × ℕ) → List Bool :=
    fun gs => gs.flatMap (fun p => encUnary p.1 ++ encUnary p.2)
  let negWire : ℕ → Bool × ℕ → ℕ := fun n l => if l.1 then n + l.2 else l.2
  let notGates : ℕ → List (ℕ × ℕ) := fun n => (List.range n).map (fun i => (i, i))
  let clauseGates : ℕ → List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) → ℕ → List (ℕ × ℕ) :=
    fun n cs =>
      List.rec (fun _ => [])
        (fun c _ ih a =>
          (negWire n c.1, negWire n c.2.1) ::
          (a + 1, a + 1) ::
          (a + 2, negWire n c.2.2) ::
          (a, a + 3) ::
          (a + 4, a + 4) ::
          ih (a + 5)) cs
  let cnfToCircuit : List Bool → List Bool := fun x =>
    match do let (n, bs) ← unary x; let (m, bs) ← unary bs; let (cs, _) ← clauses m bs; some (n, cs) with
    | none => []
    | some (n, cs) =>
      if n = 0 then []
      else if cs.all (fun c => decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n)) then
        let gs := notGates n ++ [(0, n)] ++ clauseGates n cs (2 * n)
        encUnary n ++ encUnary gs.length ++ encGates gs ++ encUnary (2 * n + 5 * cs.length)
      else []
  let step : List Bool → ℕ × ℕ → List Bool :=
    fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]
  have hunary_enc : ∀ k rest, unary (encUnary k ++ rest) = some (k, rest) := by
    intro k; induction k with
    | zero => intro rest; rfl
    | succ k ih =>
      intro rest
      change (unary (encUnary k ++ rest)).map (fun p => (p.1 + 1, p.2)) = some (k + 1, rest)
      rw [ih rest]; rfl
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
  have hparse_circ : ∀ (n : ℕ) (gs : List (ℕ × ℕ)) (o : ℕ),
      (do let (m, bs) ← unary (encUnary n ++ encUnary gs.length ++ encGates gs ++ encUnary o)
          let (c, _) ← circ1 bs
          some (m, c)) = some (n, (gs, o)) := by
    intro n gs o
    have hflat : encUnary n ++ encUnary gs.length ++ encGates gs ++ encUnary o =
        encUnary n ++ (encUnary gs.length ++ (encGates gs ++ (encUnary o ++ []))) := by
      simp only [List.append_assoc, List.append_nil]
    have hcirc : circ1 (encUnary gs.length ++ (encGates gs ++ (encUnary o ++ []))) =
        some ((gs, o), []) := by
      change (do let (g, bs1) ← unary (encUnary gs.length ++ (encGates gs ++ (encUnary o ++ [])))
                 let (gs1, bs2) ← gates g bs1
                 let (o1, bs3) ← unary bs2
                 some ((gs1, o1), bs3)) = some ((gs, o), [])
      rw [hunary_enc]; simp only [Option.bind_eq_bind, Option.bind_some]
      rw [hgates_enc]; simp only [Option.bind_some]
      rw [hunary_enc]; rfl
    rw [hflat, hunary_enc]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hcirc]; rfl
  have hnot_eval : ∀ (y : List Bool) (k : ℕ), k ≤ y.length →
      ((List.range k).map (fun i => (i, i))).foldl step y =
        y ++ (List.range k).map (fun i => !(y[i]?.getD false)) := by
    intro y k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        ih (Nat.le_of_succ_le hk), List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      have hidx : (y ++ (List.range k).map (fun i => !(y[i]?.getD false)))[k]? = y[k]? := by
        rw [List.getElem?_append_left (by omega)]
      rw [hidx, Bool.and_self, List.map_append, List.map_singleton, List.append_assoc]
  have hstep_get_lt : ∀ (w : List Bool) (p : ℕ × ℕ) (i : ℕ), i < w.length →
      (step w p)[i]? = w[i]? := by
    intro w p i hi
    dsimp only [step]
    exact List.getElem?_append_left hi
  have hstep_get_end : ∀ (w : List Bool) (p : ℕ × ℕ),
      (step w p)[w.length]? = some (!(w[p.1]?.getD false && w[p.2]?.getD false)) := by
    intro w p
    dsimp only [step]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have hnegWire_eval : ∀ (y : List Bool) (w : List Bool) (l : Bool × ℕ),
      l.2 < y.length →
      (∀ i < 2 * y.length, w[i]? = (y ++ (List.range y.length).map (fun j => !(y[j]?.getD false)))[i]?) →
      w[negWire y.length l]?.getD false = !(y[l.2]?.getD false == l.1) := by
    intro y w l hl hpre
    rcases l with ⟨s, v⟩
    dsimp only [negWire] at hl ⊢
    cases s with
    | false =>
      rw [if_neg Bool.false_ne_true]
      have h1 : w[v]? = (y ++ (List.range y.length).map (fun j => !(y[j]?.getD false)))[v]? :=
        hpre v (by omega)
      rw [h1, List.getElem?_append_left hl]
      cases y[v]?.getD false <;> rfl
    | true =>
      rw [if_pos rfl]
      have h1 : w[y.length + v]? = (y ++ (List.range y.length).map (fun j => !(y[j]?.getD false)))[y.length + v]? :=
        hpre (y.length + v) (by omega)
      rw [h1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_range hl]
      simp only [Option.map_some, Option.getD_some]
      cases y[v]?.getD false <;> rfl
  have hclauses_eval : ∀ (y : List Bool) (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))
      (a : ℕ) (w : List Bool) (accVal : Bool),
      2 * y.length ≤ w.length →
      w.length = a + 1 →
      w[a]?.getD false = accVal →
      (∀ i < 2 * y.length, w[i]? = (y ++ (List.range y.length).map (fun j => !(y[j]?.getD false)))[i]?) →
      (∀ c ∈ cs, c.1.2 < y.length ∧ c.2.1.2 < y.length ∧ c.2.2.2 < y.length) →
      ((clauseGates y.length cs a).foldl step w)[a + 5 * cs.length]?.getD false =
        (accVal && cs.all (fun c =>
          (y[c.1.2]?.getD false == c.1.1) ||
          (y[c.2.1.2]?.getD false == c.2.1.1) ||
          (y[c.2.2.2]?.getD false == c.2.2.1))) := by
    intro y cs
    induction cs with
    | nil =>
      intro a w accVal _ _ hwa _ _
      simp [clauseGates, hwa]
    | cons c cs ih =>
      intro a w accVal h2len hlen hwa hpre hbounds
      have hc := hbounds c (List.mem_cons_self ..)
      have hcs := fun c' hc' => hbounds c' (List.mem_cons_of_mem c hc')
      change ((clauseGates y.length cs (a + 5)).foldl step
        (step (step (step (step (step w (negWire y.length c.1, negWire y.length c.2.1))
          (a + 1, a + 1))
          (a + 2, negWire y.length c.2.2))
          (a, a + 3))
          (a + 4, a + 4)))[a + 5 * (cs.length + 1)]?.getD false = _
      set w1 := step w (negWire y.length c.1, negWire y.length c.2.1)
      set w2 := step w1 (a + 1, a + 1)
      set w3 := step w2 (a + 2, negWire y.length c.2.2)
      set w4 := step w3 (a, a + 3)
      set w5 := step w4 (a + 4, a + 4)
      have hw1_len : w1.length = a + 2 := by simp [w1, step, hlen]
      have hw2_len : w2.length = a + 3 := by simp [w2, step, hw1_len]
      have hw3_len : w3.length = a + 4 := by simp [w3, step, hw2_len]
      have hw4_len : w4.length = a + 5 := by simp [w4, step, hw3_len]
      have hw5_len : w5.length = (a + 5) + 1 := by simp [w5, step, hw4_len]
      have hpre1 : ∀ i < 2 * y.length, w1[i]? = (y ++ (List.range y.length).map (fun j => !(y[j]?.getD false)))[i]? := by
        intro i hi; rw [hstep_get_lt w _ i (by omega), hpre i hi]
      have hpre2 : ∀ i < 2 * y.length, w2[i]? = (y ++ (List.range y.length).map (fun j => !(y[j]?.getD false)))[i]? := by
        intro i hi; rw [hstep_get_lt w1 _ i (by omega), hpre1 i hi]
      have hpre3 : ∀ i < 2 * y.length, w3[i]? = (y ++ (List.range y.length).map (fun j => !(y[j]?.getD false)))[i]? := by
        intro i hi; rw [hstep_get_lt w2 _ i (by omega), hpre2 i hi]
      have hpre4 : ∀ i < 2 * y.length, w4[i]? = (y ++ (List.range y.length).map (fun j => !(y[j]?.getD false)))[i]? := by
        intro i hi; rw [hstep_get_lt w3 _ i (by omega), hpre3 i hi]
      have hpre5 : ∀ i < 2 * y.length, w5[i]? = (y ++ (List.range y.length).map (fun j => !(y[j]?.getD false)))[i]? := by
        intro i hi; rw [hstep_get_lt w4 _ i (by omega), hpre4 i hi]
      set b1 := (y[c.1.2]?.getD false == c.1.1)
      set b2 := (y[c.2.1.2]?.getD false == c.2.1.1)
      set b3 := (y[c.2.2.2]?.getD false == c.2.2.1)
      have hv1 : w1[a + 1]?.getD false = (b1 || b2) := by
        have hg := hstep_get_end w (negWire y.length c.1, negWire y.length c.2.1)
        rw [hlen] at hg
        rw [hg, Option.getD_some, hnegWire_eval y w c.1 hc.1 hpre, hnegWire_eval y w c.2.1 hc.2.1 hpre]
        simp only [Bool.not_and, Bool.not_not, b1, b2]
      have hv2 : w2[a + 2]?.getD false = !(b1 || b2) := by
        have hg := hstep_get_end w1 (a + 1, a + 1)
        rw [hw1_len] at hg
        rw [hg, Option.getD_some, hv1, Bool.and_self]
      have hv3 : w3[a + 3]?.getD false = ((b1 || b2) || b3) := by
        have hg := hstep_get_end w2 (a + 2, negWire y.length c.2.2)
        rw [hw2_len] at hg
        rw [hg, Option.getD_some, hv2, hnegWire_eval y w2 c.2.2 hc.2.2 hpre2]
        simp only [Bool.not_and, Bool.not_not, b1, b2, b3]
      have hw3_a : w3[a]?.getD false = accVal := by
        rw [hstep_get_lt w2 _ a (by omega), hstep_get_lt w1 _ a (by omega),
          hstep_get_lt w _ a (by omega), hwa]
      have hv4 : w4[a + 4]?.getD false = !(accVal && ((b1 || b2) || b3)) := by
        have hg := hstep_get_end w3 (a, a + 3)
        rw [hw3_len] at hg
        rw [hg, Option.getD_some, hw3_a, hv3]
      have hv5 : w5[a + 5]?.getD false = (accVal && ((b1 || b2) || b3)) := by
        have hg := hstep_get_end w4 (a + 4, a + 4)
        rw [hw4_len] at hg
        rw [hg, Option.getD_some, hv4, Bool.and_self, Bool.not_not]
      have hidx_eq : a + 5 * (cs.length + 1) = (a + 5) + 5 * cs.length := by omega
      rw [hidx_eq, ih (a + 5) w5 (accVal && ((b1 || b2) || b3)) (by omega) hw5_len hv5 hpre5 hcs]
      simp only [List.all_cons, Bool.and_assoc, b1, b2, b3]
  have hDecPoly : IsPolyTime (fun x => L (cnfToCircuit x)) := hComp cnfToCircuit L hCompile hLP
  refine h3SAT (fun x => L (cnfToCircuit x)) (fun x => ?_) hDecPoly
  rw [hL (cnfToCircuit x)]
  dsimp only [cnfToCircuit]
  cases hp : (do let (n, bs) ← unary x; let (m, bs) ← unary bs; let (cs, _) ← clauses m bs; some (n, cs)) with
  | none =>
    exact Iff.rfl
  | some ncs =>
    rcases ncs with ⟨n, cs⟩
    dsimp only
    by_cases hn0 : n = 0
    · simp only [hn0, ite_true, ne_eq, not_true_eq_false, false_and]
      exact Iff.rfl
    · simp only [hn0, ite_false]
      by_cases hvalid : cs.all (fun c => decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n)) = true
      · rw [if_pos hvalid]
        have hbounds : ∀ c ∈ cs, c.1.2 < n ∧ c.2.1.2 < n ∧ c.2.2.2 < n := by
          intro c hc
          have h1 := List.all_eq_true.mp hvalid c hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          exact ⟨h1.1.1, h1.1.2, h1.2⟩
        set gs := notGates n ++ [(0, n)] ++ clauseGates n cs (2 * n)
        set o := 2 * n + 5 * cs.length
        rw [hparse_circ n gs o]
        dsimp only
        constructor
        · rintro ⟨_, y, hy, heval⟩
          refine ⟨hn0, hbounds, y, hy, ?_⟩
          have hgs : gs.foldl step y =
              (clauseGates n cs (2 * n)).foldl step (step ((notGates n).foldl step y) (0, n)) := by
            simp only [gs, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hgs] at heval
          have hnot : (notGates n).foldl step y =
              y ++ (List.range y.length).map (fun i => !(y[i]?.getD false)) := by
            subst hy; exact hnot_eval y y.length le_rfl
          set w1 := (notGates n).foldl step y
          set w2 := step w1 (0, n)
          have hw1_len : w1.length = 2 * y.length := by simp [w1, hnot]; omega
          have hw2_len : w2.length = 2 * n + 1 := by simp [w2, step, hw1_len, hy]
          have hpre2 : ∀ i < 2 * y.length, w2[i]? = (y ++ (List.range y.length).map (fun j => !(y[j]?.getD false)))[i]? := by
            intro i hi; rw [hstep_get_lt w1 _ i (by omega), hnot]
          have hw2_2n : w2[2 * n]?.getD false = true := by
            have hg := hstep_get_end w1 (0, n)
            have h2n : w1.length = 2 * n := by omega
            rw [h2n] at hg
            rw [hg, Option.getD_some]
            have h0 : w1[0]?.getD false = y[0]?.getD false := by
              rw [hnot, List.getElem?_append_left (by omega)]
            have hn' : w1[n]?.getD false = !(y[0]?.getD false) := by
              have hny : n = y.length := hy.symm
              rw [hnot, hny, List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_map, List.getElem?_range (by omega)]
              simp only [Option.map_some, Option.getD_some]
            rw [h0, hn']
            cases y[0]?.getD false <;> rfl
          have hce := hclauses_eval y cs (2 * n) w2 true (by omega) hw2_len hw2_2n hpre2
            (by simpa [hy] using hbounds)
          rw [hy] at hce
          simp only [o, Bool.true_and] at heval hce
          rw [hce] at heval
          exact fun c hc => List.all_eq_true.mp heval c hc
        · rintro ⟨_, _, y, hy, hsat⟩
          refine ⟨hn0, y, hy, ?_⟩
          have hgs : gs.foldl step y =
              (clauseGates n cs (2 * n)).foldl step (step ((notGates n).foldl step y) (0, n)) := by
            simp only [gs, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hgs]
          have hnot : (notGates n).foldl step y =
              y ++ (List.range y.length).map (fun i => !(y[i]?.getD false)) := by
            subst hy; exact hnot_eval y y.length le_rfl
          set w1 := (notGates n).foldl step y
          set w2 := step w1 (0, n)
          have hw1_len : w1.length = 2 * y.length := by simp [w1, hnot]; omega
          have hw2_len : w2.length = 2 * n + 1 := by simp [w2, step, hw1_len, hy]
          have hpre2 : ∀ i < 2 * y.length, w2[i]? = (y ++ (List.range y.length).map (fun j => !(y[j]?.getD false)))[i]? := by
            intro i hi; rw [hstep_get_lt w1 _ i (by omega), hnot]
          have hw2_2n : w2[2 * n]?.getD false = true := by
            have hg := hstep_get_end w1 (0, n)
            have h2n : w1.length = 2 * n := by omega
            rw [h2n] at hg
            rw [hg, Option.getD_some]
            have h0 : w1[0]?.getD false = y[0]?.getD false := by
              rw [hnot, List.getElem?_append_left (by omega)]
            have hn' : w1[n]?.getD false = !(y[0]?.getD false) := by
              have hny : n = y.length := hy.symm
              rw [hnot, hny, List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_map, List.getElem?_range (by omega)]
              simp only [Option.map_some, Option.getD_some]
            rw [h0, hn']
            cases y[0]?.getD false <;> rfl
          have hce := hclauses_eval y cs (2 * n) w2 true (by omega) hw2_len hw2_2n hpre2
            (by simpa [hy] using hbounds)
          rw [hy] at hce
          simp only [o, Bool.true_and] at hce ⊢
          rw [hce]
          exact List.all_eq_true.mpr hsat
      · rw [if_neg hvalid]
        constructor
        · intro h; exact False.elim h
        · rintro ⟨_, hbounds, _⟩
          exfalso
          apply hvalid
          apply List.all_eq_true.mpr
          intro c hc
          rcases hbounds c hc with ⟨h1, h2, h3⟩
          simp [h1, h2, h3]

end OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1
