import OMAReductions.R_ComplexityTheory_P_ne_NP_R17

-- Credit: @Zauberio

/-!
# Krajíček–Pudlák `CON` for 3-UNSAT implies Pudlák's disjunction (`R17.H1`)

This reduction instantiates the fifth disjunct of `OMA.R_ComplexityTheory_P_ne_NP_R17.H1` with
the canonical `coNP`-complete language `3-UNSAT` of syntactically valid unsatisfiable 3-CNF
formulas (using unary clause count and unary variable indices):

* A literal `(sign, var)` is encoded as `sign :: 1^var ++ [false]`, where `sign = true` denotes
  the positive literal `x_var` and `sign = false` denotes `¬x_var`.
* A 3-CNF formula with `m` clauses is encoded as `1^m ++ [false] ++ c₁ ++ ⋯ ++ c_m`, where each
  clause `c_i` consists of three encoded literals and no trailing bits remain.
* The single-pass verifier `ver (u, a)` returns `true` if `u` is malformed (not a valid 3-CNF)
  or if the truth assignment `a` satisfies every clause of `u`; it returns `false` iff `u` is
  a valid 3-CNF falsified by `a`.
* Therefore `unsat3 u := decide (∀ a, ver (u, a) = false)` is the exact language of syntactically
  valid unsatisfiable 3-CNF formulas.

## Proof of `main`

1. **Nonemptiness**: the 2-clause contradictory 3-CNF `(x₀ ∨ x₀ ∨ x₀) ∧ (¬x₀ ∨ ¬x₀ ∨ ¬x₀)` is
   valid and falsified by every truth assignment `a`, so `unsat3 u₀ = true`.
2. **`3-UNSAT ∈ coNP`**: every variable index `v` parsed from `u` satisfies `v < u.length`, so
   `ver (u, a) = ver (u, a.take u.length)`. Hence `(!unsat3) u = true ↔ ∃ a, |a| ≤ |u| ∧ ver (u, a) = true`.
   Combined with `H1` (`IsPolyTime ver`), this places `!unsat3 ∈ NP`.
3. Combining (1), (2), and `H2` (`3-UNSAT` has no p-optimal proof system) directly yields the
   fifth disjunct of `OMA.R_ComplexityTheory_P_ne_NP_R17.H1`.

* `H1` (true, TM verifier): the single-pass 3-CNF complement verifier `ver` is polynomial-time.
* `H2` (open core): `3-UNSAT` has no p-optimal propositional proof system (Krajíček–Pudlák `CON`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1

open ComplexityTheory

/-- The single-pass complement verifier for valid 3-CNF formulas (returning `true` on malformed
formulas or satisfying truth assignments, and `false` on valid 3-CNFs falsified by the assignment)
is computable in polynomial time. -/
def H1 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
    match bs with
    | [] => none
    | s :: r => (unary r).map (fun p => ((s, p.1), p.2))
  let clauses : List Bool → ℕ → List Bool → Bool → Bool := fun a =>
    Nat.rec (fun bs acc => if bs.isEmpty then acc else true)
      (fun _ ih bs acc =>
        match lit bs with
        | none => true
        | some (l1, r1) =>
          match lit r1 with
          | none => true
          | some (l2, r2) =>
            match lit r2 with
            | none => true
            | some (l3, r3) =>
              let ok := (a[l1.2]?.getD false == l1.1) ||
                        (a[l2.2]?.getD false == l2.1) ||
                        (a[l3.2]?.getD false == l3.1)
              ih r3 (acc && ok))
  IsPolyTime (fun ua : List Bool × List Bool =>
    match unary ua.1 with
    | none => true
    | some (m, r) => clauses ua.2 m r true)

/-- Krajíček–Pudlák `CON` for `3-UNSAT`: the language of syntactically valid unsatisfiable 3-CNF
formulas has no p-optimal proof system. -/
def H2 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
    match bs with
    | [] => none
    | s :: r => (unary r).map (fun p => ((s, p.1), p.2))
  let clauses : List Bool → ℕ → List Bool → Bool → Bool := fun a =>
    Nat.rec (fun bs acc => if bs.isEmpty then acc else true)
      (fun _ ih bs acc =>
        match lit bs with
        | none => true
        | some (l1, r1) =>
          match lit r1 with
          | none => true
          | some (l2, r2) =>
            match lit r2 with
            | none => true
            | some (l3, r3) =>
              let ok := (a[l1.2]?.getD false == l1.1) ||
                        (a[l2.2]?.getD false == l2.1) ||
                        (a[l3.2]?.getD false == l3.1)
              ih r3 (acc && ok))
  let ver : List Bool × List Bool → Bool := fun ua =>
    match unary ua.1 with
    | none => true
    | some (m, r) => clauses ua.2 m r true
  let unsat3 : DecisionProblem := fun u =>
    @decide (∀ a : List Bool, ver (u, a) = false) (Classical.propDecidable _)
  let sys := fun Q : List Bool → List Bool =>
    IsPolyTime Q ∧ ∀ y, unsat3 y = true ↔ ∃ π, Q π = y
  ¬ ∃ Q, sys Q ∧ ∀ Q', sys Q' →
    ∃ t : List Bool → List Bool, IsPolyTime t ∧ ∀ π, Q (t π) = Q' π

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R17.H1 := by
  intro hVer hNoOpt
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
    match bs with
    | [] => none
    | s :: r => (unary r).map (fun p => ((s, p.1), p.2))
  let clauses : List Bool → ℕ → List Bool → Bool → Bool := fun a =>
    Nat.rec (fun bs acc => if bs.isEmpty then acc else true)
      (fun _ ih bs acc =>
        match lit bs with
        | none => true
        | some (l1, r1) =>
          match lit r1 with
          | none => true
          | some (l2, r2) =>
            match lit r2 with
            | none => true
            | some (l3, r3) =>
              let ok := (a[l1.2]?.getD false == l1.1) ||
                        (a[l2.2]?.getD false == l2.1) ||
                        (a[l3.2]?.getD false == l3.1)
              ih r3 (acc && ok))
  let ver : List Bool × List Bool → Bool := fun ua =>
    match unary ua.1 with
    | none => true
    | some (m, r) => clauses ua.2 m r true
  let unsat3 : DecisionProblem := fun u =>
    @decide (∀ a : List Bool, ver (u, a) = false) (Classical.propDecidable _)
  have hunary_len : ∀ (bs : List Bool) (v : ℕ) (rest : List Bool),
      unary bs = some (v, rest) → v + 1 + rest.length = bs.length := by
    intro bs
    induction bs with
    | nil => intro v rest h; simp [unary] at h
    | cons b r ih =>
      intro v rest h
      cases b with
      | false =>
        simp [unary] at h
        rcases h with ⟨rfl, rfl⟩
        simp; omega
      | true =>
        change (unary r).map (fun p => (p.1 + 1, p.2)) = some (v, rest) at h
        cases hr : unary r with
        | none => rw [hr] at h; cases h
        | some p =>
          rw [hr] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have := ih p.1 p.2 hr
          simp; omega
  have hlit_len : ∀ (bs : List Bool) (s : Bool) (v : ℕ) (rest : List Bool),
      lit bs = some ((s, v), rest) → v + 2 + rest.length = bs.length := by
    intro bs s v rest h
    cases bs with
    | nil => simp [lit] at h
    | cons b r =>
      dsimp only [lit] at h
      cases hr : unary r with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
        have := hunary_len r p.1 p.2 hr
        simp; omega
  have hclauses_take : ∀ (m : ℕ) (a bs : List Bool) (acc : Bool) (n : ℕ),
      bs.length ≤ n → clauses a m bs acc = clauses (a.take n) m bs acc := by
    intro m
    induction m with
    | zero => intro a bs acc n _; rfl
    | succ m ih =>
      intro a bs acc n hlen
      change (match lit bs with
        | none => true
        | some (l1, r1) =>
          match lit r1 with
          | none => true
          | some (l2, r2) =>
            match lit r2 with
            | none => true
            | some (l3, r3) =>
              let ok := (a[l1.2]?.getD false == l1.1) ||
                        (a[l2.2]?.getD false == l2.1) ||
                        (a[l3.2]?.getD false == l3.1)
              clauses a m r3 (acc && ok)) =
        (match lit bs with
        | none => true
        | some (l1, r1) =>
          match lit r1 with
          | none => true
          | some (l2, r2) =>
            match lit r2 with
            | none => true
            | some (l3, r3) =>
              let ok := ((a.take n)[l1.2]?.getD false == l1.1) ||
                        ((a.take n)[l2.2]?.getD false == l2.1) ||
                        ((a.take n)[l3.2]?.getD false == l3.1)
              clauses (a.take n) m r3 (acc && ok))
      cases h1 : lit bs with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨⟨s1, v1⟩, r1⟩
        have hl1 := hlit_len bs s1 v1 r1 h1
        dsimp only
        cases h2 : lit r1 with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨⟨s2, v2⟩, r2⟩
          have hl2 := hlit_len r1 s2 v2 r2 h2
          dsimp only
          cases h3 : lit r2 with
          | none => rfl
          | some p3 =>
            rcases p3 with ⟨⟨s3, v3⟩, r3⟩
            have hl3 := hlit_len r2 s3 v3 r3 h3
            dsimp only
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
              List.getElem?_take_of_lt (by omega)]
            exact ih a r3 _ n (by omega)
  have hver_take : ∀ u a : List Bool, ver (u, a) = ver (u, a.take u.length) := by
    intro u a
    dsimp only [ver]
    cases hu : unary u with
    | none => rfl
    | some p =>
      have hl := hunary_len u p.1 p.2 hu
      exact hclauses_take p.1 a p.2 true u.length (by omega)
  have hCoNP : (fun u => !unsat3 u) ∈ NP := by
    refine ⟨Polynomial.X, ver, hVer, fun u => ?_⟩
    simp only [unsat3, Bool.not_eq_true', decide_eq_false_iff_not, not_forall,
      Bool.not_eq_false, Polynomial.eval_X]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a.take u.length, List.length_take_le u.length a, ?_⟩
      rw [← hver_take u a]
      exact ha
    · rintro ⟨a, _, ha⟩
      exact ⟨a, ha⟩
  have hNonempty : ∃ u : List Bool, unsat3 u = true := by
    refine ⟨[true, true, false, true, false, true, false, true, false,
      false, false, false, false, false, false], ?_⟩
    simp only [unsat3, decide_eq_true_eq]
    intro a
    cases a with
    | nil => rfl
    | cons b _ => cases b <;> rfl
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨unsat3, Or.inr hCoNP, hNonempty, hNoOpt⟩)))

end OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1
