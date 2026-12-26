import OMAReductions.R_ComplexityTheory_P_ne_NP_R17_H1_R1

-- Credit: @Zauberio

/-!
# Krajíček–Pudlák `OPT` implies `P-OPT` (`CON`) for `3-UNSAT` (`R17.H1.R1.H2`)

In propositional proof complexity (Cook–Reckhow 1979; Krajíček–Pudlák 1989, *Propositional proof
systems, the consistency of first order theories and the complexity of computations*; Köbler–
Messner–Torán 2003; Pudlák 2017):

* A proof system `Q` **p-simulates** `Q'` if there is a polynomial-time function
  `t : List Bool → List Bool` (`IsPolyTime t`) with `∀ π, Q (t π) = Q' π`.
* A proof system `Q` **simulates** `Q'` if proof lengths grow at most polynomially: there is a
  polynomial `p : Polynomial ℕ` such that `∀ π, ∃ π', π'.length ≤ p.eval π.length ∧ Q π' = Q' π`.

Every p-optimal proof system (`P-OPT`) is in particular optimal (`OPT`), because every
polynomial-time function `t : List Bool → List Bool` is polynomially length-bounded (`H1`).
Contrapositively, the conjecture that `3-UNSAT` has no optimal proof system (`H2`) implies that
`3-UNSAT` has no p-optimal proof system (`OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1.H2`).

* `H1` (provable): every polynomial-time function `t : List Bool → List Bool` is polynomially
  length-bounded (`∃ p : Polynomial ℕ, ∀ π, (t π).length ≤ p.eval π.length`).
* `H2` (open core, Krajíček–Pudlák `OPT`): `3-UNSAT` has no optimal propositional proof system.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1

open ComplexityTheory

/-- Every polynomial-time function `t : List Bool → List Bool` is polynomially length-bounded. -/
def H1 : Prop :=
  ∀ t : List Bool → List Bool, IsPolyTime t →
    ∃ p : Polynomial ℕ, ∀ π : List Bool, (t π).length ≤ p.eval π.length

/-- Krajíček–Pudlák `OPT` for `3-UNSAT`: the language of syntactically valid unsatisfiable 3-CNF
formulas has no optimal propositional proof system (one that polynomially simulates every
propositional proof system for `3-UNSAT`). -/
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
    ∃ p : Polynomial ℕ, ∀ π : List Bool, ∃ π' : List Bool, π'.length ≤ p.eval π.length ∧ Q π' = Q' π

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1.H2 := by
  intro hPolyLen hNoOpt hPOpt
  rcases hPOpt with ⟨Q, hQ, hSim⟩
  apply hNoOpt
  refine ⟨Q, hQ, fun Q' hQ' => ?_⟩
  obtain ⟨t, ht, hEq⟩ := hSim Q' hQ'
  obtain ⟨p, hp⟩ := hPolyLen t ht
  exact ⟨p, fun π => ⟨t π, hp π, hEq π⟩⟩

end OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1
