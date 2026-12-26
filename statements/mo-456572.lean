import Mathlib

/-!
# Comparing computable structures via Kleene and Skolem

Source: https://mathoverflow.net/questions/456572
Credit: @bUbUsHeD

The author conjectures negative answers to both questions about the degree structure:
there are incomparable structures and there are infinitely many classes.
-/

namespace OMA.S_mo_456572

/-- Function and relation symbols are numbered in separate finite lists of arities.
The interpretations extend to computable total functions on codes of arbitrary argument lists. -/
structure Presentation where
  functions : List ℕ
  relations : List ℕ
  act : ℕ → List ℕ → ℕ
  test : ℕ → List ℕ → Bool
  computable_act : Computable₂ act
  computable_test : Computable₂ test

inductive Term where
  | var (i : ℕ)
  | param (a : ℕ)
  | app (s k : ℕ) (args : Fin k → Term)

def Term.valid (A : Presentation) (depth : ℕ) : Term → Prop
  | .var i => i < depth
  | .param _ => True
  | .app s k ts => A.functions[s]? = some k ∧ ∀ i, (ts i).valid A depth

def Term.value (A : Presentation) (v : List ℕ) : Term → ℕ
  | .var i => v[i]?.getD 0
  | .param a => a
  | .app s _ ts => A.act s (List.ofFn fun i => (ts i).value A v)

def Term.code : Term → ℕ
  | .var i => Nat.pair 0 i
  | .param a => Nat.pair 1 a
  | .app s _ ts => Nat.pair 2 (Nat.pair s (Encodable.encode (List.ofFn fun i => (ts i).code)))

inductive Atom where
  | equal (s t : Term)
  | relation (r k : ℕ) (args : Fin k → Term)

def Atom.valid (A : Presentation) (depth : ℕ) : Atom → Prop
  | .equal s t => s.valid A depth ∧ t.valid A depth
  | .relation r k ts => A.relations[r]? = some k ∧ ∀ i, (ts i).valid A depth

def Atom.holds (A : Presentation) (v : List ℕ) : Atom → Prop
  | .equal s t => s.value A v = t.value A v
  | .relation r _ ts => A.test r (List.ofFn fun i => (ts i).value A v) = true

def Atom.code : Atom → ℕ
  | .equal s t => Nat.pair 0 (Nat.pair s.code t.code)
  | .relation r _ ts => Nat.pair 1 (Nat.pair r (Encodable.encode (List.ofFn fun i => (ts i).code)))

/-- A formula in negation normal form with explicit parameter constants and de Bruijn variables. -/
inductive Formula where
  | atom (a : Atom)
  | negAtom (a : Atom)
  | conj (p q : Formula)
  | disj (p q : Formula)
  | ex (p : Formula)
  | all (p : Formula)

def Formula.valid (A : Presentation) (depth : ℕ) : Formula → Prop
  | .atom a | .negAtom a => a.valid A depth
  | .conj p q | .disj p q => p.valid A depth ∧ q.valid A depth
  | .ex p | .all p => p.valid A (depth + 1)

def Formula.code : Formula → ℕ
  | .atom a => Nat.pair 0 a.code
  | .negAtom a => Nat.pair 1 a.code
  | .conj p q => Nat.pair 2 (Nat.pair p.code q.code)
  | .disj p q => Nat.pair 3 (Nat.pair p.code q.code)
  | .ex p => Nat.pair 4 p.code
  | .all p => Nat.pair 5 p.code

def Formula.holds (A : Presentation) (v : List ℕ) : Formula → Prop
  | .atom a => a.holds A v
  | .negAtom a => ¬ a.holds A v
  | .conj p q => p.holds A v ∧ q.holds A v
  | .disj p q => p.holds A v ∨ q.holds A v
  | .ex p => ∃ a : ℕ, p.holds A (a :: v)
  | .all p => ∀ a : ℕ, p.holds A (a :: v)

/-- A universal enumeration of partial oracle functionals. An ordinary program receives the
input paired with a coded finite prefix of the oracle. Dovetail over prefix lengths and time
bounds until a computation returns a value. Index zero is the identity functional. -/
noncomputable def oracleEval : ℕ → (ℕ → ℕ) → ℕ → Part ℕ
  | 0, _, x => Part.some x
  | e + 1, f, x => Nat.rfindOpt fun stage =>
      let (length, time) := Nat.unpair stage
      let answers := List.ofFn fun i : Fin length => f i
      Nat.Partrec.Code.evaln time (Nat.Partrec.Code.ofNatCode e)
        (Nat.pair x (Encodable.encode answers))

/-- The two components of a pair encode the conjunct realizers, the disjunct and its
realizer, or the realizer and the existential witness, respectively. -/
def Formula.realizes (A : Presentation) (f : ℕ → ℕ) (v : List ℕ) (e : ℕ) : Formula → Prop
  | .atom a => a.holds A v
  | .negAtom a => ¬ a.holds A v
  | .conj p q => p.realizes A f v e.unpair.1 ∧ q.realizes A f v e.unpair.2
  | .disj p q => (e.unpair.1 = 1 ∧ p.realizes A f v e.unpair.2) ∨
      (e.unpair.1 = 2 ∧ q.realizes A f v e.unpair.2)
  | .ex p => p.realizes A f (e.unpair.2 :: v) e.unpair.1
  | .all p => ∀ a : ℕ, ∃ d ∈ oracleEval e f a, p.realizes A f (a :: v) d

/-- One partial computable sentence translation and one oracle program must work
uniformly for every true source sentence, oracle, and realizer of the translation. -/
def SKLe (A B : Presentation) : Prop :=
  ∃ (translate : ℕ →. ℕ) (t : ℕ), Partrec translate ∧
    ∀ p : Formula, p.valid A 0 → p.holds A [] →
      ∃ q : Formula, q.valid B 0 ∧ q.code ∈ translate p.code ∧ q.holds B [] ∧
        ∀ (f : ℕ → ℕ) (e : ℕ), q.realizes B f [] e →
          ∃ d ∈ oracleEval t f e, p.realizes A f [] d

theorem main : (∃ A B : Presentation, ¬ SKLe A B ∧ ¬ SKLe B A) ∧
    (∀ l : List Presentation, ∃ A : Presentation,
      ∀ B ∈ l, ¬ (SKLe A B ∧ SKLe B A)) := by
  sorry

end OMA.S_mo_456572
