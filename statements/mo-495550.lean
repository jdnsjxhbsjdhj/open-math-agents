import Mathlib

/- MO 495550. We use the trace presentation of dilators and the reflection
characterizations of admissibility and recursive Mahloness. -/
namespace OMA.S_mo_495550
open Ordinal
noncomputable section

abbrev O := Ordinal.{0}
abbrev V := ZFSet.{0}

/-- Set theory in de Bruijn notation. A bounded quantifier uses an index
in the outer context. -/
inductive Fm where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | neg (p : Fm)
  | conj (p q : Fm)
  | ball (i : ℕ) (p : Fm)
  | all (p : Fm)
  | ex (p : Fm)

def Fm.scopedAt : Fm → ℕ → Prop
  | .eq i j, k | .mem i j, k => i < k ∧ j < k
  | .neg p, k => p.scopedAt k
  | .conj p q, k => p.scopedAt k ∧ q.scopedAt k
  | .ball i p, k => i < k ∧ p.scopedAt (k+1)
  | .all p, k | .ex p, k => p.scopedAt (k+1)

def Fm.bounded : Fm → Prop
  | .eq _ _ | .mem _ _ => True
  | .neg p | .ball _ p => p.bounded
  | .conj p q => p.bounded ∧ q.bounded
  | .all _ | .ex _ => False

def Fm.sat (M : V) : Fm → List V → Prop
  | .eq i j, e => e.getD i ∅ = e.getD j ∅
  | .mem i j, e => e.getD i ∅ ∈ e.getD j ∅
  | .neg p, e => ¬ p.sat M e
  | .conj p q, e => p.sat M e ∧ q.sat M e
  | .ball i p, e => ∀ x : V, x ∈ e.getD i ∅ → p.sat M (x :: e)
  | .all p, e => ∀ x : V, x ∈ M → p.sat M (x :: e)
  | .ex p, e => ∃ x : V, x ∈ M ∧ p.sat M (x :: e)

/-- Prenex hierarchy with bounded matrix. true starts with universals.
Blocks may be empty, and each can have arbitrary finite length. -/
inductive PrefixClass : Bool → ℕ → Fm → Prop where
  | matrix {b p} : Fm.bounded p → PrefixClass b 0 p
  | skipBlock {b n p} : PrefixClass (!b) n p → PrefixClass b (n+1) p
  | universal {n p} : PrefixClass true (n+1) p → PrefixClass true (n+1) (.all p)
  | existential {n p} : PrefixClass false (n+1) p → PrefixClass false (n+1) (.ex p)

def definablePower (M : V) : V :=
  ZFSet.sep (fun y => ∃ (p : Fm) (e : List V), p.scopedAt (e.length+1) ∧
    (∀ x ∈ e, x ∈ M) ∧ y = ZFSet.sep (fun x => p.sat M (x :: e)) M) M.powerset

/-- L(a) is the union of Def(L(b)) over all b < a, including at successors. -/
def level : O → V :=
  wellFounded_lt.fix fun a prev =>
    ZFSet.sUnion (ZFSet.range (fun i : a.ToType =>
      definablePower (prev (typein (α := a.ToType) (· < ·) i) (typein_lt_self i))))

/-- Reflection with parameters. An arbitrary lower bound can also be
included as an ordinal parameter. -/
def reflects (n : ℕ) (X : Set O) (a : O) : Prop :=
  0 < a ∧ ∀ (p : Fm) (e : List V), PrefixClass true n p → p.scopedAt e.length →
    (∀ x ∈ e, x ∈ level a) → p.sat (level a) e →
    ∀ c < a, ∃ b < a, c < b ∧ b ∈ X ∧ (∀ x ∈ e, x ∈ level b) ∧ p.sat (level b) e

/-- Above omega, admissibility is equivalently Π₂ reflection
(K. Tanaka, Logic and Computation II, Part 6, slide 12). -/
def adm : Set O := {a | a = omega0 ∨ (omega0 < a ∧ reflects 2 Set.univ a)}

def accum (X : Set O) (a : O) : Prop :=
  0 < a ∧ ∀ c < a, ∃ b < a, c < b ∧ b ∈ X

def recInacc : Set O := {a | omega0 < a ∧ a ∈ adm ∧ accum adm a}
def recMahlo : Set O := {a | omega0 < a ∧ a ∈ adm ∧ reflects 2 adm a}

/-- At arity k there are count k full-support symbols. The comparison
algorithm reads two symbols and the positions of their supports in the
sorted union. This codes the whole finite diagram. -/
abbrev Code := ℕ × List ℕ
structure Trace where
  count : ℕ → ℕ
  before : Code × Code → Prop
  effective : Computable count
  decidableOrder : ComputablePred before

structure Term (D : Trace) (a : O) where
  args : List O
  increasing : args.Pairwise (· < ·)
  below : ∀ x ∈ args, x < a
  symbol : Fin (D.count args.length)

open Classical in
def positions (xs ys : List O) : List ℕ :=
  xs.map fun x => (((xs ++ ys).toFinset).filter (· < x)).card

def earlier {D : Trace} {a : O} (s t : Term D a) : Prop :=
  D.before ((s.symbol.val, positions s.args t.args), (t.symbol.val, positions t.args s.args))

/-- Reindexing along an embedding acts by mapping the argument list,
leaving the symbol fixed. Comparison uses only the joint order pattern,
so embeddings preserve it. Full supports give the pullback and directed
union laws. Require well-order preservation and pointwise monotonicity. -/
structure Dilator extends Trace where
  wo : ∀ a : O, IsWellOrder (Term toTrace a) earlier
  mono : ∀ (a : O) (s t : Term toTrace a), s.symbol.val = t.symbol.val →
    List.Forall₂ (· ≤ ·) s.args t.args → ¬ earlier t s

abbrev Expr (D : Dilator) := Term D.toTrace ω₁
def fits {D : Dilator} (s : Expr D) (a : O) : Prop := ∀ x ∈ s.args, x < a

abbrev Op := Set O → O → Prop

def stages (D : Dilator) (R : Op) : Expr D → Set O :=
  (D.wo ω₁).wf.fix fun s recs => {a | a < ω₁ ∧
    ((¬ ∃ t, earlier t s) → accum adm a) ∧
    (∀ t (h : earlier t s), fits t a → R (recs t h) a)}

def S (D : Dilator) (R : Op) : Set O :=
  {a | a < ω₁ ∧ ∀ s : Expr D, fits s omega0 → a ∈ stages D R s}

def common (R : Op) : Set O := {a | ∀ D : Dilator, a ∈ S D R}

def coincides (X : Set O) (R : Op) : Prop :=
  ∃ a, IsLeast X a ∧ IsLeast (common R) a

def mahloStep : Op := fun X a => a ∈ adm ∧ accum X a
def originalClaim := coincides recInacc accum
def mahloClaim := coincides recMahlo mahloStep
def reflectionClaim (n : ℕ) :=
  coincides {a | omega0 < a ∧ reflects (n+1) Set.univ a} (reflects n)

end

theorem main :
    originalClaim ∧ mahloClaim ∧ (∀ n : ℕ, 1 ≤ n → reflectionClaim n) := by sorry

end OMA.S_mo_495550
