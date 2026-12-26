import Mathlib

/-!
# Omniscience of the object of codes fails in realizability over every admissible ordinal

Source: https://mathoverflow.net/questions/461585
Credit: @Kay0k1

For an admissible ordinal α the α-partial-recursive functions make α into a partial combinatory
algebra (pca), and the post asks how the internal logic of the realizability topos over it depends
on α. As an example the post suggests that, for nonprojectible α, the object of codes (α itself with
E(γ) = {γ}) is omniscient: every p from it to {0,1} has a zero or is constantly 1.

Everything here is stated for an arbitrary pca, and uses only two facts about α-recursion:
some application is undefined, and there is a Kleene T predicate (`HasT`): a code t for a total
two valued function such that e • x is defined iff t • e • x • z is false for some z. The second is
the normal form recalled in the post (graphs are projections of recursive relations).

* `Codes w a b`: w is a (Church) pair of a and b.
* `Omni r`: r realizes that for all p from the object of codes to {0,1}, either p x = 0 for some x
  or p x = 1 for all x, with p given by a tracking code.
* `PForm.den` is the usual interpretation of propositional formulas by sets of realizers; a formula
  with prenex universal quantifiers over the object of truth values holds iff a single r lies in
  all its values.

The theorem:
1. booleans exist in every pca, and for any choice of booleans:
2. if the pca has a T predicate and an undefined application then no r realizes omniscience.
   So omniscience of the object of codes fails for every admissible α, nonprojectible or not;
3. weak excluded middle is not realized as soon as the two booleans differ;
4. a disjunction free propositional formula, with all its atoms doubly negated, is realized iff it is
   a classical tautology. So such formulas, and weak excluded middle, do not distinguish between
   the various α;
5. Kleene's first algebra (the case α = ω) has a T predicate and an undefined application.
-/

namespace OMA.S_mo_461585

/-- Partial combinatory algebras. -/
structure PCA (A : Type) where
  app : A → A → Part A
  k : A
  s : A
  k_spec : ∀ x : A, ∃ kx : A, app k x = Part.some kx ∧ ∀ y, app kx y = Part.some x
  s_spec : ∀ x : A, ∃ sx : A, app s x = Part.some sx ∧ ∀ y, ∃ sxy : A, app sx y = Part.some sxy ∧
    ∀ z, app sxy z = (app x z).bind fun u => (app y z).bind fun v => app u v

variable {A : Type} (P : PCA A)

/-- Application to two and three arguments. -/
def PCA.app2 (a x y : A) : Part A := (P.app a x).bind fun u => P.app u y
def PCA.app3 (a x y z : A) : Part A := (P.app2 a x y).bind fun u => P.app u z

/-- tt and ff select the first and the second of two arguments. -/
def IsBools (tt ff : A) : Prop :=
  ∀ x y : A, P.app2 tt x y = Part.some x ∧ P.app2 ff x y = Part.some y

/-- w is a pair with components a and b. -/
def Codes (tt ff w a b : A) : Prop := P.app w tt = Part.some a ∧ P.app w ff = Part.some b

/-- A Kleene T predicate for the pca. -/
def HasT (tt ff : A) : Prop :=
  ∃ t : A, (∀ e x z, P.app3 t e x z = Part.some tt ∨ P.app3 t e x z = Part.some ff) ∧
    ∀ e x, (P.app e x).Dom ↔ ∃ z, P.app3 t e x z = Part.some ff

/-- r realizes the omniscience of the object of codes. -/
def Omni (tt ff r : A) : Prop :=
  ∀ (p : A → Bool) (e : A), (∀ x, P.app e x = Part.some (if p x then tt else ff)) →
    ∃ w c u, P.app r e = Part.some w ∧ Codes P tt ff w c u ∧
      ((c = tt ∧ ∃ x v, Codes P tt ff u x v ∧ p x = false) ∨
       (c = ff ∧ ∀ x, (P.app u x).Dom ∧ p x = true))

inductive PForm : Type
  | atom (i : ℕ)
  | bot
  | and (φ ψ : PForm)
  | or (φ ψ : PForm)
  | imp (φ ψ : PForm)

/-- The set of realizers of a formula, given a set of realizers for every atom. -/
def PForm.den (tt ff : A) (V : ℕ → Set A) : PForm → Set A
  | .atom i => V i
  | .bot => ∅
  | .and φ ψ => {w | ∃ a b, Codes P tt ff w a b ∧ a ∈ φ.den tt ff V ∧ b ∈ ψ.den tt ff V}
  | .or φ ψ => {w | ∃ c u, Codes P tt ff w c u ∧
      ((c = tt ∧ u ∈ φ.den tt ff V) ∨ (c = ff ∧ u ∈ ψ.den tt ff V))}
  | .imp φ ψ => {r | ∀ a ∈ φ.den tt ff V, ∃ b, P.app r a = Part.some b ∧ b ∈ ψ.den tt ff V}

/-- Truth of the universal closure over the object of truth values. -/
def Realized (tt ff : A) (φ : PForm) : Prop := ∃ r, ∀ V : ℕ → Set A, r ∈ φ.den P tt ff V

def PForm.not (φ : PForm) : PForm := .imp φ .bot

def PForm.DisjFree : PForm → Prop
  | .atom _ => True
  | .bot => True
  | .and φ ψ => φ.DisjFree ∧ ψ.DisjFree
  | .or _ _ => False
  | .imp φ ψ => φ.DisjFree ∧ ψ.DisjFree

/-- Replace every atom by its double negation. -/
def PForm.dn : PForm → PForm
  | .atom i => .not (.not (.atom i))
  | .bot => .bot
  | .and φ ψ => .and φ.dn ψ.dn
  | .or φ ψ => .or φ.dn ψ.dn
  | .imp φ ψ => .imp φ.dn ψ.dn

/-- Classical truth. -/
def PForm.holds (v : ℕ → Prop) : PForm → Prop
  | .atom i => v i
  | .bot => False
  | .and φ ψ => φ.holds v ∧ ψ.holds v
  | .or φ ψ => φ.holds v ∨ ψ.holds v
  | .imp φ ψ => φ.holds v → ψ.holds v

theorem main :
    (∀ (A : Type) (P : PCA A), (∃ tt ff, IsBools P tt ff) ∧
      ∀ tt ff, IsBools P tt ff →
        (HasT P tt ff → (∃ a b, ¬ (P.app a b).Dom) → ¬ ∃ r, Omni P tt ff r) ∧
        (tt ≠ ff → ¬ Realized P tt ff (.or (.not (.atom 0)) (.not (.not (.atom 0))))) ∧
        (∀ φ : PForm, φ.DisjFree → (Realized P tt ff φ.dn ↔ ∀ v, φ.holds v))) ∧
    (∃ P : PCA ℕ, (∀ e x, P.app e x = (Denumerable.ofNat Nat.Partrec.Code e).eval x) ∧
      (∀ tt ff, IsBools P tt ff → HasT P tt ff) ∧ ∃ a b, ¬ (P.app a b).Dom) := by
  sorry

end OMA.S_mo_461585
