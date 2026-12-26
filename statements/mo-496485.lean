import Mathlib

/-!
# Unbounded speed-up: shorter proofs of already settled truths

Source: https://mathoverflow.net/questions/496485
Credit: @Kay0k1

The post asks whether additional axioms (large cardinals) provide explanatory resources, such as short
proofs, which are provably unavailable to someone who works without them, even for truths that are
already settled; and how this fits with a multiverse view, where different universes explain the same
fixed truths differently.

For short proofs both points have a precise positive answer, the speed-up theorem of Goedel and of
Ehrenfeucht and Mycielski.  The theorem is proved for all Hilbert style axiom systems: F is a countable
set of formulas with falsity and a computable implication, a proof is a finite list of formulas each of
which is an axiom or follows from two earlier ones by modus ponens, and the axiom set Ax is decidable
and contains the schemes K, S and ex falso.  First-order theories such as PA and ZFC, with
modus ponens as the only rule, are of this form.  The length of a proof is any computable measure for
which the proofs of length at most n can be computably bounded, e.g. the number of symbols.

Let phi be a sentence (say, a large cardinal axiom).
1. If Ax + not phi is undecidable, then for every computable f there is a theorem psi of Ax alone
   which has a proof l in Ax + phi such that every proof of psi in Ax is longer than f(length of l).
2. If Ax + phi is undecidable, the same holds for Ax + not phi.  So if both extensions are undecidable, the
   two incompatible universes both give arbitrarily large shortenings for theorems of the common part.
Scope: only proof length is treated, not conceptual unification.  The undecidability of the extensions is
a hypothesis; for consistent extensions of PA or ZFC it is the theorem of Goedel, Rosser and Church.
-/

namespace OMA.S_mo_496485

/-- The list l is a proof of a from the axioms Ax, with modus ponens for imp as the only rule. -/
def IsProof {F : Type} (bot : F) (imp : F → F → F) (Ax : F → Prop) (l : List F) (a : F) : Prop :=
  0 < l.length ∧ l.getD (l.length - 1) bot = a ∧
    ∀ i < l.length, Ax (l.getD i bot) ∨
      ∃ j < i, ∃ k < i, l.getD k bot = imp (l.getD j bot) (l.getD i bot)

/-- Provability. -/
def Prov {F : Type} (bot : F) (imp : F → F → F) (Ax : F → Prop) (a : F) : Prop :=
  ∃ l, IsProof bot imp Ax l a

/-- The axioms Ax together with the additional axiom p. -/
def Plus {F : Type} (Ax : F → Prop) (p : F) : F → Prop := fun a => Ax a ∨ a = p

/-- A computable length of proofs such that the proofs of bounded length are computably bounded. -/
def IsLength {F : Type} [Primcodable F] (len : List F → ℕ) : Prop :=
  Computable len ∧ ∃ B : ℕ → ℕ, Computable B ∧ ∀ n l, len l ≤ n → Encodable.encode l ≤ B n

/-- The system Ax' shortens proofs of theorems of Ax by more than any computable function. -/
def SpeedUp {F : Type} [Primcodable F] (bot : F) (imp : F → F → F) (Ax Ax' : F → Prop) : Prop :=
  ∀ len : List F → ℕ, IsLength len → ∀ f : ℕ → ℕ, Computable f →
    ∃ psi, Prov bot imp Ax psi ∧ ∃ l, IsProof bot imp Ax' l psi ∧
      ∀ l', IsProof bot imp Ax l' psi → f (len l) < len l'

theorem main : ∀ (F : Type) [Primcodable F] (bot : F) (imp : F → F → F), Computable₂ imp →
    ∀ Ax : F → Prop, ComputablePred Ax →
    (∀ a b, Ax (imp a (imp b a))) →
    (∀ a b c, Ax (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))) →
    (∀ a, Ax (imp bot a)) →
    ∀ phi : F,
      (¬ ComputablePred (Prov bot imp (Plus Ax (imp phi bot))) →
        SpeedUp bot imp Ax (Plus Ax phi)) ∧
      (¬ ComputablePred (Prov bot imp (Plus Ax phi)) →
        SpeedUp bot imp Ax (Plus Ax (imp phi bot))) := by
  sorry

end OMA.S_mo_496485
