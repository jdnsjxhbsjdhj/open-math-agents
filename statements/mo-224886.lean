import Mathlib

/-!
# Fresh subsets of aleph_omega without new bounded subsets violate covering

Source: https://mathoverflow.net/questions/224886
Credit: @Kay0k1

The post asks for a consistent example of a generic extension V[X] of V with the same cardinals, cofinalities and bounded subsets
of aleph_omega, where X is a fresh subset of aleph_omega and the extension is minimal.  A positive answer from one
measurable cardinal was announced by Gitik and Golshani.

main proves restrictions on every such extension, minimal or not.  Let M be a transitive model of ZF, the ground model, inside the
universe W, the extension, such that all bounded subsets of the ordinal k in W belong to M.
1. If P in M has size less than k in M, then every subset of P in W belongs to M.  So a generic filter for P is already in M,
   and no forcing of size less than k gives a nontrivial extension of this kind.
2. If k has cofinality omega in W and X is a subset of k which is not in M, then there is a countable set Y of members of M, which are
   bounded subsets of k, such that no member of M of size less than k in M includes Y.
3. Both statements hold for k = aleph_omega.

By 2 the pair M, W violates covering of countable sets in a strong form.  So the forcing is not proper: a proper forcing covers
countable sets of ground model elements by countable sets of the ground model.  Since M satisfies the axiom of choice in the post,
Y may be replaced by a countable set of ordinals.  Since M and W have the same cardinals there, no constructible set of
cardinality aleph_1 includes it, and Jensen's covering lemma shows that 0-sharp exists.  So some large cardinal
hypothesis is necessary for a positive answer.

Conventions.  Sat M p v is satisfaction in (M, membership); InnerZF lists the axioms of ZF for transitive M, with Separation and
Collection for all formulas and parameters.  Small M k a says that some function in M injects a into an ordinal below k.
Scope: the existence of a minimal extension is not proved here, and minimality plays no role in the theorem.  The consequences for proper
forcing and for 0-sharp use classical theorems which are not formalized.
-/

namespace OMA.S_mo_224886

/-- Formulas of the language of set theory in de Bruijn style: all binds the variable 0. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (p : Fm) : Fm
  | and (p q : Fm) : Fm
  | all (p : Fm) : Fm

/-- The assignment v shifted by one, with the value x for the variable 0. -/
def cons (x : ZFSet.{0}) (v : ℕ → ZFSet.{0}) : ℕ → ZFSet.{0}
  | 0 => x
  | n + 1 => v n

/-- Satisfaction in the structure (M, membership). -/
def Sat (M : Set ZFSet.{0}) : Fm → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, v => v i ∈ v j
  | .eq i j, v => v i = v j
  | .neg p, v => ¬ Sat M p v
  | .and p q, v => Sat M p v ∧ Sat M q v
  | .all p, v => ∀ x ∈ M, Sat M p (cons x v)

/-- M is a transitive model of ZF. -/
structure InnerZF (M : Set ZFSet.{0}) : Prop where
  trans : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  omega : Ordinal.omega0.toZFSet ∈ M
  pair : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{0}) ∈ M
  union : ∀ x ∈ M, ZFSet.sUnion x ∈ M
  power : ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ M, z ⊆ x → z ∈ y
  sep : ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → ∀ a ∈ M,
    ∃ b ∈ M, ∀ x, x ∈ b ↔ x ∈ a ∧ Sat M p (cons x v)
  coll : ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → ∀ a ∈ M,
    (∀ x ∈ a, ∃ y ∈ M, Sat M p (cons y (cons x v))) →
    ∃ b ∈ M, ∀ x ∈ a, ∃ y ∈ b, Sat M p (cons y (cons x v))

/-- a has size less than k in M: some f in M contains an injection of a into an ordinal below k. -/
def Small (M : Set ZFSet.{0}) (k : Ordinal.{0}) (a : ZFSet.{0}) : Prop :=
  ∃ d < k, ∃ f ∈ M, (∀ u ∈ a, ∃ b < d, ZFSet.pair u b.toZFSet ∈ f) ∧
    ∀ u u' w, ZFSet.pair u w ∈ f → ZFSet.pair u' w ∈ f → u = u'

/-- All bounded subsets of k belong to M. -/
def NoNewBounded (M : Set ZFSet.{0}) (k : Ordinal.{0}) : Prop :=
  ∀ d < k, ∀ x : ZFSet.{0}, x ⊆ d.toZFSet → x ∈ M

/-- No member of M of size less than k in M includes the countable set Y, which consists of members of M that are bounded
subsets of k. -/
def Uncovered (M : Set ZFSet.{0}) (k : Ordinal.{0}) (Y : Set ZFSet.{0}) : Prop :=
  Y.Countable ∧ (∀ y ∈ Y, y ∈ M ∧ ∃ d < k, y ⊆ d.toZFSet) ∧ ∀ a ∈ M, Small M k a → ¬ ∀ y ∈ Y, y ∈ a

theorem main :
    ∀ M : Set ZFSet.{0}, InnerZF M →
      (∀ k : Ordinal.{0}, NoNewBounded M k → ∀ P ∈ M, Small M k P → ∀ G : ZFSet.{0}, G ⊆ P → G ∈ M) ∧
      (∀ k : Ordinal.{0}, NoNewBounded M k → k.cof = Cardinal.aleph0 →
        ∀ X : ZFSet.{0}, X ⊆ k.toZFSet → X ∉ M → ∃ Y, Uncovered M k Y) ∧
      (NoNewBounded M (Ordinal.omega Ordinal.omega0) →
        (∀ P ∈ M, Small M (Ordinal.omega Ordinal.omega0) P → ∀ G : ZFSet.{0}, G ⊆ P → G ∈ M) ∧
        ∀ X : ZFSet.{0}, X ⊆ (Ordinal.omega Ordinal.omega0).toZFSet → X ∉ M →
          ∃ Y, Uncovered M (Ordinal.omega Ordinal.omega0) Y) := by
  sorry

end OMA.S_mo_224886
