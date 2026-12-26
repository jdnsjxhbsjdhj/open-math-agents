import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import Mathlib.Data.Finset.Lattice.Union

/-!
# When is a reduction not a reduction?

Source: https://mathoverflow.net/questions/157308
Question by Timothy Chow, answer by @siddsg7.

Chow asks for a way to make the distinction precise. He leaves the two
kinds of predicates abstract. K below is the distinguished class called
constructive. The claim concerns the logical force of the abstract
implication, with no claim about particular circuit lower bounds.

A proof template i keeps the proof tree, every witness and all auxiliary
choices fixed, leaving a slot for the predicate. L i p means that filling
the slot with p gives a correct proof of (*) for p. This formulation works
with any proof checker. Soundness and the existence of some proof when
H is not contained in E suffice for the implication to the ordinary claim.

ByProof is the proposed stronger statement with the quantifiers in the
post. ByPredicate instead asks for a replacement depending only on the
predicate, as in the discussion immediately following it. Even here no
effectivity of the replacement is demanded.

The characterization below isolates the proof-system assumptions.

* If one can combine two proofs of the same goal (for instance by
  conjunction introduction and elimination), transfer of every proof
  is equivalent to simultaneous transfer of every finite family. For a
  compact candidate class and closed validity sets it implies a common
  replacement for all proofs.
* If one may append individual ground facts, a common replacement must
  be the original predicate. When checking a proof depends locally on
  only finitely many predicate values among provable predicates,
  proof-by-proof transfer is precisely density in the pointwise topology.

For strictness take H = {0}, E = {1}. A certificate checks the witness
0, excludes 1, and records any finite set of auxiliary signed ground facts.
We use two distinguished classes of predicates, each admitting only
finite tables. This example has a sound and complete checker.
-/

namespace OMA.S_mo_157308

universe u v
variable {X : Type u} {I : Type v}

def Separates (H E : Set X) (p : X → Bool) : Prop :=
  (∃ x ∈ H, p x = true) ∧ ∀ x ∈ E, p x = false

def Ordinary (H E : Set X) (K : Set (X → Bool)) : Prop :=
  (¬ H ⊆ E) → ∃ p ∈ K, Separates H E p

variable (L : I → (X → Bool) → Prop) (K : Set (X → Bool))

def Proved : Set (X → Bool) := {p | ∃ i, L i p}

def ByProof : Prop := ∀ p i, L i p → ∃ q ∈ K, L i q

def ByPredicate : Prop :=
  ∃ f : (X → Bool) → (X → Bool), ∀ p i, L i p → f p ∈ K ∧ L i (f p)

def Bundle : Prop :=
  ∀ p i j, L i p → L j p → ∃ k, L k p ∧ ∀ q, L k q → L i q ∧ L j q

def FiniteTransfer : Prop :=
  ∀ p ∈ Proved L, ∀ s : Finset I, (∀ i ∈ s, L i p) → ∃ q ∈ K, ∀ i ∈ s, L i q

def AppendFact : Prop :=
  ∀ p i, L i p → ∀ x, ∃ j, L j p ∧ ∀ q, L j q → L i q ∧ q x = p x

def LocalChecks : Prop :=
  ∀ p i, L i p → ∃ s : Finset X, ∀ q ∈ Proved L, (∀ x ∈ s, q x = p x) → L i q

def Check (s : Finset (ℕ × Bool)) (p : ℕ → Bool) : Prop :=
  p 0 = true ∧ p 1 = false ∧ ∀ a ∈ s, p a.1 = a.2

def SingletonOnly : Set (ℕ → Bool) := {p | ∀ x, p x = true → x = 0}
def Tables : Set (ℕ → Bool) := {p | {x | p x = true}.Finite}

def Claim : Prop :=
  (∀ {X : Type u} {I : Type v} (H E : Set X) (L : I → (X → Bool) → Prop)
    (K : Set (X → Bool)),
    (Ordinary H E K ↔ ((∃ p, Separates H E p) ↔ ∃ p ∈ K, Separates H E p)) ∧
    ((∀ p ∈ Proved L, Separates H E p) → ((¬ H ⊆ E) → (Proved L).Nonempty) →
      ByProof L K → Ordinary H E K) ∧
    (ByPredicate L K → ByProof L K) ∧
    (Bundle L → (ByProof L K ↔ FiniteTransfer L K) ∧
      (IsCompact K → (∀ i, IsClosed {p | L i p}) → (ByProof L K ↔ ByPredicate L K))) ∧
    (AppendFact L → (ByPredicate L K ↔ Proved L ⊆ K) ∧
      (LocalChecks L → (ByProof L K ↔ Proved L ⊆ closure (K ∩ Proved L))))) ∧
  (Proved Check = {p | Separates {0} {1} p}) ∧
  Bundle Check ∧ AppendFact Check ∧ LocalChecks Check ∧
  Ordinary {0} {1} SingletonOnly ∧ ¬ ByProof Check SingletonOnly ∧
  ByProof Check Tables ∧ ¬ ByPredicate Check Tables

theorem main : Claim := by
  sorry
end OMA.S_mo_157308
