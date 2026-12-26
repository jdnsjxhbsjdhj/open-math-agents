import Mathlib

/-!
# Reconcilable theories in the generic multiverse: homogeneity, Cohen reals and separating sentences

Source: https://mathoverflow.net/questions/306590
Credit: @Kay0k1

Suppose that zero sharp exists. The generic multiverse of L as seen in V is not upward directed. The post asks
whether it is still reconcilable: can any two worlds M, N be extended to worlds with the same theory? It
shows this for posets which are countable in V, by means of weakly homogeneous collapses.

Here P is a poset of L, `Dn` is the family of its dense sets in L (countable in V), and a sentence is given by the
class of generic filters G for which it holds in L[G]. `Semantics` lists what the forcing theorem gives.

The theorem:
(1) if P is weakly homogeneous, then all extensions of L by P have the same theory;
(2) hence a multiverse in which any two worlds extend to generic extensions by one weakly homogeneous poset
with countably many dense sets is reconcilable (the argument of the post);
(3) reconcilable is weaker than directed already for Cohen reals: for every real z there are Cohen generic x, y such
that L[x], L[y] have the same theory, but x and y together compute z, so if z is in no generic extension
of L then no world contains both;
(4) in every multiverse, M and N can be extended to agree on each finite set of sentences iff there is no
single sentence which holds in all worlds above M and fails in all worlds above N.

Scope: the question itself, about posets that are uncountable in V, is not decided. Models of set theory are not
formalized, they enter only through the properties listed in the definitions.
-/

namespace OMA.S_mo_306590

/-- Filters that meet all dense sets of the family. -/
structure IsGeneric {P : Type} [PartialOrder P] (Dn : Set (Set P)) (G : Set P) : Prop where
  nonempty : G.Nonempty
  up : ∀ p ∈ G, ∀ q, p ≤ q → q ∈ G
  dir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q
  meets : ∀ D ∈ Dn, (∀ p, ∃ q ≤ p, q ∈ D) → ∃ p ∈ G, p ∈ D

/-- What the forcing theorem says about the sentences Sn, for the automorphisms Au of the ground model. -/
structure Semantics {P : Type} [PartialOrder P] (Dn : Set (Set P)) (Au : Set (P ≃o P))
    (Sn : Set (Set P → Prop)) : Prop where
  neg : ∀ φ ∈ Sn, (fun G => ¬ φ G) ∈ Sn
  /-- a true sentence is forced by a condition in the generic filter -/
  truth : ∀ φ ∈ Sn, ∀ G, IsGeneric Dn G → φ G → ∃ p ∈ G, ∀ H, IsGeneric Dn H → p ∈ H → φ H
  /-- automorphisms are in the ground model -/
  pres : ∀ e ∈ Au, ∀ D ∈ Dn, e ⁻¹' D ∈ Dn
  /-- G and its image under an automorphism give the same extension -/
  inv : ∀ φ ∈ Sn, ∀ e ∈ Au, ∀ G, IsGeneric Dn G → (φ (e '' G) ↔ φ G)

/-- Weak homogeneity. -/
def Homogeneous {P : Type} [PartialOrder P] (Au : Set (P ≃o P)) : Prop :=
  ∀ p q : P, ∃ e ∈ Au, ∃ r, r ≤ e p ∧ r ≤ q

/-- Any two worlds have extensions with the same theory; W is ordered by inclusion of worlds. -/
def Reconcilable (W : Type) [Preorder W] (Th : Set (W → Prop)) : Prop :=
  ∀ M N : W, ∃ M' ≥ M, ∃ N' ≥ N, ∀ φ ∈ Th, φ M' ↔ φ N'

/-- Cohen forcing: finite sequences of bits. -/
def Coh : Type := List Bool

/-- Longer sequences are stronger. -/
instance : PartialOrder Coh where
  le p q := List.IsPrefix (α := Bool) q p
  le_refl p := List.prefix_refl (α := Bool) p
  le_trans _ _ _ h1 h2 := List.IsPrefix.trans h2 h1
  le_antisymm _ _ h1 h2 := (List.IsPrefix.eq_of_length_le h2 h1.length_le).symm ▸ rfl

/-- The filter of the initial segments of a real. -/
def initial (x : ℕ → Bool) : Set Coh := {p | ∃ n, p = (List.range n).map x}

/-- Automorphisms of Cohen forcing which flip finitely many places. -/
def Flips : Set (Coh ≃o Coh) :=
  {e | ∃ s : Finset ℕ, ∀ x : ℕ → Bool, ∀ n,
    e ((List.range n).map x) = (List.range n).map fun i => if i ∈ s then !(x i) else x i}

theorem main :
    (∀ (P : Type) [PartialOrder P] (Dn : Set (Set P)) (Au : Set (P ≃o P)) (Sn : Set (Set P → Prop)),
      Dn.Countable → Semantics Dn Au Sn → Homogeneous Au →
        ∀ G H, IsGeneric Dn G → IsGeneric Dn H → ∀ φ ∈ Sn, φ G ↔ φ H) ∧
    (∀ (W : Type) [Preorder W] (Th : Set (W → Prop)),
      (∀ M N : W, ∃ (P : Type) (_ : PartialOrder P) (Dn : Set (Set P)) (Au : Set (P ≃o P))
        (Sn : Set (Set P → Prop)) (w : Set P → W) (G H : Set P),
        Dn.Countable ∧ Semantics Dn Au Sn ∧ Homogeneous Au ∧ (∀ φ ∈ Th, (fun K => φ (w K)) ∈ Sn) ∧
          IsGeneric Dn G ∧ IsGeneric Dn H ∧ M ≤ w G ∧ N ≤ w H) → Reconcilable W Th) ∧
    (Homogeneous Flips ∧ ∀ (Dn : Set (Set Coh)) (Sn : Set (Set Coh → Prop)), Dn.Countable →
      Semantics Dn Flips Sn → ∀ z : ℕ → Bool, ∃ x y : ℕ → Bool,
        IsGeneric Dn (initial x) ∧ IsGeneric Dn (initial y) ∧ (∀ n, (x n ^^ y n) = z n) ∧
          ∀ φ ∈ Sn, φ (initial x) ↔ φ (initial y)) ∧
    (∀ (W : Type) [Preorder W] (Th : Set (W → Prop)), (fun _ => True) ∈ Th →
      (∀ φ ∈ Th, (fun w => ¬ φ w) ∈ Th) → (∀ φ ∈ Th, ∀ ψ ∈ Th, (fun w => φ w ∧ ψ w) ∈ Th) →
      ∀ M N : W,
        (∀ F : Set (W → Prop), F.Finite → F ⊆ Th → ∃ M' ≥ M, ∃ N' ≥ N, ∀ φ ∈ F, φ M' ↔ φ N') ↔
          ¬ ∃ φ ∈ Th, (∀ M' ≥ M, φ M') ∧ ∀ N' ≥ N, ¬ φ N') := by
  sorry

end OMA.S_mo_306590
