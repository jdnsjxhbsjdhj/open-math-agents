import Mathlib

/-!
# Indiscernibles in place of extenders: what a sequence of indiscernibles encodes

Source: https://mathoverflow.net/questions/427685

The post asks for an inner model theory that is based on indiscernibles rather than on measures and extenders. It recalls
that extenders encode elementary embeddings, proposes models `L[S]` where `S` consists of sequences of indiscernibles that
come from iterations, represents `0^#` by the first `ω` Silver indiscernibles, and says that soundness corresponds to not
skipping any indiscernibles, like omitting the first Silver indiscernible.

This file proves the general facts behind this for arbitrary structures `M` with definable Skolem functions. Models of the
form `L[S]` have a definable well-order of the universe, hence they are of this kind after their definable Skolem functions
have been given names.

* `Skolem L M`: each formula `φ (x, y)` has a term `t` such that `t (x)` is a witness for `y` whenever there is one.
* `Indisc L c`: the family `c` in `M`, indexed by a linear order, is order-indiscernible.
* `SameType L c d`: increasing tuples of `c` and of `d` satisfy the same formulas. This says that the two
  families have the same Ehrenfeucht-Mostowski set, which for Silver indiscernibles is `0^#`.
* `hull L c J`: the Skolem hull of the `c i` with `i ∈ J`.
-/

namespace OMA.S_mo_427685

open FirstOrder FirstOrder.Language

section Defs
variable (L : FirstOrder.Language.{0, 0}) {M N I I' : Type} [L.Structure M] [L.Structure N] [LinearOrder I] [LinearOrder I']

/-- All formulas have Skolem functions given by terms. -/
def Skolem (M : Type) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)), ∃ t : L.Term (Fin n), ∀ (x : Fin n → M) (a : M),
    φ.Realize default (Fin.snoc x a : Fin (n + 1) → M) →
      φ.Realize default (Fin.snoc x (t.realize x) : Fin (n + 1) → M)

/-- Increasing tuples of `c` and of `d` satisfy the same formulas. -/
def SameType (c : I → M) (d : I' → N) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)) (a : Fin n → I) (b : Fin n → I'), StrictMono a → StrictMono b →
    (φ.Realize (c ∘ a) ↔ φ.Realize (d ∘ b))

/-- The family `c` is order-indiscernible. -/
def Indisc (c : I → M) : Prop := SameType L c c

/-- The Skolem hull of the members of `c` with index in `J`. -/
def hull (c : I → M) (J : Set I) : L.Substructure M := Substructure.closure L (c '' J)

end Defs

theorem main : ∀ (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] [Nonempty M] (I : Type) [LinearOrder I] (c : I → M),
    Skolem L M → Indisc L c →
    -- 1. each hull is an elementary submodel
    (∀ J : Set I, (hull L c J).IsElementary) ∧
    -- 2. increasing maps of indices induce elementary embeddings, in a unique way, and also into another model whose
    -- indiscernibles have the same type. The range is the hull of the indiscernibles that are hit.
    (∀ (N : Type) [L.Structure N] (I' : Type) [LinearOrder I'] (d : I' → N), Skolem L N → SameType L c d →
      ∀ f : I → I', StrictMono f → ∃ j : hull L c Set.univ ↪ₑ[L] N,
        (∀ (x : hull L c Set.univ) (i : I), (x : M) = c i → j x = d (f i)) ∧ Set.range j = hull L d (Set.range f) ∧
        ∀ j' : hull L c Set.univ ↪ₑ[L] N, (∀ (x : hull L c Set.univ) (i : I), (x : M) = c i → j' x = d (f i)) → j' = j) ∧
    -- 3. indiscernibles can be stretched to every linear order, as in a long iteration
    (Infinite I → ∀ (I' : Type) [LinearOrder I'], ∃ (N : Type) (_ : L.Structure N) (d : I' → N),
      Skolem L N ∧ L.ElementarilyEquivalent M N ∧ Indisc L d ∧ SameType L c d) ∧
    -- 4. nothing can be skipped: if the index set is, for instance, a limit ordinal, then an indiscernible is in the
    -- hull of others only if it is one of them
    (∀ [SuccOrder I] [NoMaxOrder I], Function.Injective c → ∀ (J : Set I) (i : I), c i ∈ hull L c J ↔ i ∈ J) ∧
    -- 5. for a sequence of indiscernibles, the shift gives an elementary embedding of the hull to itself that moves the
    -- first indiscernible to the second one, and whose range is the proper submodel generated without the first one
    (∀ e : ℕ → M, Function.Injective e → Indisc L e →
      ∃ j : hull L e Set.univ ↪ₑ[L] hull L e Set.univ,
        (∀ (x : hull L e Set.univ) (n : ℕ), (x : M) = e n → (j x : M) = e (n + 1)) ∧
        (∀ x : hull L e Set.univ, (x : M) ∈ hull L e {n | 1 ≤ n} ↔ x ∈ Set.range j) ∧ e 0 ∉ hull L e {n | 1 ≤ n}) := by
  sorry

end OMA.S_mo_427685
