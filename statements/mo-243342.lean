import Mathlib

/-!
# Which forcings preserve products of ultrafilters

Source: https://mathoverflow.net/questions/243342
Credit: @Kay0k1

An ultrafilter U is preserved by a forcing P if it generates an ultrafilter in every generic extension
by P. The post asks how the classes of I-ultrafilters of Baumgartner interact with
preservation by a forcing P with given properties. Its examples are the P-points, which are
preserved by Sacks forcing, and limits U-lim V_i, which are preserved but fall out of the small classes.

`Preserves P U` is preservation written out with conditions: below every p, for each
name x of a subset of X, some q decides x in the same way on all points of some A in U.
`FiniteCovering P` says that every name of a function on the naturals is covered by a ground
model sequence of finite sets (Sacks forcing has this property).

The theorem: (1) preservation passes down in the Rudin-Keisler order, for every P; (2) if P has the finite
covering property and preserves U and all V_i, then it preserves U-lim V_i; (3) so for such
P the product of U and V is preserved iff U and V are; (4) such limits of nonprincipal
ultrafilters are never P-points, so the class of preserved ultrafilters is never the class of
P-points as soon as it has a nonprincipal member; (5) Cohen forcing preserves no nonprincipal
ultrafilter, so no class I gives a positive result for it.
-/

namespace OMA.S_mo_243342

/-- The condition q forces that the generic filter meets S. -/
def Forces {P : Type} [PartialOrder P] (q : P) (S : LowerSet P) : Prop := ∀ r ≤ q, ∃ s ≤ r, s ∈ S

/-- The condition q forces that the generic filter misses S. -/
def ForcesNot {P : Type} [PartialOrder P] (q : P) (S : LowerSet P) : Prop := ∀ r ≤ q, r ∉ S

/-- P forces that U generates an ultrafilter. A name of a subset of X is a map x from X to the lower
sets of P; a point n belongs to the named set iff the generic filter meets x n. -/
def Preserves (P : Type) [PartialOrder P] {X : Type} (U : Ultrafilter X) : Prop :=
  ∀ (x : X → LowerSet P) (p : P), ∃ q ≤ p, ∃ A ∈ U,
    (∀ n ∈ A, Forces q (x n)) ∨ (∀ n ∈ A, ForcesNot q (x n))

/-- Every new function on the naturals is covered by a ground model sequence of finite sets.
A name of a function to Y is a map g such that the conditions in g i y force the value y at i. -/
def FiniteCovering (P : Type) [PartialOrder P] : Prop :=
  ∀ (Y : Type) (g : ℕ → Y → LowerSet P),
    (∀ i y y' r, r ∈ g i y → r ∈ g i y' → y = y') → (∀ i p, ∃ q ≤ p, ∃ y, q ∈ g i y) →
    ∀ p : P, ∃ q ≤ p, ∃ F : ℕ → Finset Y, ∀ i, ∀ r ≤ q, ∃ s ≤ r, ∃ y ∈ F i, s ∈ g i y

/-- The limit of the V i along U: A is large iff U-almost all sections of A are large. -/
def lim (U : Ultrafilter ℕ) (V : ℕ → Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ) :=
  U.bind fun i => (V i).map (Prod.mk i)

def Nonprincipal {X : Type} (U : Ultrafilter X) : Prop := ∀ a, {a} ∉ U

/-- P-points: each function is constant or finite-to-one on a large set. -/
def IsPPoint {X : Type} (U : Ultrafilter X) : Prop :=
  ∀ f : X → ℕ, ∃ A ∈ U, (∃ c, ∀ a ∈ A, f a = c) ∨ ∀ c, {a ∈ A | f a = c}.Finite

/-- Cohen forcing: finite partial functions from the naturals to the bits, ordered by reverse inclusion. -/
abbrev Cohen : Type :=
  {p : (Finset (ℕ × Bool))ᵒᵈ //
    ∀ n, ¬ ((n, true) ∈ OrderDual.ofDual p ∧ (n, false) ∈ OrderDual.ofDual p)}

theorem main :
    (∀ (P : Type) [PartialOrder P] (X Y : Type) (f : X → Y) (U : Ultrafilter X),
      Preserves P U → Preserves P (U.map f)) ∧
    (∀ (P : Type) [PartialOrder P], FiniteCovering P →
      ∀ (U : Ultrafilter ℕ) (V : ℕ → Ultrafilter ℕ),
        Preserves P U → (∀ i, Preserves P (V i)) → Preserves P (lim U V)) ∧
    (∀ (P : Type) [PartialOrder P], FiniteCovering P → ∀ U V : Ultrafilter ℕ,
      Preserves P (lim U fun _ => V) ↔ Preserves P U ∧ Preserves P V) ∧
    (∀ (U : Ultrafilter ℕ) (V : ℕ → Ultrafilter ℕ), Nonprincipal U → (∀ i, Nonprincipal (V i)) →
      Nonprincipal (lim U V) ∧ ¬ IsPPoint (lim U V)) ∧
    (∀ U : Ultrafilter ℕ, Nonprincipal U → ¬ Preserves Cohen U) := by
  sorry

end OMA.S_mo_243342
