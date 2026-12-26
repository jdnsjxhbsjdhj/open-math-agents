import Mathlib

/-!
# Kunen inconsistency and Reinhardt cardinals: why no first-order definition of the critical point exists

Source: https://mathoverflow.net/questions/243693
Credit: @Kay0k1

The post quotes Hamkins, Kirmayer and Perlmutter: the Kunen inconsistency quantifies over a class j, and
there can be no first-order definition of Reinhardt cardinals, since the least cardinal kappa with such a
property would satisfy j(kappa) = kappa by elementarity. It then asks whether the statement can be properly
formulated in Ackermann set theory, where classes are objects of the theory.

main proves the model-theoretic core of that remark for an arbitrary first-order language L, an arbitrary
L-structure M and an elementary embedding j of M into itself. A subset of M or of M x M is called
definable when it is definable by an L-formula without parameters.

(1) Let D be a definable subset of M and R a definable binary relation which is trichotomous on D.
    If a is an R-minimal element of D, then j(a) = a.  So a point moved by j (in particular the critical
    point) is never the least element of a parameter-free definable class of ordinals.
(2) If moreover the graph of j is definable, then the set of elements of D moved by j has no R-minimal
    element.  In a model of set theory, with D the ordinals and R the membership relation, the least
    ordinal moved by a definable class always exists, so a nontrivial elementary embedding is never
    definable without parameters: it has to be quantified over as an object.

Scope: Ackermann set theory itself is not formalized, parameters are not allowed in (2), and the question
whether the Kunen inconsistency is properly formulated there is NOT decided by this entry.
-/

namespace OMA.S_mo_243693

open FirstOrder FirstOrder.Language

theorem main :
    -- (1) the least element of a definable set is fixed by every elementary self-embedding
    (∀ (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] (j : M ↪ₑ[L] M)
        (D : Set M) (R : Set (M × M)),
        (∅ : Set M).Definable₁ L D → (∅ : Set M).Definable₂ L R →
        (∀ x ∈ D, ∀ y ∈ D, (x, y) ∈ R ∨ x = y ∨ (y, x) ∈ R) →
        ∀ a ∈ D, (∀ y ∈ D, (y, a) ∉ R) → j a = a) ∧
    -- (2) an elementary self-embedding with definable graph has no least moved point
    (∀ (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] (j : M ↪ₑ[L] M)
        (D : Set M) (R : Set (M × M)),
        (∅ : Set M).Definable₁ L D → (∅ : Set M).Definable₂ L R →
        (∅ : Set M).Definable₂ L {p : M × M | j p.1 = p.2} →
        (∀ x ∈ D, ∀ y ∈ D, (x, y) ∈ R ∨ x = y ∨ (y, x) ∈ R) →
        ¬ ∃ a ∈ D, j a ≠ a ∧ ∀ y ∈ D, j y ≠ y → (y, a) ∉ R) := by
  sorry

end OMA.S_mo_243693
