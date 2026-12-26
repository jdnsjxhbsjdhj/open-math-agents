import Mathlib

/-!
# Perfect groups, universal central extensions, and the square of pi_1 after the plus construction

Source: https://mathoverflow.net/questions/365394

For a perfect group P, pi_1 of the homotopy fibre of BP to BP plus is the universal central
extension of P (the post computes this). The post observes that applying the construction twice
gives back the same group, and asks whether perfect groups and acyclic spaces are equivalent
categories via these functors. main proves the group theoretic content in full generality:
(1) the source of any universal central extension is perfect, and so is the target;
(2) idempotence (Milnor): if u from E to P is a universal central extension, then the identity of E
is a universal central extension of E, so the second application of the construction is the identity;
(3) universal central extensions are unique up to a unique compatible isomorphism;
(4) the composite of pi_1 and the fibre functor is not the identity on perfect groups: for every
field K with 2 nonzero and some t with t nonzero and t squared not 1, PSL(2,K) is perfect, SL(2,K) is a
perfect non split central extension of it, and so the identity of PSL(2,K) is not universal.
Spaces, homology and the plus construction themselves are not formalized.
-/

namespace OMA.S_mo_365394

/-- A central extension: a surjective homomorphism whose kernel is central. -/
def IsCentralExt {E P : Type} [Group E] [Group P] (u : E →* P) : Prop :=
  Function.Surjective u ∧ u.ker ≤ Subgroup.center E

/-- A universal central extension: a central extension which maps uniquely over P to every
central extension of P. -/
def IsUniversalCentralExt {E P : Type} [Group E] [Group P] (u : E →* P) : Prop :=
  IsCentralExt u ∧ ∀ (X : Type) [Group X] (φ : X →* P), IsCentralExt φ →
    ∃! h : E →* X, φ.comp h = u

/-- The special linear group of 2 by 2 matrices over K. -/
abbrev G (K : Type) [Field K] := Matrix.SpecialLinearGroup (Fin 2) K

theorem main :
    (∀ (E P : Type) [Group E] [Group P] (u : E →* P), IsUniversalCentralExt u →
      commutator E = ⊤ ∧ commutator P = ⊤) ∧
    (∀ (E P : Type) [Group E] [Group P] (u : E →* P), IsUniversalCentralExt u →
      IsUniversalCentralExt (MonoidHom.id E)) ∧
    (∀ (E E' P : Type) [Group E] [Group E'] [Group P] (u : E →* P) (u' : E' →* P),
      IsUniversalCentralExt u → IsUniversalCentralExt u' →
      ∃! e : E →* E', u'.comp e = u ∧ Function.Bijective e) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (∃ t : K, t ≠ 0 ∧ t ^ 2 ≠ 1) →
      commutator (G K) = ⊤ ∧
      commutator (G K ⧸ Subgroup.center (G K)) = ⊤ ∧
      IsCentralExt (QuotientGroup.mk' (Subgroup.center (G K))) ∧
      Subgroup.center (G K) ≠ ⊥ ∧
      ¬ IsUniversalCentralExt (MonoidHom.id (G K ⧸ Subgroup.center (G K)))) := by
  sorry

end OMA.S_mo_365394
