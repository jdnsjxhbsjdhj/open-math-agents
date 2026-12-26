import Mathlib

/-!
# Bounding cut-free proofs of transfinite induction

Source: https://mathoverflow.net/questions/474147

The cut-free infinitary calculus for transfinite induction along a well order r of the naturals,
with a free set variable X. A sequent consists of the negative literals (not X n, n in N), the
positive literals (X n, n in P) and, implicitly, the negation of progressiveness of X:
there is x with all y below x in X and x not in X. Heights are ordinals.

The theorem: a derivation of X n of height h forces the rank of n to be below omega^h
(boundedness), derivations of height 2 rank(n) + 2 exist, so the least height of a proof of
transfinite induction is exactly the order type when it is an epsilon number, and orders of such
type exist on the naturals.
-/

namespace OMA.S_mo_474147

open Ordinal

inductive Der (r : ℕ → ℕ → Prop) : Ordinal.{0} → Finset ℕ → Finset ℕ → Prop
  | ax {α : Ordinal.{0}} {N P : Finset ℕ} (n : ℕ) (hN : n ∈ N) (hP : n ∈ P) : Der r α N P
  | prog {α δ β : Ordinal.{0}} {N P : Finset ℕ} (n : ℕ) (hδ : δ < α) (hβ : β < α)
      (γ : ℕ → Ordinal.{0}) (hγ : ∀ y, r y n → γ y < δ)
      (below : ∀ y, r y n → Der r (γ y) N (insert y P))
      (above : Der r β (insert n N) P) : Der r α N P

/-- h bounds a proof of: for all n, X n. -/
def ProvesTI (r : ℕ → ℕ → Prop) (h : Ordinal.{0}) : Prop :=
  ∀ n, ∃ γ, γ < h ∧ Der r γ ∅ {n}

theorem main :
    (∀ (r : ℕ → ℕ → Prop) [IsWellOrder ℕ r],
      (∀ (h : Ordinal) (n : ℕ), Der r h ∅ {n} → typein r n < ω ^ h) ∧
      (∀ n : ℕ, Der r (2 * typein r n + 2) ∅ {n}) ∧
      (∀ h, ProvesTI r h → type r ≤ ω ^ h) ∧
      (ω ^ type r = type r → IsLeast {h | ProvesTI r h} (type r))) ∧
    (∃ r : ℕ → ℕ → Prop, ∃ _ : IsWellOrder ℕ r, ω ^ type r = type r) := by
  sorry

end OMA.S_mo_474147
