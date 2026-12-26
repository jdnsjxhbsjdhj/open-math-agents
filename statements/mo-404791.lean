import Mathlib

/-!
# Priority Method Framework: True Path Theorem, Finite-Injury Meta-Theorem, and Simple-Set Construction

Source: https://mathoverflow.net/questions/404791

In connection with Manuel Lerman's *A Framework for Priority Arguments*, we formalize three
foundational abstract "black-box" theorems underlying tree-of-strategies and finite-injury
priority constructions of c.e. sets and degrees:
1. **True Path Theorem (Tree of Strategies)**:
   For any branching bound `d : ℕ` and any sequence of stage approximations
   `δ : ℕ → ℕ → Fin (d + 1)`, there exists a unique true path `f : ℕ → Fin (d + 1)` whose every
   finite prefix `f|_n` is visited infinitely often and such that `δ s` eventually stays at or to
   the right of `f|_n` in lexicographic order.
2. **Abstract Finite-Injury Priority & Restraint Preservation Meta-Theorem**:
   Given a stage-by-stage monotone enumeration `A : ℕ → Finset ℕ`, action schedule
   `acted : ℕ → Option ℕ`, and restraint function `r : ℕ → ℕ → ℕ` obeying local finiteness under
   higher-priority quiescence, restraint respect by lower-priority actions, and restraint
   stability, every requirement acts only finitely often, and every restraint `r i s` stabilizes
   with permanent preservation of `A` below `r i S`.
3. **Finite-Injury Priority Construction of a Simple-Type Set**:
   For any monotone stage-by-stage enumeration `W : ℕ → ℕ → Finset ℕ`, there exists a monotone
   enumeration `A : ℕ → Finset ℕ` that intersects every infinite `⋃ s, W e s` while keeping
   `(A s ∩ Finset.range (2 * n)).card ≤ n` for all `n, s` (so the complement `(⋃ s, A s)ᶜ` is
   infinite).
-/

namespace OMA.S_mo_404791

/-- `f` is a true path for the stage approximations `δ : ℕ → ℕ → Fin (d + 1)`:
every prefix `f|_n` is visited infinitely often, and `δ s` eventually never visits any node
strictly to the left of `f|_n`. -/
def IsTruePath {d : ℕ} (δ : ℕ → ℕ → Fin (d + 1)) (f : ℕ → Fin (d + 1)) : Prop :=
  (∀ n S : ℕ, ∃ s ≥ S, ∀ i < n, δ s i = f i) ∧
  (∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ j < n, (∀ i < j, δ s i = f i) → f j ≤ δ s j)

/-- Main theorem: existence and uniqueness of the true path on any finitely branching priority
tree, stabilization and restraint preservation for abstract finite-injury priority constructions,
and existence of a monotone simple-type set construction meeting every infinite `W_e` with
bounded initial density. -/
theorem main :
    (∀ (d : ℕ) (δ : ℕ → ℕ → Fin (d + 1)), ∃! f : ℕ → Fin (d + 1), IsTruePath δ f) ∧
    (∀ (A : ℕ → Finset ℕ) (acted : ℕ → Option ℕ) (r : ℕ → ℕ → ℕ),
      (∀ s, A s ⊆ A (s + 1)) →
      (∀ e s₀, (∀ s ≥ s₀, ∀ e' < e, acted s ≠ some e') → Set.Finite {s | acted s = some e}) →
      (∀ s x, x ∈ A (s + 1) → x ∉ A s → ∃ e, acted s = some e ∧ ∀ i < e, r i s ≤ x) →
      (∀ i s, (∀ e ≤ i, acted s ≠ some e) → r i (s + 1) = r i s) →
      (∀ e, Set.Finite {s | acted s = some e}) ∧
      (∀ i, ∃ S, (∀ s ≥ S, ∀ e ≤ i, acted s ≠ some e) ∧
        (∀ s ≥ S, r i s = r i S) ∧
        (∀ s ≥ S, ∀ x < r i S, x ∈ A s ↔ x ∈ A S))) ∧
    (∀ (W : ℕ → ℕ → Finset ℕ),
      (∀ e s, W e s ⊆ W e (s + 1)) →
      ∃ A : ℕ → Finset ℕ,
        (∀ s, A s ⊆ A (s + 1)) ∧
        (∀ e, Set.Infinite (⋃ s, (W e s : Set ℕ)) → ∃ s x, x ∈ W e s ∧ x ∈ A s) ∧
        (∀ n s, (A s ∩ Finset.range (2 * n)).card ≤ n) ∧
        Set.Infinite (⋃ s, (A s : Set ℕ))ᶜ) := by
  sorry

end OMA.S_mo_404791
