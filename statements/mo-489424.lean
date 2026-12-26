import Mathlib

/-!
# Ultrametric Ball Covers and Overconvergent (Dagger) Tate Series

Source: https://mathoverflow.net/q/489424 (question body).

The question asks whether every affinoid space `X` over a non-Archimedean
complete field `k` admits a finite cover by affinoid domains `X_i`, each
isomorphic to an affinoid domain of a boundaryless space (equivalently, each
`O(X_i)` is the completion of a dagger-affinoid algebra).

We formalize the core non-Archimedean geometry of affinoid ball covers and
the convergence inclusion for dagger-affinoid (overconvergent) series:
1. Ultrametric geometry (for any additive group with a non-Archimedean norm
   `‖x + y‖ ≤ max ‖x‖ ‖y‖` and `‖-x‖ = ‖x‖`, e.g., any `NormedField` with
   `IsUltrametricDist`):
   (a) Isosceles triangle principle: `‖x‖ < ‖y‖ → ‖x + y‖ = ‖y‖`.
   (b) Every point of a closed ball `B̄(a, r) = { x | ‖x - a‖ ≤ r }` is a center:
       `b ∈ B̄(a, r) → B̄(b, r) = B̄(a, r)`.
   (c) Two intersecting closed balls are nested: if `r ≤ s` and
       `(B̄(a, r) ∩ B̄(b, s)).Nonempty`, then `B̄(a, r) ⊆ B̄(b, s)`.
   (d) Every closed ball of positive radius is clopen (both open and closed).
2. Overconvergent (dagger) convergence inclusion: if a coefficient-norm sequence
   `a : ℕ → ℝ` satisfies `0 ≤ a m` and `∃ ρ > 1, Tendsto (fun m => a m * ρ^m) atTop (nhds 0)`
   (the dagger-affinoid growth condition), then `Tendsto a atTop (nhds 0)`
   (Tate-affinoid convergence); and the dagger-affinoid predicate is closed
   under pointwise addition and nonnegative scalar multiplication.
3. Finite cover refinement cardinality: if `X = ⋃ i ∈ s, A i` and each `A i`
   is covered by a finite family `B i t_i` indexed by `t : Finset β`, then `X`
   is covered by the finite indexed union over `s.sigma t` with cardinality
   `∑ i ∈ s, (t i).card`.

Not stated: Berkovich analytic spaces, boundarylessness, Krasner's lemma,
Elkik's algebraization theorem, and dagger-affinoid algebra completions
(Grosse-Kloenne).

Credit: @yhay81
-/

namespace OMA.S_mo_489424

universe u v w

/-- Closed metric ball `{ x | ‖x - a‖ ≤ r }` in a normed additive commutative group. -/
def cball {E : Type u} [NormedAddCommGroup E] (a : E) (r : ℝ) : Set E :=
  { x | ‖x - a‖ ≤ r }

/-- Dagger (overconvergent) decay predicate for coefficient norms `a : ℕ → ℝ`. -/
def IsDaggerSeq (a : ℕ → ℝ) : Prop :=
  (∀ m, 0 ≤ a m) ∧ ∃ ρ : ℝ, 1 < ρ ∧ Filter.Tendsto (fun m => a m * ρ ^ m) Filter.atTop (nhds 0)

theorem main : (∀ (E : Type u) [NormedAddCommGroup E] [IsUltrametricDist E] (a b x y : E) (r s : ℝ), (‖x‖ < ‖y‖ → ‖x + y‖ = ‖y‖) ∧ (b ∈ cball a r → cball b r = cball a r) ∧ (r ≤ s → (cball a r ∩ cball b s).Nonempty → cball a r ⊆ cball b s) ∧ (0 < r → IsClopen (cball a r))) ∧ (∀ a b : ℕ → ℝ, (IsDaggerSeq a → Filter.Tendsto a Filter.atTop (nhds 0)) ∧ (IsDaggerSeq a → IsDaggerSeq b → IsDaggerSeq (fun m => a m + b m)) ∧ (∀ c : ℝ, 0 ≤ c → IsDaggerSeq a → IsDaggerSeq (fun m => c * a m))) ∧ (∀ (X : Type u) (α : Type v) (β : Type w) (s : Finset α) (t : α → Finset β) (A : α → Set X) (B : α → β → Set X), (∀ i ∈ s, A i ⊆ ⋃ j ∈ t i, B i j) → (⋃ i ∈ s, A i) ⊆ ⋃ p ∈ s.sigma t, B p.1 p.2 ∧ (s.sigma t).card = ∑ i ∈ s, (t i).card) := by sorry

end OMA.S_mo_489424
