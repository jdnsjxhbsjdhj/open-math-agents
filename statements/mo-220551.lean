import Mathlib

/-!
# Repeat points and Radin forcing: all repeat points give the same forcing

Source: https://mathoverflow.net/questions/220551
Credit: @Kay0k1

The post sketches a proof of the consistency of ZF + DC + the club filter on ω₁ is an ultrafilter:
take a coherent measure sequence U with κ⁺ many repeat points η_ν, and at stage ν force with the
Radin poset of U restricted to η_ν, hoping that each subset of κ is decided by some Radin club. The
theorem is about the ground model combinatorics of this plan.

* `System`: S is the set of points (the measure sequences below κ). Each point s has an ordinal
  `ord s`, a length and measures `ms s β` for β < `len s`.
* `Meas U lam A`: A is in U β for all β < lam, i.e. A is in the intersection of the sequence.
* `Coherent`: ord is bounded by κ, each U α concentrates on points with large ord, and if A is in
  U β for all β < α, then U α-almost every point s has A in the intersection of its own sequence.
  This is what [id] = U restricted to α in the ultrapower by U α gives.
* `Repeat U lam γ`: γ is a repeat point of the sequence U of length lam, as in the post.
* `Cond` and `Le`: the conditions and the order of the Radin poset, as in the post. The last pair of
  a condition is (U, top), and `lower` lists the other pairs.

The theorem, for coherent U of length lam:
1. every ordinal between a repeat point and lam is a repeat point;
2. if η is a repeat point then γ < η is a repeat point of U restricted to η iff it is one of U;
3. if the cofinality of lam is larger than the number of subsets of S, all γ from some point on are
   repeat points;
4. if η is a repeat point, the Radin posets of U restricted to η and of U are isomorphic, by a map
   which changes neither the lower part nor the top set of a condition;
5. if A is in the intersection of U, then below every condition there is one forcing all points
   added above its lower part to be in A;
6. if A is not in the intersection of U, then every condition has, for each ξ < κ, an extension with a
   point s outside A and ord s > ξ.
-/

namespace OMA.S_mo_220551

open Cardinal

structure System where
  S : Type
  ord : S → Ordinal.{0}
  len : S → Ordinal.{0}
  ms : S → Ordinal.{0} → Ultrafilter S

variable (R : System)

/-- A belongs to all measures of the sequence U of length lam. -/
def Meas {S : Type} (U : Ordinal.{0} → Ultrafilter S) (lam : Ordinal.{0}) (A : Set S) : Prop :=
  ∀ β < lam, A ∈ U β

structure Coherent (κ : Ordinal.{0}) (U : Ordinal.{0} → Ultrafilter R.S) (lam : Ordinal.{0}) :
    Prop where
  bdd : ∀ s, R.ord s < κ
  large : ∀ α < lam, ∀ ξ < κ, {s | ξ < R.ord s} ∈ U α
  coh : ∀ α < lam, ∀ A, Meas U α A → {s | Meas (R.ms s) (R.len s) A} ∈ U α

/-- γ is a repeat point of the sequence U of length lam. -/
def Repeat {S : Type} (U : Ordinal.{0} → Ultrafilter S) (lam γ : Ordinal.{0}) : Prop :=
  γ < lam ∧ ∀ A, ∀ β < lam, A ∈ U β → ∃ γ' < γ, A ∈ U γ'

/-- Conditions of the Radin poset of the sequence U of length lam. -/
structure Cond (U : Ordinal.{0} → Ultrafilter R.S) (lam : Ordinal.{0}) where
  lower : List (R.S × Set R.S)
  top : Set R.S
  sorted : lower.Pairwise fun a b => R.ord a.1 < R.ord b.1
  meas : ∀ a ∈ lower, Meas (R.ms a.1) (R.len a.1) a.2
  meas_top : Meas U lam top

variable {R}

/-- p is stronger than q. -/
def Le {U : Ordinal.{0} → Ultrafilter R.S} {lam : Ordinal.{0}} (p q : Cond R U lam) : Prop :=
  (∀ b ∈ q.lower, ∃ A ⊆ b.2, (b.1, A) ∈ p.lower) ∧ p.top ⊆ q.top ∧
  ∀ a ∈ p.lower, (∀ b ∈ q.lower, b.1 ≠ a.1) →
    (∃ b ∈ q.lower, R.ord a.1 < R.ord b.1 ∧
      (∀ c ∈ q.lower, R.ord a.1 < R.ord c.1 → R.ord b.1 ≤ R.ord c.1) ∧ a.1 ∈ b.2 ∧ a.2 ⊆ b.2) ∨
    ((∀ c ∈ q.lower, ¬ R.ord a.1 < R.ord c.1) ∧ a.1 ∈ q.top ∧ a.2 ⊆ q.top)

theorem main :
    ∀ (R : System) (κ lam : Ordinal.{0}) (U : Ordinal.{0} → Ultrafilter R.S), Coherent R κ U lam →
      (∀ γ δ, Repeat U lam γ → γ ≤ δ → δ < lam → Repeat U lam δ) ∧
      (∀ η, Repeat U lam η → ∀ γ < η, (Repeat U η γ ↔ Repeat U lam γ)) ∧
      (#(Set R.S) < lam.cof → ∃ γ < lam, ∀ δ, γ ≤ δ → δ < lam → Repeat U lam δ) ∧
      (∀ η, Repeat U lam η → ∃ e : Cond R U η ≃ Cond R U lam,
        (∀ p, (e p).lower = p.lower ∧ (e p).top = p.top) ∧ ∀ p q, Le (e p) (e q) ↔ Le p q) ∧
      (∀ A, Meas U lam A → ∀ p : Cond R U lam, ∃ q, Le q p ∧ q.lower = p.lower ∧
        ∀ r, Le r q → ∀ a ∈ r.lower, (∀ b ∈ q.lower, R.ord b.1 < R.ord a.1) → a.1 ∈ A) ∧
      (∀ A, ¬ Meas U lam A → ∀ p : Cond R U lam, ∀ ξ < κ, ∃ q, Le q p ∧
        ∃ a ∈ q.lower, ξ < R.ord a.1 ∧ a.1 ∉ A) := by
  sorry

end OMA.S_mo_220551
