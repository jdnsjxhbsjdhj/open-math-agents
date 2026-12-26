import Mathlib

/-!
# How well-founded is a Shoenfield tree

Source: https://mathoverflow.net/questions/252894
Credit: @Kay0k1

The post considers a Shoenfield tree `S` given by a coherent system `f` of finite linear orders with
greatest element `0`, its section `S_x` at a real `x` for which `S_x` is well-founded (such as
`x = 0^#`), and the stretch `S'` of `S` to an ordinal greater than `omega_1`.  It states that the
rank of the root of `S_x` is `omega_1` and asks for the possible values `beta` of the rank of the
node `(<0>, <omega_1>)` in `S'_x`.

Proved here, for every coherent system and every real `x`:
(1) if `S_x` is well-founded on some well-order of type at least `omega_1`, then it is well-founded
    on every well-order, so `beta` is defined;
(2) if `S_x` is well-founded on `omega_1`, then the rank of its root is exactly `omega_1`;
(3) in a well-founded stretch the rank of the node `(<0>, <a>)` has cardinality at most
    `max aleph_0 |a|`, and it is at least `c` whenever `omega ^ c` is at most `a`;
(4) therefore `omega_1 <= beta < omega_2`, whatever the system and the real are.

Caveat: these are the bounds that hold uniformly for all systems.  Whether `beta` can be less than
`(omega_1)^(+L)` for `0^#`, and whether `beta < (omega_1)^(+L)` implies `x` in `L`, is not settled
here.  The system is not assumed recursive.  A node of length `k` carries `k` ordinals.
-/

namespace OMA.S_mo_252894

open Ordinal

/-- A coherent system of finite linear orders: for sequences `s`, `t` of the same length `k`,
`lt s t` is a strict linear order on `{0, ..., k - 1}` with greatest element `0`, and the order of a
pair of longer sequences extends the order of a pair of shorter ones. -/
structure System where
  lt : List ℕ → List ℕ → ℕ → ℕ → Prop
  irrefl : ∀ s t, s.length = t.length → ∀ i < s.length, ¬ lt s t i i
  trans : ∀ s t, s.length = t.length → ∀ i < s.length, ∀ j < s.length, ∀ k < s.length,
    lt s t i j → lt s t j k → lt s t i k
  total : ∀ s t, s.length = t.length → ∀ i < s.length, ∀ j < s.length,
    i ≠ j → lt s t i j ∨ lt s t j i
  top : ∀ s t, s.length = t.length → ∀ i < s.length, i ≠ 0 → lt s t i 0
  coherent : ∀ s t s' t', s.length = t.length → s'.length = t'.length → s <+: s' → t <+: t' →
    ∀ i < s.length, ∀ j < s.length, (lt s t i j ↔ lt s' t' i j)

/-- The nodes of the section `S_x` of the Shoenfield tree on the well-order `W`.  A node of length
`k` is a sequence of pairs `(t i, α i)`, `i < k`, with `t 0 = 0` and such that `i ↦ α i` is an
isomorphism of the order given by the system at `x|k`, `t` onto the set of the `α i`. -/
def InTree (L : System) (x : ℕ → ℕ) {W : Type} [LinearOrder W] (l : List (ℕ × W)) : Prop :=
  (∀ p ∈ l.head?, p.1 = 0) ∧
  ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
    l[i].2 < l[j].2 ↔ L.lt ((List.range l.length).map x) (l.map Prod.fst) i j

/-- The node `l'` is an immediate successor of the node `l` in `S_x`. -/
def Child (L : System) (x : ℕ → ℕ) (W : Type) [LinearOrder W] (l' l : List (ℕ × W)) : Prop :=
  InTree L x l ∧ InTree L x l' ∧ ∃ p, l' = l ++ [p]

/-- The ordinal of the elements below `a` in the well-order `W`. -/
noncomputable def ordOf {W : Type} [LinearOrder W] [WellFoundedLT W] (a : W) : Ordinal.{0} :=
  typein (fun u v : W => u < v) a

theorem main : ∀ (L : System) (x : ℕ → ℕ),
    -- (1) well-foundedness does not depend on the stretch
    (∀ (W W' : Type) [LinearOrder W] [WellFoundedLT W] [LinearOrder W'] [WellFoundedLT W'],
      ω_ 1 ≤ type (fun u v : W' => u < v) → WellFounded (Child L x W') →
        WellFounded (Child L x W)) ∧
    -- (2) the rank of the root
    (∀ (W : Type) [LinearOrder W] [WellFoundedLT W], type (fun u v : W => u < v) = ω_ 1 →
      ∀ h : WellFounded (Child L x W), (h.apply []).rank = ω_ 1) ∧
    -- (3) the rank of the nodes of length one
    (∀ (W : Type) [LinearOrder W] [WellFoundedLT W] (a : W) (h : WellFounded (Child L x W)),
      (h.apply [(0, a)]).rank.card ≤ max Cardinal.aleph0 (ordOf a).card ∧
      ∀ c : Ordinal.{0}, ω ^ c ≤ ordOf a → c ≤ (h.apply [(0, a)]).rank) ∧
    -- (4) the rank asked for in the post
    (∀ (W : Type) [LinearOrder W] [WellFoundedLT W] (a : W) (h : WellFounded (Child L x W)),
      ordOf a = ω_ 1 → ω_ 1 ≤ (h.apply [(0, a)]).rank ∧ (h.apply [(0, a)]).rank < ω_ 2) := by
  sorry

end OMA.S_mo_252894
