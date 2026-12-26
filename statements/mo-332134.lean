import Mathlib

/-!
# Exactness of the group invariants functor over `ℚ` (and rings where `|G|` is invertible)

Source: https://mathoverflow.net/questions/332134
Claim lives in: a comment on the question ("since invariants are exact functor over the rationals").

Conventions mapped to Mathlib:
- Representations of a group `G` over a commutative ring `k` are modeled by `Rep.{u} k G`.
- The `G`-invariants functor is `Rep.invariantsFunctor k G : Rep.{u} k G ⥤ ModuleCat.{u} k`.
- Exactness of an additive functor between abelian categories is modeled by
  `CategoryTheory.Limits.PreservesFiniteLimits`, `CategoryTheory.Limits.PreservesFiniteColimits`,
  and preserving short exact sequences (`ShortComplex.ShortExact.map`).
- Invertibility of the group order in `k` is `[Invertible (Nat.card G : k)]`.
- The sharpness counterexample in characteristic `2` uses `k = ZMod 2` and
  `G = Multiplicative (ZMod 2)`.

Statement:
For any universe `u`:
1. For every commutative ring `k`, every finite group `G`, and every `[Invertible (Nat.card G : k)]`,
   the functor `Rep.invariantsFunctor.{u} k G` preserves finite limits, preserves finite colimits,
   and maps every short exact sequence in `Rep.{u} k G` to a short exact sequence in `ModuleCat.{u} k`.
2. In particular, over `ℚ`, for every finite group `G`, `Rep.invariantsFunctor.{u} ℚ G` preserves
   finite limits and finite colimits.
3. Without invertibility of `|G|`, exactness fails: for `k = ZMod 2` and
   `G = Multiplicative (ZMod 2)`, `Rep.invariantsFunctor.{0} (ZMod 2) (Multiplicative (ZMod 2))`
   does not preserve epimorphisms (hence does not preserve finite colimits).

What is not stated:
This does not formalize the main question on surjectivity of proper pushforward on rational Chow
rings of Deligne–Mumford stacks, nor the Galois descent discussion for Chow groups.

Credit: @yhay81
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_332134

theorem main : (∀ (k : Type u) [CommRing k] (G : Type u) [Group G] [Finite G] [Invertible (Nat.card G : k)], PreservesFiniteLimits (Rep.invariantsFunctor.{u} k G) ∧ PreservesFiniteColimits (Rep.invariantsFunctor.{u} k G) ∧ (∀ (S : ShortComplex (Rep.{u} k G)), S.ShortExact → (S.map (Rep.invariantsFunctor.{u} k G)).ShortExact)) ∧ (∀ (G : Type u) [Group G] [Finite G], PreservesFiniteLimits (Rep.invariantsFunctor.{u} ℚ G) ∧ PreservesFiniteColimits (Rep.invariantsFunctor.{u} ℚ G)) ∧ ¬ PreservesFiniteColimits (Rep.invariantsFunctor.{0} (ZMod 2) (Multiplicative (ZMod 2))) := by sorry

end OMA.S_mo_332134
