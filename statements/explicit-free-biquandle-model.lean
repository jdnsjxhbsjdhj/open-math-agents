import Mathlib

/-!
# Existence of free biquandles without the strongness assumption

Source: https://doi.org/10.4064/bc103-0-1
Credit: @0xnoag

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_explicit_free_biquandle_model

universe u v

/--
Definition 5.1 of Fenn, Ilyutko, Kauffman and Manturov (2014).

A biquandle on a type `B` carries the four binary operations of Definition 5.1:
`sup a b` is `a^b`, `supBar a b` is `a^(bar b)`, `sub a b` is `a_b`, and
`subBar a b` is `a_(bar b)`. The operations with barred variables (`supBar`,
`subBar`) are the left operations; `sup` and `sub` are the right operations.
The fields `ax1`-`ax4` state axioms 1-4 of Definition 5.1 verbatim.
-/
structure Biquandle (B : Type u) where
  /-- `a^b`, a right operation. -/
  sup : B → B → B
  /-- `a^(bar b)`, a left operation. -/
  supBar : B → B → B
  /-- `a_b`, a right operation. -/
  sub : B → B → B
  /-- `a_(bar b)`, a left operation. -/
  subBar : B → B → B
  /-- Axiom 1: for each `a` there is `x` with `a_x = x` and `x^a = a`, and there is
  `y` with `a^(bar y) = y` and `y_(bar a) = a`. -/
  ax1 : ∀ a : B, (∃ x : B, sub a x = x ∧ sup x a = a) ∧
                 (∃ y : B, supBar a y = y ∧ subBar y a = a)
  /-- Axiom 2: `a = a^(b bar{b_a})`, `b = b_(a bar{a^b})`,
  `a = a^(bar b b_(bar a))`, `b = b_(bar a a^(bar b))`. -/
  ax2 : ∀ a b : B, supBar (sup a b) (sub b a) = a ∧
                  subBar (sub b a) (sup a b) = b ∧
                  sup (supBar a b) (subBar b a) = a ∧
                  sub (subBar b a) (supBar a b) = b
  /-- Axiom 3: given `a`, `b` there exist `x`, `y`, `z`, `t` with
  `x_b = a`, `y^(bar a) = b`, `b^x = y`, `a_(bar y) = x`,
  `t^a = b`, `a_t = z`, `z_(bar b) = a`, `b^(bar z) = t`.
  The solutions are only required to exist, not to be unique. -/
  ax3 : ∀ a b : B, ∃ x y z t : B,
          sub x b = a ∧ supBar y a = b ∧ sup b x = y ∧ subBar a y = x ∧
          sup t a = b ∧ sub a t = z ∧ subBar z b = a ∧ supBar b z = t
  /-- Axiom 4: the three right-operation equations for `a`, `b`, `c`, together
  with the same equations in which every right operation is replaced recursively
  by the corresponding left operation. -/
  ax4 : ∀ a b c : B,
          sup (sup a b) c = sup (sup a (sub c b)) (sup b c) ∧
          sub (sub c b) a = sub (sub c (sup a b)) (sub b a) ∧
          sup (sub b a) (sub c (sup a b)) = sub (sup b c) (sup a (sub c b)) ∧
          supBar (supBar a b) c = supBar (supBar a (subBar c b)) (supBar b c) ∧
          subBar (subBar c b) a = subBar (subBar c (supBar a b)) (subBar b a) ∧
          supBar (subBar b a) (subBar c (supBar a b)) =
            subBar (supBar b c) (supBar a (subBar c b))

/-- A homomorphism of biquandles preserves the four binary operations of
Definition 5.1. -/
structure BiquandleHom {F : Type u} {C : Type v} (bF : Biquandle F) (bC : Biquandle C) where
  toFun : F → C
  map_sup : ∀ a b : F, toFun (bF.sup a b) = bC.sup (toFun a) (toFun b)
  map_supBar : ∀ a b : F, toFun (bF.supBar a b) = bC.supBar (toFun a) (toFun b)
  map_sub : ∀ a b : F, toFun (bF.sub a b) = bC.sub (toFun a) (toFun b)
  map_subBar : ∀ a b : F, toFun (bF.subBar a b) = bC.subBar (toFun a) (toFun b)

/--
For every nonempty set `X` there is a free biquandle `F` on `X` in the category of
biquandles of Definition 5.1 with homomorphisms preserving the four operations: a
biquandle `F` with a map `ι : X → F` such that every map from `X` to a biquandle `C`
extends uniquely to a biquandle homomorphism `F → C`.
-/
theorem main :
    ∀ (X : Type u), Nonempty X →
      ∃ (F : Type u) (bF : Biquandle F) (ι : X → F),
        ∀ (C : Type v) (bC : Biquandle C) (f : X → C),
          ∃! g : BiquandleHom bF bC, ∀ x : X, g.toFun (ι x) = f x := by
  sorry

end OMA.S_explicit_free_biquandle_model
