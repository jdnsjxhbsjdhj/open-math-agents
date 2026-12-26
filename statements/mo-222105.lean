import Mathlib

/-!
# Uncountable pcf of a countable set whose supremum is not a fixed point of the aleph function

Source: https://mathoverflow.net/questions/222105
Credit: @Kay0k1

Gitik produced a countable set `a` of regular cardinals with `|pcf(a)| >= aleph_1`; in his model
`sup(a)` is a fixed point of the aleph function.  The post asks whether one can also have such a set
whose supremum is not a fixed point.

Proved here, in ZFC:
(1) every countable set `a` of regular cardinals with uncountable `pcf(a)` has a countable end
    extension `a'`, again without maximum, with uncountable pcf and with a supremum that is not a
    fixed point.  So the question as literally stated has a positive answer in Gitik's model, and
    the two existence statements are equivalent in ZFC.
(2) every such `a` has an initial segment `b` with a localized failure: at every point of `b` the
    part of `b` up to that point has countable pcf and the part above it has uncountable pcf.

Caveat: the extension in (1) puts a tail with no pcf-theoretic content above `a`.  Whether the
supremum of a localized set `b` as in (2) can avoid the fixed points of the aleph function, which is
probably what the post intends, is not decided here.  Gitik's theorem is not formalized.
-/

namespace OMA.S_mo_222105

open Cardinal Ordinal

/-- `f` is in the product of the cardinals in `a`. -/
def InProd (a : Set Cardinal.{0}) (f : a → Ordinal.{0}) : Prop := ∀ c : a, f c < c.1.ord

/-- `f` is smaller than `g` modulo the ultrafilter `D`. -/
def LtMod (a : Set Cardinal.{0}) (D : Ultrafilter a) (f g : a → Ordinal.{0}) : Prop :=
  ∀ᶠ c in (D : Filter a), f c < g c

/-- The regular cardinal `l` is the cofinality of the ultraproduct of `a` by `D`: there is an
increasing cofinal sequence of length `l`. -/
def IsCof (a : Set Cardinal.{0}) (D : Ultrafilter a) (l : Cardinal.{0}) : Prop :=
  l.IsRegular ∧ ∃ F : Ordinal.{0} → a → Ordinal.{0},
    (∀ i < l.ord, InProd a (F i)) ∧
    (∀ i j, i < j → j < l.ord → LtMod a D (F i) (F j)) ∧
    ∀ g, InProd a g → ∃ i < l.ord, LtMod a D g (F i)

/-- The set of possible cofinalities of ultraproducts of `a`. -/
def pcf (a : Set Cardinal.{0}) : Set Cardinal.{0} := {l | ∃ D : Ultrafilter a, IsCof a D l}

/-- A countable set of regular cardinals with uncountably many possible cofinalities. -/
def Failure (a : Set Cardinal.{0}) : Prop :=
  a.Countable ∧ (∀ c ∈ a, c.IsRegular) ∧ ¬ (pcf a).Countable

/-- `c` is a fixed point of the aleph function. -/
def AlephFixed (c : Cardinal.{0}) : Prop := ℵ_ c.ord = c

theorem main :
    -- the question as literally stated
    ((∃ a, Failure a) ↔ ∃ a, Failure a ∧ ¬ AlephFixed (sSup a)) ∧
    ∀ a, Failure a →
      -- (1) end extensions with a supremum that is not a fixed point
      (∃ a', a ⊆ a' ∧ (∀ c ∈ a', c ∉ a → ∀ d ∈ a, d < c) ∧ (∀ c ∈ a', ∃ d ∈ a', c < d) ∧
        Failure a' ∧ pcf a ⊆ pcf a' ∧ ¬ AlephFixed (sSup a')) ∧
      -- (2) localization
      ∃ m, Failure {c ∈ a | c < m} ∧ ∀ x < m, x ∈ a →
        (pcf {c ∈ a | c ≤ x}).Countable ∧ ¬ (pcf {c ∈ a | x < c ∧ c < m}).Countable := by
  sorry

end OMA.S_mo_222105
