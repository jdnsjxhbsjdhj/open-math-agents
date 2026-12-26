import Mathlib

/-!
# Side conditions are absorbed by a Laver working part, but not by a Cohen working part

Source: https://mathoverflow.net/questions/338702
Credit: @Kay0k1

Many forcings consist of a Cohen condition (the working part) and a finite family of reals (the side
condition) that the generic real has to respect from now on: it has to dominate them, to be
eventually different from them, to be almost contained in the members of a filter, or to avoid some
members of an almost disjoint family. The post asks what happens if the Cohen part is replaced, for
example, by a Laver tree, and whether the generic real then inherits the minimality, covering or
bounding properties of the working part.

A side condition f forbids at each finite sequence t a set bad f t of next values. Let U be a family
of large sets and I a family of small sets of natural numbers, so that a large set minus a small set
is large. The working part is a tree with a stem in which every node above the stem has a large set
of immediate successors. For U = the infinite sets this is Laver forcing. The theorem says that if all
sets bad f t are small, then the forcing with side conditions is equivalent to the forcing with the
working part alone: the map p to (p, empty) preserves order and incompatibility, and below every
condition (p, F), up to separative equivalence, there is some (q, empty), where q has the same stem
as p. So both forcings have the same generic extensions, and the new real has exactly the properties
of the generic real of the working part. The four examples of the post are covered. For Cohen working
parts the last property fails for every side condition that always forbids something.
-/

namespace OMA.S_mo_338702


/-- `U` is a family of large sets and `I` a family of small sets of natural numbers. -/
structure Sizes (U I : Set (Set ℕ)) : Prop where
  empty_small : ∅ ∈ I
  union_small : ∀ A ∈ I, ∀ B ∈ I, A ∪ B ∈ I
  diff_large : ∀ A ∈ U, ∀ B ∈ I, A \ B ∈ U

/-- A tree of finite sequences with a stem. Every node is comparable with the stem, and every node
that extends the stem has a large set of immediate successors. -/
structure STree (U : Set (Set ℕ)) where
  nodes : Set (List ℕ)
  stem : List ℕ
  stem_mem : stem ∈ nodes
  closed : ∀ t ∈ nodes, ∀ s, s <+: t → s ∈ nodes
  comparable : ∀ t ∈ nodes, t <+: stem ∨ stem <+: t
  large : ∀ t ∈ nodes, stem <+: t → {n | t ++ [n] ∈ nodes} ∈ U

/-- Order on trees: `q` is stronger than `p` if it is a subtree and its stem extends that of `p`. -/
def STree.le {U : Set (Set ℕ)} (q p : STree U) : Prop := q.nodes ⊆ p.nodes ∧ p.stem <+: q.stem

/-- All steps of the finite sequence `s'` after `s` respect the side conditions in `F`. -/
def Respects {Φ : Type} (bad : Φ → List ℕ → Set ℕ) (F : Finset Φ) (s s' : List ℕ) : Prop :=
  ∀ f ∈ F, ∀ t n, s <+: t → t ++ [n] <+: s' → n ∉ bad f t

/-- Order on pairs of a tree and a finite set of side conditions. -/
def pairLe {U : Set (Set ℕ)} {Φ : Type} (bad : Φ → List ℕ → Set ℕ)
    (c d : STree U × Finset Φ) : Prop :=
  c.1.le d.1 ∧ d.2 ⊆ c.2 ∧ Respects bad d.2 d.1.stem c.1.stem

/-- Order on pairs of a Cohen condition and a finite set of side conditions. -/
def cohenLe {Φ : Type} (bad : Φ → List ℕ → Set ℕ) (c d : List ℕ × Finset Φ) : Prop :=
  d.1 <+: c.1 ∧ d.2 ⊆ c.2 ∧ Respects bad d.2 d.1 c.1

/-- `a` and `b` have a common extension. -/
def Compat {P : Type} (le : P → P → Prop) (a b : P) : Prop := ∃ c, le c a ∧ le c b

/-- `a` is below `b` in the separative quotient: every extension of `a` is compatible with `b`. -/
def SepLe {P : Type} (le : P → P → Prop) (a b : P) : Prop := ∀ c, le c a → Compat le c b

/-- `x` is an infinite branch of the tree `p`. -/
def Branch {U : Set (Set ℕ)} (p : STree U) (x : ℕ → ℕ) : Prop :=
  ∀ k, List.ofFn (fun i : Fin k => x i) ∈ p.nodes

theorem main :
    (∀ (U I : Set (Set ℕ)), Sizes U I → ∀ (Φ : Type) (bad : Φ → List ℕ → Set ℕ),
      (∀ f t, bad f t ∈ I) →
      -- both relations are preorders
      ((∀ c : STree U × Finset Φ, pairLe bad c c) ∧
        ∀ c d e : STree U × Finset Φ, pairLe bad c d → pairLe bad d e → pairLe bad c e) ∧
      -- the map from trees to pairs preserves order and incompatibility
      (∀ p q : STree U, q.le p ↔ pairLe bad (q, ∅) (p, ∅)) ∧
      (∀ p q : STree U, Compat (pairLe bad) (p, ∅) (q, ∅) → Compat STree.le p q) ∧
      -- it is dense in the separative quotient, and branches respect the side conditions
      ∀ (p : STree U) (F : Finset Φ), ∃ q : STree U, q.le p ∧ q.stem = p.stem ∧
        SepLe (pairLe bad) (q, ∅) (p, F) ∧
        ∀ x, Branch q x → ∀ f ∈ F, ∀ k, p.stem.length ≤ k →
          x k ∉ bad f (List.ofFn fun i : Fin k => x i)) ∧
    -- the hypotheses hold for Laver trees with dominating and eventually different reals,
    Sizes {A | A.Infinite} {A | A.Finite} ∧
    (∀ (f : ℕ → ℕ) (t : List ℕ), {n | n < f t.length} ∈ {A : Set ℕ | A.Finite}) ∧
    (∀ (f : ℕ → ℕ) (t : List ℕ), {n | n = f t.length} ∈ {A : Set ℕ | A.Finite}) ∧
    -- for trees that branch into a filter, with pseudo-intersections of the filter,
    (∀ G : Filter ℕ, Sizes {A | A ∈ G} {A | Aᶜ ∈ G} ∧ ∀ A ∈ G, Aᶜ ∈ {B : Set ℕ | Bᶜ ∈ G}) ∧
    -- and for trees that branch into positive sets for the ideal generated by a family of sets
    (∀ (J : Type) (a : J → Set ℕ), Sizes {A | ¬ ∃ s : Finset J, (A \ ⋃ i ∈ s, a i).Finite}
      {A | ∃ s : Finset J, (A \ ⋃ i ∈ s, a i).Finite}) ∧
    -- a Cohen working part does not absorb any side condition that always forbids something
    (∀ (Φ : Type) (bad : Φ → List ℕ → Set ℕ) (f : Φ), (∀ t, (bad f t).Nonempty) →
      ∀ s s' : List ℕ, ¬ SepLe (cohenLe bad) (s', ∅) (s, {f})) := by
  sorry

end OMA.S_mo_338702
