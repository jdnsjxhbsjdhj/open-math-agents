import Mathlib

/-!
# The poset of robust trees: pruning, antichains, and the collapse of the first uncountable cardinal

Source: https://mathoverflow.net/questions/288884
Credit: @Kay0k1

The post defines the poset of robust trees of finite sequences of reals from [0,1], ordered by inclusion, and
uses it to build omega-models in which ADS fails. It asks for known facts about this poset.

Part 1 is the pruning step used in the post: deleting the nodes which enter an open set V of measure
delta < epsilon above the stem of an epsilon-robust tree leaves an (epsilon - delta)-robust tree with the same stem.
Part 2: any condition with stem s has an extension with the same stem s none of whose nodes takes a value in a
given null set N at a place beyond s. So the generic sequence of ground model reals leaves every ground model null
set after finitely many terms. In particular no countable set of the ground model contains
its range, so the poset is not proper.
Part 3: there is an antichain of size continuum consisting of conditions with empty stem, so the poset is
far from being ccc, and equal stems do not give compatible conditions.
Part 4: under CH the poset collapses the first uncountable cardinal: for a suitable e from the reals
to the ordinals below aleph_1, the values of e along the generic sequence are unbounded.

Conventions. Nodes are lists of reals. A stem is a longest node comparable with every node. Open subsets of
[0,1] are traces of open sets of reals, and epsilon ranges over positive extended reals. Trees are arbitrary sets of nodes, as in
the basic definition of the post.
Scope: the reverse mathematics of the models built from stable names is not treated.
-/

namespace OMA.S_mo_288884

open MeasureTheory Set

/-- The sequence of the first n values of f. -/
def res (f : ℕ → ℝ) (n : ℕ) : List ℝ := (List.range n).map f

/-- Nonempty trees of finite sequences from [0,1] with no dead ends. -/
structure IsTree (T : Set (List ℝ)) : Prop where
  nonempty : T.Nonempty
  prefixes : ∀ σ ∈ T, ∀ τ, τ <+: σ → τ ∈ T
  values : ∀ σ ∈ T, ∀ r ∈ σ, r ∈ Icc (0 : ℝ) 1
  extend : ∀ σ ∈ T, ∃ r, σ ++ [r] ∈ T

/-- The node s is the stem of T: the longest node comparable with all nodes. -/
def IsStem (T : Set (List ℝ)) (s : List ℝ) : Prop :=
  s ∈ T ∧ (∀ σ ∈ T, σ <+: s ∨ s <+: σ) ∧ ∀ t ∈ T, (∀ σ ∈ T, σ <+: t ∨ t <+: σ) → t <+: s

/-- Every node above s can be continued to a path avoiding any given open set of measure below ε. -/
def Avoids (ε : ENNReal) (T : Set (List ℝ)) (s : List ℝ) : Prop :=
  ∀ σ ∈ T, s <+: σ → ∀ U : Set ℝ, IsOpen U → volume (U ∩ Icc 0 1) < ε →
    ∃ f : ℕ → ℝ, (∀ n, res f n ∈ T) ∧ res f σ.length = σ ∧ ∀ k, σ.length ≤ k → f k ∉ U

/-- The ε-robust trees of the post. -/
def EpsRobust (ε : ENNReal) (T : Set (List ℝ)) : Prop :=
  0 < ε ∧ IsTree T ∧ (∀ σ ∈ T, σ.Nodup) ∧ ∃ s, IsStem T s ∧ Avoids ε T s

/-- Robust trees: the conditions of the forcing. -/
def Robust (T : Set (List ℝ)) : Prop := ∃ ε, EpsRobust ε T

/-- The nodes of T which take no value in V at places beyond the length of s. -/
def Prune (T : Set (List ℝ)) (s : List ℝ) (V : Set ℝ) : Set (List ℝ) :=
  {σ | σ ∈ T ∧ ∀ k (h : k < σ.length), s.length ≤ k → σ[k] ∉ V}

theorem main :
    (∀ (T : Set (List ℝ)) (ε : ENNReal) (s : List ℝ) (V : Set ℝ), EpsRobust ε T → IsStem T s →
      IsOpen V → volume (V ∩ Icc 0 1) < ε →
        EpsRobust (ε - volume (V ∩ Icc 0 1)) (Prune T s V) ∧ IsStem (Prune T s V) s) ∧
    (∀ (T : Set (List ℝ)) (s : List ℝ) (N : Set ℝ), Robust T → IsStem T s → volume N = 0 →
      ∃ T' ⊆ T, Robust T' ∧ IsStem T' s ∧
        ∀ σ ∈ T', ∀ k (h : k < σ.length), s.length ≤ k → σ[k] ∉ N) ∧
    (∃ A : (ℕ → Bool) → Set (List ℝ), (∀ x, Robust (A x) ∧ IsStem (A x) []) ∧
      ∀ x y, x ≠ y → ¬ ∃ T, Robust T ∧ T ⊆ A x ∧ T ⊆ A y) ∧
    (Cardinal.continuum.{0} = Cardinal.aleph 1 →
      ∃ e : ℝ → (Cardinal.aleph.{0} 1).ord.ToType, ∀ T, Robust T → ∀ a,
        ∃ T' ⊆ T, Robust T' ∧ ∃ s, IsStem T' s ∧ ∃ k, ∃ h : k < s.length, a < e s[k]) := by
  sorry

end OMA.S_mo_288884
