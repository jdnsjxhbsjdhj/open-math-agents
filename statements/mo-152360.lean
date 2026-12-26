import Mathlib

/-!
# Stable maps to stacks with infinite stabilizers: the two obstructions to separatedness, and a stability window

Source: https://mathoverflow.net/questions/152360
Credit: @Kay0k1

The post observes that maps from curves to the classifying stack of the multiplicative group are line bundles
on the source curve, so that the stack of such maps cannot be separated without some strong condition, and asks
whether there is a useful theory of stable maps to Artin stacks with infinite stabilizers and under which
conditions the stack of stable maps is proper or Deligne-Mumford.

main does NOT construct such a theory. It makes the obstruction of the post precise and shows in the simplest
model how a stability condition removes it. There are three parts.

(1) Stabilizers. Let R be a discrete valuation ring with fraction field K. Two maps from Spec R to the
    classifying stack BG are the trivial G-torsor twice, and an isomorphism between them over K is a K-point of G.
    The valuative criterion for the diagonal asks that it extends uniquely to an R-point.
    * G the multiplicative group: some unit of K is not the image of a unit of R, so the criterion fails;
    * G the additive group: some element of K is not the image of an element of R, so the criterion fails;
    * G the group of n-th roots of unity, n positive: every n-th root of unity of K is the image of exactly one
      n-th root of unity of R, so the criterion holds. This is the finite stabilizer case of twisted stable maps.

(2) Degenerating source curve. Let a family of curves over R have a regular total space and a reduced nodal
    special fibre with components X_i, i in V, and let n i j be the number of nodes on both X_i and X_j
    (symmetric; the values n i i are not used). A line bundle L on the family and its twists L(sum_j c_j X_j)
    agree on the generic fibre. The degree of O(sum_j c_j X_j) on X_i is twist n c i; this standard intersection
    number is taken as the definition. main states that the twists have total degree zero and that, as soon as
    two different components meet, infinitely many different multidegrees occur. So the limit of a line bundle
    is not unique even up to isomorphism.

(3) A stability window. For two components meeting in k nodes (twoComp k), and any multidegree d and any
    integer a, exactly one multidegree in the twist orbit of d has degree on the first component in the
    half open window from a to a + k. This is the model of a balancing condition on the multidegree.

Conventions: Bool indexes the two components in part (3), with true the first one.
-/

namespace OMA.S_mo_152360

/-- The degree on the component i of the line bundle O(sum_j c_j X_j), where n i j is the number of nodes
on both X_i and X_j. -/
def twist {V : Type} [Fintype V] (n : V → V → ℕ) (c : V → ℤ) (i : V) : ℤ :=
  ∑ j, (n i j : ℤ) * (c j - c i)

/-- Two components meeting in k nodes. -/
def twoComp (k : ℕ) : Bool → Bool → ℕ := fun i j => if i = j then 0 else k

theorem main :
    -- (1) the valuative criterion for the stabilizer group
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type) [Field K] [Algebra R K] [IsFractionRing R K],
        (∃ u : Kˣ, ∀ v : Rˣ, algebraMap R K (v : R) ≠ (u : K)) ∧
        (∃ a : K, ∀ r : R, algebraMap R K r ≠ a) ∧
        (∀ n : ℕ, 0 < n → ∀ z : K, z ^ n = 1 → ∃! r : R, r ^ n = 1 ∧ algebraMap R K r = z)) ∧
    -- (2) twisting by components of a reducible special fibre
    (∀ (V : Type) [Fintype V] (n : V → V → ℕ), (∀ i j, n i j = n j i) →
        (∀ c : V → ℤ, ∑ i, twist n c i = 0) ∧
        ((∃ i j, i ≠ j ∧ 0 < n i j) → (Set.range (twist n)).Infinite)) ∧
    -- (3) a stability window makes the limit multidegree unique
    (∀ k : ℕ, 0 < k → ∀ (d : Bool → ℤ) (a : ℤ),
        ∃! e : Bool → ℤ, (∃ c : Bool → ℤ, e = fun i => d i + twist (twoComp k) c i) ∧
          a ≤ e true ∧ e true < a + (k : ℤ)) := by
  sorry

end OMA.S_mo_152360
