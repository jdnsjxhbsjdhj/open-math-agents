import Mathlib

/-!
# The Krasnoselskii genus as a covering number, the analogue of the Lusternik-Schnirelmann category

Source: https://mathoverflow.net/questions/466391

The post recalls the motivation of the Lusternik-Schnirelmann category by critical points: the gradient flow of a
function with k critical points covers the manifold by k open contractible sets B_i (the points that the flow brings
near the i-th critical point), so the least number of such sets bounds the number of critical points from below.
It asks for a motivation of the same kind for the Krasnoselskii genus of a symmetric set X in R^N without 0, the
least k with an odd continuous map from X to R^k without zeros.

`GenusLE X k` says that the genus of X is at most k (there is such a map to R^k). `main` states:
1. The genus is a covering number of the same kind: the genus of X is at most k iff X is covered by k sets of the form
   C_i together with -C_i, where C_i is open in X and disjoint from -C_i. (For an even function the gradient flow
   commutes with x -> -x and the critical points come in pairs p, -p. C_i is the set of points brought near p_i,
   -C_i is the set of points brought near -p_i.) The sets C i are given as open sets of R^N, only their trace on X
   matters.
2. The genus does not decrease under an odd continuous map (for example a deformation by the flow).
3. `GenusLE X k` is monotone in k.
4. The genus is subadditive for unions of relatively open symmetric sets.
5. A finite symmetric set has genus at most 1 (one pair of critical points counts once).
6. A connected symmetric set has genus at least 2.
7. The unit sphere of R^N, N at least 2, has genus at least 2 and at most N.
-/

namespace OMA.S_mo_466391

/-- The space R^N. -/
abbrev E (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- `X` is a symmetric subset of R^N without 0. -/
def IsSym {N : ℕ} (X : Set (E N)) : Prop := (0 : E N) ∉ X ∧ ∀ x ∈ X, -x ∈ X

/-- The genus of `X` is at most `k`: there is an odd continuous map from `X` to R^k without zeros. -/
def GenusLE {N : ℕ} (X : Set (E N)) (k : ℕ) : Prop :=
  ∃ h : E N → Fin k → ℝ, ContinuousOn h X ∧ (∀ x ∈ X, h (-x) = -h x) ∧ ∀ x ∈ X, h x ≠ 0

theorem main :
    -- 1. the genus as a covering number
    (∀ (N : ℕ) (X : Set (E N)), IsSym X → ∀ k : ℕ, GenusLE X k ↔
      ∃ C : Fin k → Set (E N), (∀ i, IsOpen (C i)) ∧ (∀ i, ∀ x ∈ X, x ∈ C i → -x ∉ C i) ∧
        ∀ x ∈ X, ∃ i, x ∈ C i ∨ -x ∈ C i) ∧
    -- 2. odd continuous maps
    (∀ (N M : ℕ) (X : Set (E N)) (Y : Set (E M)) (η : E N → E M), ContinuousOn η X →
      (∀ x ∈ X, η (-x) = -η x) → Set.MapsTo η X Y → ∀ k : ℕ, GenusLE Y k → GenusLE X k) ∧
    -- 3. monotone in k
    (∀ (N : ℕ) (X : Set (E N)) (k l : ℕ), k ≤ l → GenusLE X k → GenusLE X l) ∧
    -- 4. subadditive
    (∀ (N : ℕ) (X U V : Set (E N)), IsSym X → IsOpen U → IsOpen V → (∀ x ∈ U, -x ∈ U) → (∀ x ∈ V, -x ∈ V) →
      X ⊆ U ∪ V → ∀ a b : ℕ, GenusLE (X ∩ U) a → GenusLE (X ∩ V) b → GenusLE X (a + b)) ∧
    -- 5. finite sets
    (∀ (N : ℕ) (X : Set (E N)), IsSym X → X.Finite → GenusLE X 1) ∧
    -- 6. connected sets
    (∀ (N : ℕ) (X : Set (E N)), IsSym X → IsConnected X → ¬ GenusLE X 1) ∧
    -- 7. spheres
    (∀ N : ℕ, 2 ≤ N → IsSym (Metric.sphere (0 : E N) 1) ∧ GenusLE (Metric.sphere (0 : E N) 1) N ∧
      ¬ GenusLE (Metric.sphere (0 : E N) 1) 1) := by
  sorry

end OMA.S_mo_466391
