import Mathlib

/-!
# General hyperplane sections for the negativity of the discrepancy divisor

Source: https://mathoverflow.net/questions/469900

In the question `f : Y → X` is a birational morphism and `G₋` is the negative part of the difference of canonical divisors. The
proof is reduced to a surface `Y₀ ⊂ Y`, an intersection of general hyperplanes, such that `Y₀` is smooth and `Y₀ ∩ G₋` is a
nonzero curve. The question is how such hyperplane sections are constructed.

This file works over `ℂ` in projective space `ℙ^N`, with homogeneous coordinates. A locally closed complex submanifold of `ℙ^N`
of dimension `n` is given by its cone `M` in `ℂ^(N+1) \ {0}`. The smooth part of a quasi-projective variety, and the strata of
its singular locus, are of this type.

`main` states:
1. (Bertini) for almost every hyperplane `H`, the section `M ∩ H` is a submanifold of dimension `n - 1`, and empty if `n = 0`;
2. for a nonempty submanifold `G` and countably many submanifolds `M i` there are `r ≤ dim G` hyperplanes with intersection `L`
   such that `G ∩ L` is not empty, all `M i ∩ L` and `G ∩ L` are submanifolds of the expected dimension, and `M i ∩ L` is empty if
   `dim M i < r`;
3. so if `Y` has dimension `n ≥ 2`, smooth part `R`, and singular strata of codimension at least 3, and `D ⊂ R` is the (nonempty)
   smooth part of a divisor, there are `n - 2` hyperplanes such that `Y ∩ L` is contained in `R`, is a smooth surface, and
   `D ∩ L` is a nonempty smooth curve.
-/

namespace OMA.S_mo_469900

open MeasureTheory

/-- Homogeneous coordinates on `ℙ^N`. -/
abbrev HC (N : ℕ) := Fin (N + 1) → ℂ

/-- The hyperplane with coefficients `a`. -/
def Hyp {N : ℕ} (a : HC N) : Set (HC N) := {y | ∑ i, a i * y i = 0}

/-- The cone over a set of vectors, without the vertex: all homogeneous coordinates of the points represented by `S`. -/
def cone {N : ℕ} (S : Set (HC N)) : Set (HC N) := {y | ∃ c : ℂ, c ≠ 0 ∧ ∃ s ∈ S, y = c • s}

/-- `γ` is a holomorphic parametrization, defined on the open set `V` of `ℂ^n`, of an open part of the subset of `ℙ^N` with
cone `M`: it is an immersion into `ℙ^N` (that is, `γ t` and the partial derivatives of `γ` at `t` are linearly independent) and
it is an open map to its image in `M`. -/
structure IsChart {N : ℕ} (M : Set (HC N)) (n : ℕ) (V : Set (Fin n → ℂ)) (γ : (Fin n → ℂ) → HC N) : Prop where
  isOpen_dom : IsOpen V
  holo : AnalyticOnNhd ℂ γ V
  imm : ∀ t ∈ V, ∀ (c : ℂ) (v : Fin n → ℂ), c • γ t + fderiv ℂ γ t v = 0 → c = 0 ∧ v = 0
  emb : ∀ V' ⊆ V, IsOpen V' → ∃ U, IsOpen U ∧ M ∩ U = cone (γ '' V')

/-- `M` is the cone of a locally closed complex submanifold of `ℙ^N` of dimension `n`. -/
def IsProjMfd {N : ℕ} (n : ℕ) (M : Set (HC N)) : Prop :=
  ∀ p ∈ M, ∃ V γ, IsChart M n V γ ∧ p ∈ cone (γ '' V)

theorem main :
    -- general hyperplane sections are smooth of the expected dimension
    (∀ (N n : ℕ) (M : Set (HC N)), IsProjMfd n M →
      ∀ᵐ a : HC N ∂volume, (n = 0 → M ∩ Hyp a = ∅) ∧ ∀ k, n = k + 1 → IsProjMfd k (M ∩ Hyp a)) ∧
    -- several hyperplanes, with a prescribed part which is met
    (∀ (N : ℕ) (ι : Type) [Countable ι] (d : ι → ℕ) (M : ι → Set (HC N)) (g : ℕ) (G : Set (HC N)) (r : ℕ),
      (∀ i, IsProjMfd (d i) (M i)) → IsProjMfd g G → G.Nonempty → r ≤ g →
      ∃ a : Fin r → HC N,
        (∀ i, (d i < r → M i ∩ ⋂ j, Hyp (a j) = ∅) ∧ (r ≤ d i → IsProjMfd (d i - r) (M i ∩ ⋂ j, Hyp (a j)))) ∧
        (G ∩ ⋂ j, Hyp (a j)).Nonempty ∧ IsProjMfd (g - r) (G ∩ ⋂ j, Hyp (a j))) ∧
    -- the surface and the curve of the question
    (∀ (N n : ℕ) (R D : Set (HC N)) (S : ℕ → Set (HC N)) (s : ℕ → ℕ), 2 ≤ n →
      IsProjMfd n R → IsProjMfd (n - 1) D → D ⊆ R → D.Nonempty → (∀ j, IsProjMfd (s j) (S j) ∧ s j + 3 ≤ n) →
      ∃ a : Fin (n - 2) → HC N,
        (R ∪ ⋃ j, S j) ∩ (⋂ j, Hyp (a j)) = R ∩ ⋂ j, Hyp (a j) ∧ IsProjMfd 2 (R ∩ ⋂ j, Hyp (a j)) ∧
        (D ∩ ⋂ j, Hyp (a j)).Nonempty ∧ IsProjMfd 1 (D ∩ ⋂ j, Hyp (a j))) := by
  sorry

end OMA.S_mo_469900
