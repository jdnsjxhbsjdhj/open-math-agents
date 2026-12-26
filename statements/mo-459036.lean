import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Choose

/-!
Source: https://mathoverflow.net/questions/459036
Credit: @Kay0k1

Countable equivariant cell case of the hypotheses in the Conner question.
The underlying nonempty regular space is covered by countably many compact
characteristic images (images of orbit times closed disk). No local
finiteness of this cover is needed. We prove paracompactness by constructing
a locally finite refinement from a countable family of closed neighborhoods.

For the dimension calculation we state the cohomological inputs explicitly.
H k q denotes degree q on the skeleton through dimension k minus one,
starting with the empty space. Restriction has kernel the image of the
relative term. Relative classes are detected on the cells, in orbit groups
shifted by the cell dimension. A uniform orbit bound d gives the bound
d + n for the n-skeleton. The calculation is parametric in coefficients
and pair data satisfying these conditions. This does not construct the
cohomology comparison for arbitrary closed pairs, prove the orbit bound,
or treat uncountably many cells.
-/

namespace OMA.S_mo_459036

structure Skeleton (d : ℕ) where
  H : ℕ → ℕ → Type
  Rel : ℕ → ℕ → Type
  Cell : ℕ → Type
  OrbitH : ∀ k, Cell k → ℕ → Type
  zero : ∀ k q, H k q
  base : ∀ q (x : H 0 q), x = zero 0 q
  res : ∀ k q, H (k+1) q → H k q
  incl : ∀ k q, Rel k q → H (k+1) q
  exactness : ∀ k q x, res k q x = zero k q → ∃ y, incl k q y = x
  origin : ∀ k q, ∃ y, incl k q y = zero (k+1) q
  eval : ∀ k q, Rel k q → ∀ c : Cell k, OrbitH k c (q-k)
  detect : ∀ k q, k ≤ q → Function.Injective (eval k q)
  dim : ∀ k c j, d < j → Subsingleton (OrbitH k c j)

theorem main :
    (∀ (X : Type) [TopologicalSpace X] [RegularSpace X] [Nonempty X]
      (I : Type) [Countable I] (K : I → Set X),
      (∀ i, IsCompact (K i)) → (⋃ i, K i) = Set.univ → ParacompactSpace X) ∧
    (∀ d (S : Skeleton d) n q, d + n < q → ∀ x : S.H (n+1) q, x = S.zero (n+1) q) := by
  sorry

end OMA.S_mo_459036
