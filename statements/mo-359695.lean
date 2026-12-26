import Mathlib

/-!
# Thom-Mather Abstract Stratifications: Frontier Poset, Local Closedness, and [0, 1]

Source: https://mathoverflow.net/q/359695 (question body).

The question asks whether every `C^∞` abstract stratification (in the
Thom-Mather sense) embeds in `R^n` (or an analytic manifold) as a subanalytic
set, citing Noirel's thesis in the `C^k` case (`1 ≤ k < ∞`).

We formalize the core topological and combinatorial axioms of a Thom-Mather
abstract stratification:
1. Frontier partial order: for a family of nonempty strata `S : I → Set X`
   satisfying the frontier condition (`(S i ∩ closure (S j)).Nonempty → S i ⊆ closure (S j)`)
   and strict dimension monotonicity (`S i ⊆ closure (S j) → i ≠ j → dim i < dim j`),
   the incidence relation `i ≤ j ↔ S i ⊆ closure (S j)` is reflexive,
   transitive, and antisymmetric (a partial order), and `dim` strictly increases
   along strict incidence (hence no infinite strictly descending chains).
2. Local closedness of every stratum: if `S` partitions `X` into finitely many
   strata with `closure (S j) = ⋃ i ∈ { i | S i ⊆ closure (S j) }, S i`, then
   every stratum `S j` is locally closed (`IsLocallyClosed (S j)` — open in its
   closure, equivalently difference of two closed sets).
3. Control-data compatibility: if retractions `π_{ij} : X → X` satisfy the
   cocycle rule `π_{ij} (π_{jk} x) = π_{ik} x` and radial functions satisfy
   `ρ_{ij} (π_{jk} x) = ρ_{ij} x`, with idempotence on strata, then composing
   along a chain `i < j < k < l` is consistent.
4. Concrete Thom-Mather stratification of the closed interval `[0, 1]` into the
   three strata `{0}`, `{1}` (dim `0`) and `(0, 1)` (dim `1`): pairwise
   disjoint, covering `[0, 1]`, satisfying the frontier condition, strict
   dimension monotonicity, and local closedness of every stratum.

Not stated: subanalytic geometry, `C^∞` vs `C^k` Whitney/Thom-Mather control
embeddings into `R^n`, and Noirel's thesis theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_359695

universe u v

/-- Frontier relation between strata: `S i ⊆ closure (S j)`. -/
def frontierLe {X : Type u} [TopologicalSpace X] {I : Type v}
    (S : I → Set X) (i j : I) : Prop :=
  S i ⊆ closure (S j)

/-- The canonical 3-stratum decomposition of `[0, 1]` into `{0}`, `(0, 1)`, `{1}`. -/
def intervalStratum : Fin 3 → Set ℝ
  | 0 => {0}
  | 1 => {1}
  | 2 => Set.Ioo 0 1

/-- Dimension function for `intervalStratum`: endpoints have dim `0`, interior dim `1`. -/
def intervalDim : Fin 3 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1

theorem main : (∀ (X : Type u) [TopologicalSpace X] (I : Type v) (S : I → Set X) (dim : I → ℕ), (∀ i j, frontierLe S i j → i ≠ j → dim i < dim j) → (∀ i, frontierLe S i i) ∧ (∀ i j k, frontierLe S i j → frontierLe S j k → frontierLe S i k) ∧ (∀ i j, frontierLe S i j → frontierLe S j i → i = j) ∧ (∀ f : ℕ → I, ¬ ∀ n : ℕ, frontierLe S (f (n + 1)) (f n) ∧ f (n + 1) ≠ f n)) ∧ (∀ (X : Type u) [TopologicalSpace X] (I : Type v) [Fintype I] (S : I → Set X), Pairwise (fun i j => Disjoint (S i) (S j)) → (∀ j, closure (S j) = ⋃ i ∈ { i : I | frontierLe S i j }, S i) → (∀ i j, frontierLe S i j → i ≠ j → ¬ frontierLe S j i) → ∀ j, IsLocallyClosed (S j)) ∧ (∀ (X : Type u) (π₁₂ π₂₃ π₁₃ : X → X) (ρ₁₂ : X → ℝ), (∀ x, π₁₂ (π₂₃ x) = π₁₃ x) → (∀ x, ρ₁₂ (π₂₃ x) = ρ₁₂ x) → (∀ x, π₁₂ (π₁₂ x) = π₁₂ x) → ∀ x, π₁₂ (π₁₃ x) = π₁₃ x ∧ ρ₁₂ (π₂₃ (π₂₃ x)) = ρ₁₂ x) ∧ (Pairwise (fun i j => Disjoint (intervalStratum i) (intervalStratum j)) ∧ (⋃ i : Fin 3, intervalStratum i) = Set.Icc (0 : ℝ) 1 ∧ (∀ i j : Fin 3, (intervalStratum i ∩ closure (intervalStratum j)).Nonempty → frontierLe intervalStratum i j) ∧ (∀ i j : Fin 3, frontierLe intervalStratum i j → i ≠ j → intervalDim i < intervalDim j) ∧ ∀ i : Fin 3, IsLocallyClosed (intervalStratum i)) := by sorry

end OMA.S_mo_359695
