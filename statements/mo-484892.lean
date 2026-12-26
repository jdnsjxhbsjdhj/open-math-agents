import Mathlib

/-!
# Quasi-Isometry as an Equivalence Relation on Metric Spaces and Finite/Abelian Group Examples

Source: https://mathoverflow.net/questions/484892
Where the claim lives: question body (word metric on groups and quasi-isometry of metric spaces
and groups, asking whether satisfying the Farrell–Jones conjecture is a quasi-isometry invariant).

Formalized here (universe-polymorphic in `u, v, w`):
1. Define **`IsQuasiIsometry f`** between pseudo-metric spaces `(X, d_X)` and `(Y, d_Y)`:
   there exist `L ≥ 1` and `C ≥ 0` such that
   - `(1 / L) * dist x₁ x₂ - C ≤ dist (f x₁) (f x₂) ≤ L * dist x₁ x₂ + C` for all `x₁, x₂ : X`, and
   - `∀ y : Y, ∃ x : X, dist y (f x) ≤ C` (quasi-surjectivity).
   Define `QuasiIso X Y := ∃ f : X → Y, IsQuasiIsometry f`.
2. Prove **`QuasiIso` is an equivalence relation** on pseudo-metric spaces:
   - Reflexive (`id` with `L = 1, C = 0`).
   - Symmetric (pick a quasi-inverse `g y` with `dist y (f (g y)) ≤ C`, bound with `L' = L`,
     `C' = L * (3 * C)` or `3 * L * C`).
   - Transitive (compose `g ∘ f`, bound with `L₁ * L₂` and `L₂ * C₁ + 2 * C₂`).
3. Prove basic **group / metric-space examples**:
   - Every finite (nonempty) pseudo-metric space is quasi-isometric to `PUnit` (bounded diameter).
   - Consequently, any two finite nonempty groups (with any word/left-invariant metric) are
     quasi-isometric to each other.
   - `ℤ` is quasi-isometric to `ℝ` (via the inclusion `Int.cast : ℤ → ℝ`, `L = 1, C = 1`) and to
     `2ℤ` (via `n ↦ 2 * n`, `L = 2, C = 1`), while `ℤ` is **not** quasi-isometric to `PUnit`.
   - For any group `G` with a finite symmetric generating set `S` (generating `G`), the word
     length `wordLen S g` defines a left-invariant metric on `G` (`dist g h := wordLen S (g⁻¹ * h)`),
     and changing from one finite symmetric generating set `S₁` to another `S₂` yields a
     quasi-isometry (in fact bi-Lipschitz equivalence!) `(G, d_{S₁}) ≃_qi (G, d_{S₂})`.

What is not stated: the Farrell–Jones conjecture, assembly maps, or whether satisfying the
Farrell–Jones conjecture is invariant under quasi-isometry.

Credit: @yhay81
-/

namespace OMA.S_mo_484892

universe u v w

/-- A `(L, C)`-quasi-isometry between pseudo-metric spaces. -/
def IsQuasiIsometryWith {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (L C : ℝ) (f : X → Y) : Prop :=
  1 ≤ L ∧ 0 ≤ C ∧
  (∀ x₁ x₂ : X, dist x₁ x₂ / L - C ≤ dist (f x₁) (f x₂) ∧ dist (f x₁) (f x₂) ≤ L * dist x₁ x₂ + C) ∧
  (∀ y : Y, ∃ x : X, dist y (f x) ≤ C)

/-- `f : X → Y` is a quasi-isometry. -/
def IsQuasiIsometry {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∃ L C : ℝ, IsQuasiIsometryWith L C f

/-- `X` and `Y` are quasi-isometric pseudo-metric spaces. -/
def QuasiIso (X : Type u) (Y : Type v) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Prop :=
  ∃ f : X → Y, IsQuasiIsometry f

/-- Even integers `{ z : ℤ // 2 ∣ z }` with the subspace metric of `ℤ`. -/
abbrev EvenZ : Type := { z : ℤ // (2 : ℤ) ∣ z }

/-- Minimum word length of `g` in a symmetric generating set `S : Finset G`. -/
noncomputable def wordLen {G : Type u} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf { n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g ∧ l.length = n }

/-- Word distance `d_S(g, h) = wordLen S (g⁻¹ * h)`. -/
noncomputable def wordDist {G : Type u} [Group G] (S : Finset G) (g h : G) : ℝ :=
  (wordLen S (g⁻¹ * h) : ℝ)

theorem main : (∀ (X : Type u) [PseudoMetricSpace X], QuasiIso X X) ∧ (∀ (X : Type u) (Y : Type v) [PseudoMetricSpace X] [PseudoMetricSpace Y], QuasiIso X Y → QuasiIso Y X) ∧ (∀ (X : Type u) (Y : Type v) (Z : Type w) [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z], QuasiIso X Y → QuasiIso Y Z → QuasiIso X Z) ∧ (∀ (X : Type u) [PseudoMetricSpace X] [Fintype X] [Nonempty X], QuasiIso X PUnit.{v + 1}) ∧ QuasiIso ℤ ℝ ∧ QuasiIso ℤ EvenZ ∧ (¬ QuasiIso ℤ PUnit.{1}) ∧ (∀ (G : Type u) [Group G] (S₁ S₂ : Finset G), (∀ s ∈ S₁, s⁻¹ ∈ S₁) → (∀ s ∈ S₂, s⁻¹ ∈ S₂) → (Subgroup.closure (S₁ : Set G) = ⊤) → (Subgroup.closure (S₂ : Set G) = ⊤) → (∃ (L : ℝ), 1 ≤ L ∧ ∀ g h : G, wordDist S₁ g h / L ≤ wordDist S₂ g h ∧ wordDist S₂ g h ≤ L * wordDist S₁ g h)) := by sorry

end OMA.S_mo_484892
