import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Segment-monotone functions on a probability simplex supporting extreme points

Source: https://mathoverflow.net/questions/298732

For the existing two-sided variant, let `Δ_N = {x : Fin N → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}` be the `N`-dimensional probability
simplex, and let `F` be the class of continuous functions `f : (Fin N → ℝ) → ℝ` satisfying:
- (a) if `x, y ∈ Δ_N` and `f x = f y`, then `f (λ • x + (1 - λ) • y) = f x` for all `λ ∈ (0, 1)`;
- (b) if `x, y ∈ Δ_N` and `f y < f x`, then `f y < f (λ • x + (1 - λ) • y) < f x` for all `λ ∈ (0, 1)`;
- (c) `f` is non-constant on `Δ_N`.

We establish:
1. Every function `f ∈ F` has convex upper and lower level sets `{x ∈ Δ_N | t ≤ f x}` and
   `{x ∈ Δ_N | f x ≤ t}` (i.e., `f` is both quasiconvex and quasiconcave on `Δ_N`).
2. Every non-constant affine function `x ↦ ∑ i, c i * x i + d` (with `c ≠ 0`) belongs to `F`.
3. If `f ∈ F` attains its maximum over a subset `A ⊆ Δ_N` at a strict convex combination
   `x = λ • u + (1 - λ) • v` (`u, v ∈ A`, `λ ∈ (0, 1)`), then `f u = f x` and `f v = f x`.
4. For any two distinct points `x₁, x₂ ∈ Δ_N`, no `f ∈ F` can simultaneously strictly maximize
   at `x₁` and strictly maximize at `x₂` on the closed segment `[x₁, x₂]`, whereas strict
   maximization at `x₁` alone is always achievable by some `f ∈ F`.
-/

namespace OMA.S_mo_298732

/-- The `N`-dimensional probability simplex `{x : Fin N → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}`. -/
def probSimplex (N : ℕ) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i : Fin N, x i) ≤ 1}

/-- The stronger, two-sided class `F` on `probSimplex N`. -/
def InClassF {N : ℕ} (f : (Fin N → ℝ) → ℝ) : Prop :=
  Continuous f ∧
  (∀ x ∈ probSimplex N, ∀ y ∈ probSimplex N, f x = f y →
    ∀ lam : ℝ, 0 < lam → lam < 1 → f (lam • x + (1 - lam) • y) = f x) ∧
  (∀ x ∈ probSimplex N, ∀ y ∈ probSimplex N, f y < f x →
    ∀ lam : ℝ, 0 < lam → lam < 1 →
      f y < f (lam • x + (1 - lam) • y) ∧ f (lam • x + (1 - lam) • y) < f x) ∧
  (∃ x ∈ probSimplex N, ∃ y ∈ probSimplex N, f x ≠ f y)

/-- `f` strictly maximizes at `x` over `A`. -/
def IsStrictMaxOn {N : ℕ} (f : (Fin N → ℝ) → ℝ) (A : Set (Fin N → ℝ)) (x : Fin N → ℝ) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, y ≠ x → f y < f x

namespace Faces

variable {N : ℕ} {I : Type*}

/-- Axioms (a)-(c) as displayed on MathOverflow. In (b) only the
higher endpoint gives a strict inequality. Ties at the lower end are allowed. -/
def Admissible (f : (Fin N → ℝ) → ℝ) : Prop :=
  ContinuousOn f (probSimplex N) ∧
  (∀ x ∈ probSimplex N, ∀ y ∈ probSimplex N, f x = f y →
    ∀ a : ℝ, 0 < a → a < 1 → f (a • x + (1-a) • y) = f x) ∧
  (∀ x ∈ probSimplex N, ∀ y ∈ probSimplex N, f y < f x →
    ∀ a : ℝ, 0 < a → a < 1 → f (a • x + (1-a) • y) < f x) ∧
  ∃ x ∈ probSimplex N, ∃ y ∈ probSimplex N, f x ≠ f y

noncomputable def weight (x : Fin N → ℝ) : Option (Fin N) → ℝ
  | none => 1 - ∑ j, x j
  | some i => x i

/-- A face is specified by a nonempty proper subset of the vertices,
where none denotes the origin. Membership means total weight one. -/
noncomputable def mass (S : Finset (Option (Fin N))) (x : Fin N → ℝ) :=
  ∑ j ∈ S, weight x j

def Supports (x : I → Fin N → ℝ) (A : I → Set (Fin N → ℝ)) (T : Finset I)
    (f : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ i ∈ T, ∀ y ∈ A i, f y ≤ f (x i)

def Passes (x : I → Fin N → ℝ) (A : I → Set (Fin N → ℝ)) (T : Finset I)
    (S : Finset (Option (Fin N))) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ i ∈ T, (∃ y ∈ A i, mass S y = 1) → mass S (x i) = 1

end Faces

theorem main :
    (∀ (N : ℕ) (f : (Fin N → ℝ) → ℝ), InClassF f → ∀ t : ℝ,
      Convex ℝ {x ∈ probSimplex N | t ≤ f x} ∧ Convex ℝ {x ∈ probSimplex N | f x ≤ t}) ∧
    (∀ (N : ℕ) (c : Fin N → ℝ) (d : ℝ), (∃ i, c i ≠ 0) →
      InClassF (fun x : Fin N → ℝ => (∑ i : Fin N, c i * x i) + d)) ∧
    (∀ (N : ℕ) (f : (Fin N → ℝ) → ℝ), InClassF f →
      ∀ (A : Set (Fin N → ℝ)), A ⊆ probSimplex N →
      ∀ x u v : Fin N → ℝ, u ∈ A → v ∈ A →
      ∀ lam : ℝ, 0 < lam → lam < 1 → x = lam • u + (1 - lam) • v →
      (∀ y ∈ A, f y ≤ f x) → f u = f x ∧ f v = f x) ∧
    (∀ (N : ℕ) (x₁ x₂ : Fin N → ℝ), x₁ ∈ probSimplex N → x₂ ∈ probSimplex N → x₁ ≠ x₂ →
      (¬ ∃ f : (Fin N → ℝ) → ℝ, InClassF f ∧
        IsStrictMaxOn f (segment ℝ x₁ x₂) x₁ ∧ IsStrictMaxOn f (segment ℝ x₁ x₂) x₂) ∧
      (∃ f : (Fin N → ℝ) → ℝ, InClassF f ∧ IsStrictMaxOn f (segment ℝ x₁ x₂) x₁)) := by
  sorry

end OMA.S_mo_298732
