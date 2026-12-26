import Mathlib

/-!
# The Hodge star preserves the weak tangent space at 0 to the integral cycles

Source: https://mathoverflow.net/questions/239857

For a conformal manifold M of dimension 2n the post considers paths ξ(ε) of integral
(n-1)-cycles with ξ(0) = 0. If S(ε) is a small integral n-current with boundary ξ(ε), the tangent
vector is the n-current lim S(ε)/ε, and the question is whether the space of all tangent vectors is
preserved by the Hodge star, which acts on n-currents and depends only on the conformal structure.

Here M is the torus (ℝ/ℤ)^(2n), n ≥ 1, with an arbitrary continuous Riemannian metric g. An integral
n-chain is a finite integer combination of oriented n-cubes p + [0,s]u₁ + ... + [0,s]uₙ with u
orthonormal for the flat metric; it acts on continuous n-forms by integration, and its mass is
Σ |z| sⁿ. A functional L on n-forms is a weak tangent vector if there are integral n-chains S(ε)
with mass at most C ε and S(ε)(φ)/ε → L(φ) for every continuous n-form φ. main states:

1. the weak tangent vectors are exactly the n-currents of finite mass, that is all bounded linear
   functionals on continuous n-forms; in particular they form a linear space;
2. the space is preserved by every continuous field J of endomorphisms of the bundle of n-forms;
3. for every continuous Riemannian metric g there is exactly one continuous field J which is the Hodge
   star of g; it satisfies J² = (-1)ⁿ, it is also the Hodge star of every conformal metric c g, and
   L ↦ L ∘ J maps the space of weak tangent vectors onto itself.

The Hodge star is characterised by (⋆ψ)(bₙ₊₁, ..., b₂ₙ) = ψ(b₁, ..., bₙ) for every positively oriented
g-orthonormal basis b of the tangent space.

Scope: the limit is the weak limit of currents, with a mass bound, and not a limit in the flat norm.
The chains S(ε) are not required to be minimal, and the path is only controlled as ε → 0. Only the
torus is treated, with cubical chains. The mass is that of the flat metric; on a compact manifold
another metric changes it by a bounded factor.
-/

namespace OMA.S_mo_239857

open Filter Topology

/-- The index set of the 2n coordinates. -/
abbrev Idx (n : ℕ) : Type := Fin n ⊕ Fin n

/-- The tangent space of the torus. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Idx n)

/-- The torus of dimension 2n. -/
abbrev T (n : ℕ) : Type := Idx n → UnitAddCircle

/-- Alternating n-forms on the tangent space. -/
abbrev Alt (n : ℕ) : Type := E n [⋀^Fin n]→L[ℝ] ℝ

/-- The covering map from the tangent space to the torus. -/
def proj {n : ℕ} (v : E n) : T n := fun i => ((v i : ℝ) : UnitAddCircle)

/-- An oriented n-cube in the torus with corner p, side s and orthonormal edge directions u. -/
structure Cube (n : ℕ) where
  p : T n
  s : ℝ
  s_pos : 0 < s
  u : Fin n → E n
  orth : Orthonormal ℝ u

/-- The integral of an n-form over a cube. -/
noncomputable def Cube.int {n : ℕ} (c : Cube n) (φ : C(T n, Alt n)) : ℝ :=
  ∫ t in Set.Icc (0 : Fin n → ℝ) 1, φ (c.p + proj (∑ i, (c.s * t i) • c.u i)) (fun i => c.s • c.u i)

/-- Integral n-chains. -/
abbrev Chain (n : ℕ) : Type := List (ℤ × Cube n)

/-- The current defined by a chain. -/
noncomputable def cur {n : ℕ} (S : Chain n) (φ : C(T n, Alt n)) : ℝ :=
  (S.map fun a => (a.1 : ℝ) * a.2.int φ).sum

/-- The mass of a chain. -/
def mass {n : ℕ} (S : Chain n) : ℝ := (S.map fun a => |(a.1 : ℝ)| * a.2.s ^ n).sum

/-- Weak tangent vectors at 0 to the space of integral (n-1)-cycles, as functionals on n-forms. -/
def IsTangent {n : ℕ} (L : C(T n, Alt n) → ℝ) : Prop :=
  ∃ (S : ℝ → Chain n) (C : ℝ), (∀ᶠ ε in 𝓝[>] (0 : ℝ), mass (S ε) ≤ C * ε) ∧
    ∀ φ, Tendsto (fun ε => cur (S ε) φ / ε) (𝓝[>] 0) (𝓝 (L φ))

/-- A field of endomorphisms acts on n-forms. -/
noncomputable def act {n : ℕ} (J : C(T n, Alt n →L[ℝ] Alt n)) (φ : C(T n, Alt n)) : C(T n, Alt n) :=
  ⟨fun x => J x (φ x), J.continuous.clm_apply φ.continuous⟩

/-- The matrix whose rows are the vectors b i. -/
def rows {n : ℕ} (b : Idx n → E n) : Matrix (Idx n) (Idx n) ℝ := Matrix.of fun i j => b i j

/-- b is a positively oriented basis, orthonormal for the inner product with matrix G. -/
def IsFrame {n : ℕ} (G : Matrix (Idx n) (Idx n) ℝ) (b : Idx n → E n) : Prop :=
  rows b * G * (rows b).transpose = 1 ∧ 0 < (rows b).det

/-- J is the Hodge star on n-forms of the metric g. -/
def IsHodgeStar {n : ℕ} (g : T n → Matrix (Idx n) (Idx n) ℝ) (J : C(T n, Alt n →L[ℝ] Alt n)) :
    Prop :=
  ∀ x b, IsFrame (g x) b → ∀ ψ : Alt n,
    J x ψ (fun i => b (Sum.inr i)) = ψ (fun i => b (Sum.inl i))

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ L : C(T n, Alt n) → ℝ, IsTangent L ↔ ∃ L' : C(T n, Alt n) →L[ℝ] ℝ, ∀ φ, L φ = L' φ) ∧
    (∀ (J : C(T n, Alt n →L[ℝ] Alt n)) (L : C(T n, Alt n) → ℝ),
      IsTangent L → IsTangent fun φ => L (act J φ)) ∧
    ∀ g : T n → Matrix (Idx n) (Idx n) ℝ, Continuous g → (∀ x, (g x).PosDef) →
      ∃ J : C(T n, Alt n →L[ℝ] Alt n), IsHodgeStar g J ∧
        (∀ J', IsHodgeStar g J' → J' = J) ∧
        (∀ x ψ, J x (J x ψ) = (-1 : ℝ) ^ n • ψ) ∧
        (∀ c : T n → ℝ, (∀ x, 0 < c x) → IsHodgeStar (fun x => c x • g x) J) ∧
        (fun (L : C(T n, Alt n) → ℝ) φ => L (act J φ)) '' {L | IsTangent L} = {L | IsTangent L} := by
  sorry

end OMA.S_mo_239857
