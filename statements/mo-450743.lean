import Mathlib

/- Why the Penrose theorem asks for a noncompact Cauchy surface. De Sitter space, the unit hyperboloid in five dimensional Minkowski space, has compact three sphere slices that every causal geodesic crosses exactly once, contains a compact two sphere both of whose future null normals are converging, and all its causal geodesics exist for every parameter value. So with a compact slice a trapped surface does not force a singularity. It is an Einstein space, so the Ricci tensor vanishes on null vectors; that curvature identity is classical and is not formalised here. The last clause is the topological step of the proof, a compact nonempty set cannot map openly into a connected noncompact slice. -/

namespace OMA.S_mo_450743

abbrev V := Fin 5 → ℝ

/-- Minkowski product with signature minus, plus, plus, plus, plus. -/
def η (a b : V) : ℝ := -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4

def dS : Set V := {p | η p p = 1}

def slice : Set V := {p | p ∈ dS ∧ p 0 = 0}

/-- The round two sphere at time `T` on the equator. -/
def Surf (T : ℝ) : Set V :=
  {p | p 0 = T ∧ p 4 = 0 ∧ p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 + T ^ 2}

/-- Future directed null vector at `p`, tangent to de Sitter space and normal to the surface. -/
def FutureNullNormal (T : ℝ) (p k : V) : Prop :=
  0 < k 0 ∧ η k k = 0 ∧ η p k = 0 ∧
    ∀ v : V, v 0 = 0 → v 4 = 0 → η p v = 0 → η k v = 0

theorem main :
    (IsCompact slice ∧ slice.Nonempty) ∧
    (∀ p k : V, p ∈ dS → η k k = 0 → η p k = 0 → k ≠ 0 →
      (∀ s : ℝ, p + s • k ∈ dS) ∧ ∃! s : ℝ, p + s • k ∈ slice) ∧
    (∀ p u : V, p ∈ dS → η u u = -1 → η p u = 0 → 0 < u 0 →
      (∀ s : ℝ, Real.cosh s • p + Real.sinh s • u ∈ dS) ∧
      ∃! s : ℝ, Real.cosh s • p + Real.sinh s • u ∈ slice) ∧
    (∀ T : ℝ, T < 0 → Surf T ⊆ dS ∧ IsCompact (Surf T) ∧ (Surf T).Nonempty ∧
      ∀ p ∈ Surf T, (∃ k l : V, FutureNullNormal T p k ∧ FutureNullNormal T p l ∧
          ¬ ∃ c : ℝ, l = c • k) ∧
        ∀ k : V, FutureNullNormal T p k → ∀ γ γ' : ℝ → V, ∀ a : V,
          (∀ s, γ s ∈ Surf T) → γ 0 = p → (∀ s, HasDerivAt γ (γ' s) s) →
          HasDerivAt γ' a 0 → η (γ' 0) (γ' 0) = 1 → 0 < η a k) ∧
    (∀ (B S : Type) [TopologicalSpace B] [CompactSpace B] [Nonempty B] [TopologicalSpace S]
      [T2Space S] [ConnectedSpace S], ¬ CompactSpace S →
      ∀ f : B → S, Continuous f → ¬ IsOpenMap f) := by
  sorry

end OMA.S_mo_450743
