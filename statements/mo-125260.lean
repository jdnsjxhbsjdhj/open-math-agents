import Mathlib

/- Simple roots of a reflection subgroup of a finite crystallographic reduced root system, such as the system cut out by the reflections of a chosen set of noncompact roots. The algorithm keeps a positive root unless some other positive root with positive pairing reflects it to a positive root. The roots kept are pairwise obtuse, linearly independent, generate every positive root with natural number coefficients, and their reflections generate all the reflections. -/
namespace OMA.S_mo_125260

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def srefl (α v : V) : V := v - (2 * inner ℝ α v / inner ℝ α α) • α

open Classical in
noncomputable def simpleRoots (Φ : Finset V) (f : V →ₗ[ℝ] ℝ) : Finset V :=
  Φ.filter fun α => 0 < f α ∧
    ∀ β ∈ Φ, 0 < f β → β ≠ α → 0 < inner ℝ α β → f (srefl β α) < 0

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Φ : Finset V) (f : V →ₗ[ℝ] ℝ),
    (∀ α ∈ Φ, f α ≠ 0) →
    (∀ α ∈ Φ, ∀ β ∈ Φ, srefl α β ∈ Φ) →
    (∀ α ∈ Φ, ∀ β ∈ Φ, ∃ n : ℤ, 2 * inner ℝ α β / inner ℝ α α = (n : ℝ)) →
    (∀ α ∈ Φ, ∀ c : ℝ, c • α ∈ Φ → c = 1 ∨ c = -1) →
    (∀ α ∈ simpleRoots Φ f, ∀ β ∈ simpleRoots Φ f, α ≠ β → inner ℝ α β ≤ (0 : ℝ)) ∧
    LinearIndependent ℝ (fun δ : simpleRoots Φ f => (δ : V)) ∧
    (∀ α ∈ Φ, 0 < f α → α ∈ AddSubmonoid.closure (simpleRoots Φ f : Set V)) ∧
    (∀ α ∈ Φ, 0 < f α → ∃ l : List V, (∀ δ ∈ l, δ ∈ simpleRoots Φ f) ∧
      ∀ v : V, srefl α v = l.foldr srefl v) := by
  sorry

end OMA.S_mo_125260
