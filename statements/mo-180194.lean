import Mathlib

/-!
# Is there a topological description of inverting (capsizing) a knot?

Source: https://mathoverflow.net/questions/180194

The post considers bends tied in cords with free ends (offset overhand, offset figure-eight),
where capsizing shortens the tails and finally undoes the knot, and asks for a topological
characterisation of inversion or of proneness to it.

A tied bend is modelled as a finite family of cords: C^1 arcs in a real normed space, regular,
each embedded, and pairwise disjoint. An isotopy is a jointly continuous family of such cords,
with jointly continuous nonvanishing velocity; the ends are free. The theorem says that as soon
as the ambient dimension is at least 2 (in particular in ordinary 3-space), any two configurations
of the same number of cords are isotopic, so every capsizing move is an isotopy and no isotopy
invariant of cords with free ends can tell an inverted knot from the original one, or one bend from
another. A description of inversion has to use more than the topology of free cords, for instance
the available tail length, thickness, or fixed ends. In every normed space
a configuration can moreover be isotoped to disjoint straight segments leaving the same
starting points in the same directions.
-/

namespace OMA.S_mo_180194

/-- A finite family of disjoint regular embedded C^1 arcs, parametrised by [0,1]. -/
structure IsCords {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ι → ℝ → E) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (γ i)
  regular : ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv (γ i) s ≠ 0
  embedded : ∀ i j, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
    γ i s = γ j u → i = j ∧ s = u

/-- C^1 isotopy of cords with free ends: H is the motion, V its velocity along the cords. -/
def Isotopic {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (γ γ' : ι → ℝ → E) : Prop :=
  ∃ H V : ℝ → ι → ℝ → E,
    (∀ i, ContinuousOn (fun p : ℝ × ℝ => H p.1 i p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) ∧
    (∀ i, ContinuousOn (fun p : ℝ × ℝ => V p.1 i p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (H t i) (V t i s) (Set.Icc 0 1) s ∧ V t i s ≠ 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      H t i s = H t j u → i = j ∧ s = u) ∧
    ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1, H 0 i s = γ i s ∧ H 1 i s = γ' i s

theorem main :
    (∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι],
      1 < Module.rank ℝ E → ∀ γ γ' : ι → ℝ → E, IsCords γ → IsCords γ' → Isotopic γ γ') ∧
    (∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι] (γ : ι → ℝ → E),
      IsCords γ → ∃ r > 0, IsCords (fun i s => γ i 0 + (r * s) • deriv (γ i) 0) ∧
        Isotopic γ fun i s => γ i 0 + (r * s) • deriv (γ i) 0) := by
  sorry

end OMA.S_mo_180194
